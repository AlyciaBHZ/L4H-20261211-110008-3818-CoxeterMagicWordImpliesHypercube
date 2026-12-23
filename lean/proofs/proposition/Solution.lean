import Target
import BooleanInterval

theorem wishpool_solution : wishpool_target_prop :=
  fun _ _ _ _ cs => cs.magicResult
