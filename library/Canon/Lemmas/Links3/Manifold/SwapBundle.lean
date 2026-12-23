import Mathlib.Topology.VectorBundle.Basic

/-!
# A plane bundle whose preferred trivialisation jumps

* `SwapBundle.core`: the trivial plane bundle on the real line with two trivialisations that differ
  by the exchange of the two coordinates. The second one is preferred at the point `0`, the first
  one elsewhere.
* `SwapBundle.continuous_frame`: the section with the coordinates `(1, 0)` in the first
  trivialisation is continuous.
-/

open Bundle Set

noncomputable section

namespace SwapBundle

/-- The exchange of the two coordinates of the plane. -/
def swap : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Equiv.swap 0 1 i)

theorem swap_swap (v : Fin 2 → ℝ) : swap (swap v) = v := funext fun i =>
  congrArg v (Equiv.swap_apply_self 0 1 i)

/-- The change of coordinates between two trivialisations. -/
def change (i j : Bool) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  if i = j then ContinuousLinearMap.id ℝ _ else swap

open Classical in
/-- The plane bundle. -/
def core : VectorBundleCore ℝ ℝ (Fin 2 → ℝ) Bool where
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  indexAt x := decide (x = 0)
  mem_baseSet_at _ := trivial
  coordChange i j _ := change i j
  coordChange_self i _ _ v := by rw [change, if_pos rfl, ContinuousLinearMap.id_apply]
  continuousOn_coordChange _ _ := continuousOn_const
  coordChange_comp i j k _ _ v := by
    cases i <;> cases j <;> cases k <;> simp [change, swap_swap]

/-- The vector over `x` with the coordinates `(1, 0)` in the first trivialisation. -/
def frame (x : ℝ) : core.Fiber x := change false (core.indexAt x) ![1, 0]

theorem frame_of_ne {x : ℝ} (hx : x ≠ 0) : frame x = ![1, 0] :=
  congrArg (fun b => change false b ![1, 0]) (decide_eq_false hx)

theorem frame_zero : frame 0 = ![0, 1] :=
  (congrArg (fun b => change false b ![1, 0]) (decide_eq_true rfl)).trans
    (funext fun i => by fin_cases i <;> simp [change, swap])

theorem frame_ne_zero (x : ℝ) : frame x ≠ 0 := by
  by_cases hx : x = 0
  · subst hx
    rw [frame_zero]
    exact fun h => one_ne_zero (congrFun h 1)
  · rw [frame_of_ne hx]
    exact fun h => one_ne_zero (congrFun h 0)

theorem continuous_frame : Continuous fun x => TotalSpace.mk' (Fin 2 → ℝ) x (frame x) := by
  have h : (fun x => TotalSpace.mk' (Fin 2 → ℝ) x (frame x)) =
      fun x => (core.localTriv false).toOpenPartialHomeomorph.symm (x, ![1, 0]) := rfl
  rw [h]
  refine ContinuousOn.comp_continuous
    (core.localTriv false).toOpenPartialHomeomorph.continuousOn_symm
    (by fun_prop) fun x => ?_
  exact (core.localTriv false).mem_target.2 trivial

end SwapBundle
