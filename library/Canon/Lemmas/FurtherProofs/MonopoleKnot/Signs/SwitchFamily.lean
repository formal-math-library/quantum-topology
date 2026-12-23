/-
The family of operators along which the sign of a trajectory is transported.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MovedPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SwitchedPath

/-!
# Transport along switched operators

The sign of a trajectory compares two pairs of borders by transport along operators in which the
path and the switch to the complex linear operator move in opposite directions.  If all paths are
moved in time, then only one of the two borders in each pair is far away.

## Main results

* `FurtherProofs.MonopoleKnot.pathOperator_shift`: operators along moved paths.
* `FurtherProofs.MonopoleKnot.transportSign_switchFamily_iff`: transport after a change of time.
-/

open Set Manifold MonopoleFloer
open SingularInstanton (Border TransportSign)
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

/-- Paths are moved in time. -/
theorem isTimeShift_shift {Y : Type*} : InstantonKnot.IsTimeShift (shift (Y := Y)) where
  isLinearMap _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  add a b v := funext fun t => congrArg v (by ring)
  zero v := funext fun t => congrArg v (sub_zero t)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- Moved slow paths are slow. -/
private theorem shift_mem_slowPaths [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {δ : ℝ} (c : ℝ)
    {v : ExtendedPath Y} (hv : v ∈ slowPaths Y δ) : shift c v ∈ slowPaths Y δ := by
  obtain ⟨w, hw, -⟩ := (arePaths_slowSections (he := he)).exists_move c ⟨v, hv⟩
  exact hw ▸ w.2

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} [MeasurableSpace Y] [BorelSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- **Operators along moved paths.** -/
theorem pathOperator_shift (γ : ℝ → BlownUp Y) (s : ℝ → ℝ) (c : ℝ) (v : ExtendedPath Y) :
    pathOperator he u q γ s (shift c v) =
      shift c (pathOperator he u q (fun t => γ (t + c)) (fun t => s (t + c)) v) := by
  have h (t : ℝ) : extendedTimeDeriv (shift c v) t = extendedTimeDeriv v (t - c) := by
    refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun i => ?_)
      (funext fun y => ?_))
    · exact deriv_comp_sub_const (f := fun s => (v s).1 y) c t
    · exact deriv_comp_sub_const (f := fun s => (v s).2.1 y i) c t
    · exact deriv_comp_sub_const (f := fun s => (v s).2.2 y) c t
  refine funext fun t => ?_
  simp only [pathOperator, shift, sub_add_cancel]
  exact congrArg (· + _) (h t)

variable {γ : EReal → BlownUp Y} {δ T : ℝ}
  {b c f g : Border (ExtendedPath Y) (ExtendedPath Y)} {s : ℤ}

/-- The operators for finite times. -/
theorem switchedOperator_coe (a b : ℝ) : switchedOperator he u q γ a b =
    pathOperator he u q (fun t => γ (t + b : ℝ)) fun t => Real.smoothTransition (-(t + a)) := by
  simp only [switchedOperator, ← EReal.coe_add]
  rfl

/-- **Transport after a change of time.** -/
theorem transportSign_switchFamily_iff [CompactSpace Y] :
    TransportSign (switchFamily he u q (fun t : ℝ => γ t) T) (slowPaths Y δ) (slowPaths Y δ)
        (evalForms Y)
        ((b.transport (shift T) (shift (-T))).append (f.transport (shift (-T)) (shift T)))
        ((c.transport (shift (-T)) (shift T)).append (g.transport (shift T) (shift (-T)))) s ↔
      TransportSign (fun x => switchedOperator he u q γ ((2 * T * (1 - x) : ℝ) : EReal)
          ((2 * T * x : ℝ) : EReal)) (slowPaths Y δ) (slowPaths Y δ) (evalForms Y)
        ((b.transport (shift 0) (shift (-0))).append
          (f.transport (shift (-(2 * T))) (shift (2 * T))))
        ((c.transport (shift (-(2 * T))) (shift (2 * T))).append
          (g.transport (shift 0) (shift (-0)))) s := by
  refine isTimeShift_shift.transportSign_iff (fun c _ => shift_mem_slowPaths he (δ := δ) c)
    (fun _ hl c => comp_shift_mem_evalForms hl c) fun x v => ?_
  rw [switchedOperator_coe, pathOperator_shift]
  simp only [switchFamily]
  congr 4 <;> exact funext fun t => by ring_nf

end FurtherProofs.MonopoleKnot
