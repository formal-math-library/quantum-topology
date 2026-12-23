/-
Coefficients on the closed disc with operators at all ends of a problem.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FarCoefficients

/-!
# Problems closed by operators

Operators with one end are put in at all ends of a linear problem with punctures, at small scales,
also at infinity.  What arises are coefficients on the closed disc.

## Main definitions

* `KnotContact.DiscProblem.IsClosedBy P C C' lam ν R κ η T`: such coefficients.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (scale)

/-- The coefficients `T` on the closed disc are those of `P` off its ends, that is farther than
`R * lam i` from the punctures and nearer than `1 / (R * ν)` to the origin.  Near the puncture `i`
they are within `η` of those of `C i` at the scale `lam i`, and far out within `η` of those of `C'`,
turned about, at the scale `ν`. -/
structure DiscProblem.IsClosedBy (P : DiscProblem) (C : Fin P.arity → EndOperator)
    (C' : EndOperator) (lam : Fin P.arity → ℝ) (ν R κ η : ℝ)
    (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)) : Prop where
  contDiff : ContDiff ℝ ∞ T.1
  contDiffOn : ContDiffOn ℝ ∞ T.2 upperHalf
  frame_eq : ∀ s : ℝ, (∀ i, R * lam i ≤ |s - P.puncture i|) → R * (ν * |s|) ≤ 1 →
    T.1 s = P.frame s
  potential_eq : ∀ z ∈ upperHalf, (∀ i, R * lam i ≤ ‖z - P.puncture i‖) → R * (ν * ‖z‖) ≤ 1 →
    T.2 z = P.potential z
  near_end : ∀ i, IsNearBy (scale {-Complex.I}) {z | lam i * ‖z‖ ≤ κ} η
    ((C i).frame, (C i).potential) (T.zoom (P.puncture i) (lam i))
  frame_far : ∀ s : ℝ, 1 ≤ ν * |s| → T.1 s = C'.frame (-1 / (ν * s))
  potential_far : ∀ z ∈ upperHalf, 1 ≤ ν * ‖z‖ → T.2 z = ν • invertForm C'.potential (ν * z)
  near_far : IsNearBy (‖·‖) {z | 1 ≤ κ * ‖z‖} η (Coefficients.far (C'.frame, C'.potential) ν) T

/-- Closed coefficients for weaker bounds. -/
theorem DiscProblem.IsClosedBy.mono {P : DiscProblem} {C : Fin P.arity → EndOperator}
    {C' : EndOperator} {lam : Fin P.arity → ℝ} {ν R κ κ' η η' : ℝ}
    {T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)}
    (h : P.IsClosedBy C C' lam ν R κ η T) (hκ : κ' ≤ κ) (hη0 : 0 ≤ η) (hη : η ≤ η') :
    P.IsClosedBy C C' lam ν R κ' η' T :=
  ⟨h.contDiff, h.contDiffOn, h.frame_eq, h.potential_eq,
    fun i => (h.near_end i).mono (fun _ hz => le_trans hz hκ) le_rfl hη0 ((one_mul η).trans_le hη)
      fun _ _ => (one_mul _).ge, h.frame_far, h.potential_far,
    h.near_far.mono (fun _ hz => le_trans hz (mul_le_mul_of_nonneg_right hκ (norm_nonneg _)))
      le_rfl hη0 ((one_mul η).trans_le hη) fun _ _ => (one_mul _).ge⟩

end KnotContact

end
