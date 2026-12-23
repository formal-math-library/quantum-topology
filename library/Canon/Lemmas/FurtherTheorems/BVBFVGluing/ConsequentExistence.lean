/-
Consequent gauge fixings and their states exist.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.ConsequentState

/-!
# Consequent gauge fixings exist

Redshirts and an embedding of the residual fields orthogonal to them exist.  The representatives and
the propagator are combinations of joined forms.

## Main results

* `FurtherTheorems.BVBFVGluing.nonempty_consequentGaugeFixing`: **consequent gauge fixings exist.**
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} (c₁ : ResidualBases g₁) (c₂ : ResidualBases g₂)

include c₁ c₂ in
variable (G) in
/-- **Consequent gauge fixings exist.** -/
theorem nonempty_consequentGaugeFixing : Nonempty (ConsequentGaugeFixing G g₁ g₂) := by
  obtain ⟨chi, chiDual, eta, hJ⟩ := exists_isJoinedForms G c₁ c₂
  obtain ⟨J, hJf, deg, e, f, hdual, hcomplete⟩ := exists_redshirts G g₁ g₂
  obtain ⟨Φ, hΦ, horthA, horthB⟩ := exists_orthogonal_identification G g₁ g₂ hdual
  exact ⟨{
    toPieces := Φ
    isCompatible := hΦ
    Redshirt := J
    deg := deg
    redshirtA := e
    redshirtB := f
    dual := hdual
    complete := hcomplete
    orthogonalA := horthA
    orthogonalB := horthB
    repA := fun p x => ∑ r, pairCoordinateA c₁ c₂ _ _ r • degreeCast p (chi r)
    isGluedFieldA_repA := fun p x => isGluedFieldA_combination hJ _ _
    repB := fun q y => ∑ r, pairCoordinateB c₁ c₂ _ _ r • degreeCast q (chiDual r)
    isGluedFieldB_repB := fun q y => isGluedFieldB_combination hJ _ _
    propagator := eta + crossSum (fun j => -(-1 : ℝ) ^ (n * (deg j + 1)))
      (fun j => (∑ r, pairCoordinateA c₁ c₂ (e j) 0 r • degreeCast (deg j) (chi r) :
        Form P (deg j)))
      fun j => (∑ r, pairCoordinateB c₁ c₂ 0 (f j) r • degreeCast (n - deg j) (chiDual r) :
        Form P (n - deg j))
    isGlued_propagator := ⟨eta, _, _, isGluedPropagator_joined hJ,
      fun j => isGluedFieldA_combination hJ _ _, fun j => isGluedFieldB_combination hJ _ _,
      fun x u => by
        refine Eq.trans (congrArg (eta x u + ·) (crossSum_apply _ _ _ x u)) ?_
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => neg_mul _ _)⟩ }⟩

end FurtherTheorems.BVBFVGluing
