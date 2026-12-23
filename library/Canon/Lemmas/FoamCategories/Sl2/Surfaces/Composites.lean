/-
Composites of drawn foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Drawing
import Canon.Lemmas.LinkPoly.FoamEvaluation.BottomDots
import Canon.LinkPoly.FoamEvaluation.FoamMap

/-!
# Composites of drawn foams

* `FoamCat.Sl2.Draws.trans`: surfaces drawn one above the other.
* `FoamCat.Sl2.Draws.exists_adjoint`: a surface may be joined to the foam that closes it off.
-/

open PresentedBicategory GlFoam GlFoam.Brick

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {ℓ : Labels m} {p q r : Rows m} {H₀ H₁ H : ℤ × ℤ →₀ ℤ}
  {d d' : List (Layer (Rung m) (Gen m))} {n n' : SymPoly 2 ℤ}

/-- **Surfaces drawn one above the other.** -/
theorem Draws.trans {T : Continuation H₀ H₁} {T' : Continuation H₁ H} (h : Draws ℓ p r d n T)
    (h' : Draws ℓ r q d' n' T') :
    Draws ℓ p q (d ++ d') (n' * n) fun Γ X => T' Γ (T Γ X) := by
  induction h' with
  | refl _ => simpa using h
  | up r _ hS hs ih => exact .up r ih hS hs
  | down r _ hS hs ih => exact .down r ih hS hs
  | move g hg hr _ hS hs ih =>
    rw [← List.append_assoc, smul_mul_assoc]
    exact .move g hg hr ih hS hs
  | exchange g hg hr _ hS hS' hb hs ih =>
    exact List.append_assoc d _ _ ▸ .exchange g hg hr ih hS hS' hb hs
  | dot g hg hr _ e he ih =>
    rw [← List.append_assoc, neg_mul]
    exact .dot g hg hr ih e he
  | rungDot g hg hr _ e he ih =>
    rw [← List.append_assoc, neg_mul]
    exact .rungDot g hg hr ih e he
  | param g hg hr _ ih =>
    rw [← List.append_assoc, mul_assoc]
    exact .param g hg hr ih

/-- The surface of a diagram may be joined to the foam that closes it off. -/
theorem Draws.exists_adjoint {T : Continuation H₀ H} (h : Draws ℓ p q d n T)
    (B : FoamBetween (web H) PlaneWeb.empty) :
    ∃ B' : FoamBetween (web H₀) PlaneWeb.empty, ∀ A : FoamBetween PlaneWeb.empty (web H₀),
      ((T _ A).stack B).toDecoratedFoam.polynomialValue 2 ℤ =
        (A.stack B').toDecoratedFoam.polynomialValue 2 ℤ := by
  induction h with
  | refl _ => exact ⟨B, fun _ => rfl⟩
  | up r _ hS hs ih =>
    obtain ⟨B', h'⟩ := ih (FoamBetween.stack _ B)
    exact ⟨B', fun A => (polynomialValue_stack_assoc 2 ℤ _ _ _).trans (h' A)⟩
  | down r _ hS hs ih =>
    obtain ⟨B', h'⟩ := ih (FoamBetween.stack _ B)
    exact ⟨B', fun A => (polynomialValue_stack_assoc 2 ℤ _ _ _).trans (h' A)⟩
  | move g hg hr _ hS hs ih =>
    obtain ⟨B', h'⟩ := ih (FoamBetween.stack _ B)
    exact ⟨B', fun A => (polynomialValue_stack_assoc 2 ℤ _ _ _).trans (h' A)⟩
  | exchange g hg hr _ hS hS' hb hs ih =>
    obtain ⟨B', h'⟩ := ih (FoamBetween.stack _ (FoamBetween.stack _ B))
    exact ⟨B', fun A => (polynomialValue_stack_assoc 2 ℤ _ _ _).trans
      ((polynomialValue_stack_assoc 2 ℤ _ _ _).trans (h' A))⟩
  | dot g hg hr _ e he ih =>
    obtain ⟨B', h'⟩ := ih (B.withBottomDot e)
    exact ⟨B', fun A => (FoamBetween.value_withTopDot_stack _ B e).trans (h' A)⟩
  | rungDot g hg hr _ e he ih =>
    obtain ⟨B', h'⟩ := ih (B.withBottomDot e)
    exact ⟨B', fun A => (FoamBetween.value_withTopDot_stack _ B e).trans (h' A)⟩
  | param g hg hr _ ih => exact ih B

end FoamCat.Sl2
