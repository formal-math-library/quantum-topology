import Canon.Lemmas.FurtherProofs.CoherentPoint.Chains
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Cochains with coefficients in isomorphic functors

Whether the cohomology of a small category vanishes in some degree depends only on the isomorphism
class of the coefficients.
-/

open CategoryTheory Simplicial Opposite

namespace CoherentPoint

variable {E : Type} [SmallCategory E] {A B : E ⥤ AddCommGrpCat.{0}}

/-- A natural transformation of the coefficients commutes with the sum over the faces of a chain. -/
theorem app_sum_faces (φ : A ⟶ B) {n : ℕ} (b : ∀ s : ComposableArrows Eᵒᵖ n, A.obj s.left.unop)
    (s : ComposableArrows Eᵒᵖ (n + 1)) :
    φ.app _ (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      A.map (faceHom s i) (b ((nerve Eᵒᵖ).δ i s))) =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      B.map (faceHom s i) (φ.app _ (b ((nerve Eᵒᵖ).δ i s))) := by
  simp only [map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg _ (NatTrans.naturality_apply φ (faceHom s i) _)

/-- The vanishing of cohomology passes to isomorphic coefficients. -/
theorem CohomologyVanishes.of_iso (e : A ≅ B) {n : ℕ} (h : CohomologyVanishes A n) :
    CohomologyVanishes B n := fun c hc => by
  obtain ⟨b, hb⟩ := h (fun s => e.inv.app _ (c s)) fun s =>
    (app_sum_faces e.inv c s).symm.trans ((congrArg _ (hc s)).trans (map_zero _))
  refine ⟨fun s => e.hom.app _ (b s), fun s => ?_⟩
  rw [← app_sum_faces, hb]
  exact Iso.inv_hom_id_apply (e.app _) _

end CoherentPoint
