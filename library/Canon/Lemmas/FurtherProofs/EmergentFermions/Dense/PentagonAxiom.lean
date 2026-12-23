/-
The pentagon axiom of a homomorphism, from objects that cover.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.GeneratorHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.TensorCover

/-!
# The pentagon axiom at objects that cover

Natural associativity cells of a comparison of tensor products satisfy the axiom (HTA1) of a
monoidal homomorphism everywhere if they satisfy it at objects that cover all others.

* `FurtherProofs.EmergentFermions.hta1_of_cover`: this statement.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory TensorComparison
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)] {MM : MonoidalBicategory M} {MD : MonoidalBicategory D}
  (G : M ⥤ᵖ D) [∀ a b : M, (G.mapFunctor a b).Additive]

/-- **(HTA1) holds everywhere if it holds at objects that cover.** -/
theorem hta1_of_cover {ι : Type*} {R : ι → M}
    (hobj : ∀ X : M, ∃ c : ObjectCover R X, ∑ i, c.part i = 𝟙 (𝟙 X)) (hMD : MD.IsLinear k)
    (χ : (G.prod G).comp MD.tensor ⟶ MM.tensor.comp G)
    {ω : ∀ x y z, AssocCell (S := MM.toTensorAssociator) (S' := MD.toTensorAssociator) χ x y z}
    (hω : AssocCellNatural χ ω)
    (h : ∀ a b c d : ι, hta1Left χ ω MD.pentagonator (R a) (R b) (R c) (R d) =
      hta1Right χ ω MM.pentagonator (R a) (R b) (R c) (R d)) :
    HTA1 χ ω MM.pentagonator MD.pentagonator := by
  have := hMD.toLocallyLinear
  have hG (X : M) : ∃ c : ObjectCover R X, c.Splits G := by
    obtain ⟨c, hc⟩ := hobj X
    exact ⟨c, ObjectCover.Splits.comp (F := Pseudofunctor.id M) hc G⟩
  intro A B C E
  obtain ⟨a, ha⟩ := hG A
  obtain ⟨b, hb⟩ := hG B
  obtain ⟨c, hc⟩ := hG C
  obtain ⟨e, he⟩ := hG E
  refine ObjectCover.hom_ext (F := HigherFusion.Reduction.fourImages G MD)
    (((a.prod b).prod c).prod e) k (((ha.tensor hMD hb).tensor hMD hc).tensor hMD he) fun i ↦ ?_
  have hL := hta1Left_squareComm χ (f := a.point i.1.1.1) (g := b.point i.1.1.2)
    (h := c.point i.1.2) (i := e.point i.2) ω hω MD.pentagonator
  have hR := hta1Right_squareComm χ (f := a.point i.1.1.1) (g := b.point i.1.1.2)
    (h := c.point i.1.2) (i := e.point i.2) ω hω MM.pentagonator
  rw [← h] at hR
  exact (cancel_mono (hta1TargetNat χ _ _ _ _).hom).1 (hL.trans hR.symm)

end FurtherProofs.EmergentFermions

end
