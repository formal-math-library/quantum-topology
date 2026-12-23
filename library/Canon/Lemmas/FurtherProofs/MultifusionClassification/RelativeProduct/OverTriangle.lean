import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Legs
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.OverAssociativity
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Triangle

/-!
# The triangle of the product over super vector spaces

The morphism `x ↦ (x, 1)` from a linear Gray category over `sVect` to its product over `sVect` with
one with one object is compatible with the associativity of the product.

## Main results

* `overLeg_comp_overAssoc`: the triangle.
-/

universe w u v

open CategoryTheory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells

/-- A morphism with the functor and the isomorphisms of `x ↦ (x, 1)`. -/
theorem heq_secondLeg {k : Type w} [Field k] [IsAlgClosed k] {ι κ : Type} [Subsingleton κ]
    (c : ι → κ) {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [BraidedCategory E] [IsMultifusion k E] (X : CentralCat.{w, u} k ι E)
    {G : LinearGrayCat.{w, u} k κ} {J J₀ : G.CentralFunctor E} (h : J₀ = J)
    {f : X ⟶ ⟨relativeProduct X ((⟨G, J₀⟩ : CentralCat.{w, u} k κ E).reindex c),
      productCentral X (D := (⟨G, J₀⟩ : CentralCat.{w, u} k κ E).reindex c)
        ((⟨G, J⟩ : CentralCat.{w, u} k κ E).reindex c).central⟩}
    (hf : f.functor = firstFactor c ⟨G, J₀⟩) (hf' : ∀ i e, cell (compatIso f i e).hom =
      cell (balance X ((⟨G, J₀⟩ : CentralCat.{w, u} k κ E).reindex c) i e)) :
    f ≍ secondLeg c X ⟨G, J⟩ := by
  subst h
  exact heq_of_eq (centralHom_ext hf fun i e =>
    (hf' i e).trans (cell_compatIso_secondLeg c X _ i e).symm)

end FurtherProofs.RelativeProduct

namespace FurtherProofs.MultifusionClassification

open RelativeProduct Cells

variable {k : Type u} [Field k] [IsAlgClosed k] {ι κ : Type} [Subsingleton κ] (c : ι → κ)
  (X D : CentralCat.{u, u} k ι (SuperVec k).1) (V : CentralCat.{u, u} k κ (SuperVec k).1)

theorem overLeg_heq : overLeg c X V ≍ secondLeg c X V :=
  heq_secondLeg c X (restrictCentral_identity V.central) (f := overLeg c X V) rfl fun _ _ => rfl

/-- **The triangle** of the product over `sVect`: the associativity takes the morphism `x ↦ (x, 1)`
from a product to the product of the identity and this morphism from the second factor. -/
theorem overLeg_comp_overAssoc :
    overLeg c (over X D) V ≫ overAssoc X D (V.reindex c) = overMap (𝟙 X) (overLeg c D V) := by
  have h₁ : overLeg c (over X D) V ≍ secondLeg c (secondProduct X D) V :=
    (overLeg_heq c (over X D) V).trans (congr_arg_heq (fun Z => secondLeg c Z V) (over_eq X D))
  have h₂ : overMap (𝟙 X) (overLeg c D V) ≍ mapSecond (𝟙 X) (secondLeg c D V) :=
    (overMap_heq _ _).trans (mapSecond_heq rfl rfl rfl (over_eq D (V.reindex c)) .rfl
      (overLeg_heq c D V))
  exact eq_of_heq ((heq_comp (over_eq X D) (over_over_eq X D (V.reindex c))
    (over_over_eq' X D (V.reindex c)) h₁ (overAssoc_heq X D (V.reindex c))).trans
      ((heq_of_eq (secondLeg_comp_secondAssoc c X D V)).trans h₂.symm))

end FurtherProofs.MultifusionClassification
