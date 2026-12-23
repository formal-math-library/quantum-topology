/-
Objects that centralize a homomorphism and 2-morphisms between images.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.SquareCancel
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.CellRelated
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Centralizes

/-!
# 2-morphisms between images at an object that centralizes

Let a half-braided object `X` centralize a central homomorphism `K`. Then the cells at `X` over the
images of 1-morphisms are inverse to the naturality squares of the half-braiding of `X`, so that
every 2-morphism between images is compatible with them at `X`.

* `FurtherProofs.EmergentFermions.legsComm_of_trivial`: squares that two trivialisations respect.
* `FurtherProofs.EmergentFermions.Centralizes.related`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section Trivial

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b : B} {D : a ⟶ a} {D' : b ⟶ b} {f g : a ⟶ b}

/-- If trivialisations of `D` and `D'` respect two squares from `D` to `D'`, then every 2-morphism
of their legs commutes with the squares. -/
theorem legsComm_of_trivial {P : f ≫ D' ≅ D ≫ f} {Q : g ≫ D' ≅ D ≫ g} (t : D ≅ 𝟙 a) (t' : D' ≅ 𝟙 b)
    (hP : P.hom ≫ t.hom ▷ f ≫ (λ_ f).hom = f ◁ t'.hom ≫ (ρ_ f).hom)
    (hQ : Q.hom ≫ t.hom ▷ g ≫ (λ_ g).hom = g ◁ t'.hom ≫ (ρ_ g).hom) (r : f ⟶ g) :
    LegsComm P Q r r := by
  unfold LegsComm
  rw [← cancel_mono (t.hom ▷ g ≫ (λ_ g).hom), Category.assoc, hQ, Category.assoc,
    whisker_exchange_assoc, leftUnitor_naturality, reassoc_of% hP, ← whisker_exchange_assoc,
    rightUnitor_naturality]

end Trivial

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}

/-- **2-morphisms between images are compatible at the objects that centralize.** -/
theorem Centralizes.related {K : CentralHomomorphism Br C} {X : HalfBraided C} (h : Centralizes K X)
    {a b : Z} {f g : a ⟶ b} (φ : K.map f ⟶ K.map g) :
    Related (K.cell f) (K.cell g) X.obj φ φ := by
  obtain ⟨t, ht, -⟩ := h
  obtain ⟨e, he : e.hom = X.braiding.app (K.obj a)⟩ := X.braiding.isEquivalence (K.obj a)
  exact FarTopology.Fusion.LegsComm.of_pasteNat (r := leftMap₂ X.obj φ)
    (he ▸ ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩) (legsComm_of_trivial (t a) (t b) (ht f) (ht g) _)
    (X.braiding.braid.naturality_naturality φ)

end FurtherProofs.EmergentFermions
