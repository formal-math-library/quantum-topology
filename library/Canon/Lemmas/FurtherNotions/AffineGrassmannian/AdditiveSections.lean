import Canon.Lemmas.AffineGrassmannian.AdditiveGroup
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points

/-!
# Functions of a point and a parameter

For algebras `A` and `R` an element `a ⊗ r` of `A ⊗ R` is a function on `Spec A × Spec R`, that is a
map to the additive group.

## Main results

* `AlgebraicGeometry.lift_comp_gaHom`: its value at a pair of points.
* `AlgebraicGeometry.lift_comp_parameterMap`: a map of parameters acts on the second factor.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HopfAlgebra
open scoped TensorProduct

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] {A B R S : Type u} [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The value of the function `a ⊗ r` at a pair of points is the product of the values. -/
theorem lift_comp_gaHom (f : A →ₐ[k] B) (g : R →ₐ[k] B) (a : A) (r : R) :
    lift (algHomEquivSpec f) (algHomEquivSpec g) ≫ (specTensorIso A R).inv ≫
        algHomEquivSpec (gaHom k (a ⊗ₜ[k] r)) = algHomEquivSpec (gaHom k (f a * g r)) := by
  rw [← algHomEquivSpec_lift_comp_specTensorIso, Category.assoc, Iso.hom_inv_id_assoc,
    ← algHomEquivSpec_comp, comp_gaHom, Algebra.TensorProduct.lift_tmul]

/-- A map of parameters acts on the second factor of the function `a ⊗ r`. -/
theorem lift_comp_parameterMap (φ : R →ₐ[k] S) {U : Over (Spec (CommRingCat.of k))}
    (c : U ⟶ (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)))
    (s : U ⟶ (Spec (CommRingCat.of S)).asOver (Spec (CommRingCat.of k))) (a : A) (r : R) :
    lift c (s ≫ algHomEquivSpec φ) ≫ (specTensorIso A R).inv ≫
        algHomEquivSpec (gaHom k (a ⊗ₜ[k] r)) =
      lift c s ≫ (specTensorIso A S).inv ≫ algHomEquivSpec (gaHom k (a ⊗ₜ[k] φ r)) := by
  have h : lift c (s ≫ algHomEquivSpec φ) ≫ (specTensorIso A R).inv = lift c s ≫
      (specTensorIso A S).inv ≫
        algHomEquivSpec (Algebra.TensorProduct.map (AlgHom.id k A) φ) := by
    rw [← cancel_mono (specTensorIso A R).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, specTensorIso_hom_fst, lift_fst, ← algHomEquivSpec_comp]
      rw [show (Algebra.TensorProduct.map (AlgHom.id k A) φ).comp
        Algebra.TensorProduct.includeLeft = Algebra.TensorProduct.includeLeft by ext; simp,
        specTensorIso_inv_includeLeft, lift_fst]
    · simp only [Category.assoc, specTensorIso_hom_snd, lift_snd, ← algHomEquivSpec_comp]
      rw [show (Algebra.TensorProduct.map (AlgHom.id k A) φ).comp
        Algebra.TensorProduct.includeRight = Algebra.TensorProduct.includeRight.comp φ by ext; simp,
        algHomEquivSpec_comp, specTensorIso_inv_includeRight_assoc, lift_snd_assoc]
  rw [reassoc_of% h, ← algHomEquivSpec_comp, comp_gaHom, Algebra.TensorProduct.map_tmul]
  rfl

end AlgebraicGeometry
