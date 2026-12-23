/-
The centre of a tensor category equivalent to the category of vector spaces.
-/
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.TensorCat.CenterOfBraided
import Canon.Lemmas.TensorCat.Vec

/-!
# Tensor categories equivalent to the category of vector spaces

Let `V` be tensor equivalent to the category of finite-dimensional vector spaces over `k`.

* `FurtherTheorems.CentreMonoidality.exists_sum_through_unit`: the identity of every object of `V` is
  a sum of morphisms through the unit object.
* `FurtherTheorems.CentreMonoidality.isBraidedEquivalent_center`: the centre of `V` is braided
  equivalent to the category of finite-dimensional vector spaces.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace FurtherTheorems.CentreMonoidality

variable {k : Type w} [Field k] {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]
  [MonoidalCategory V]

/-- In a category tensor equivalent to the vector spaces the identity of every object is a sum of
morphisms through the unit object. -/
theorem exists_sum_through_unit (hV : IsTensorEquivalent k V (FGModuleCat.{w} k)) (x : V) :
    ∃ (n : ℕ) (p : Fin n → (x ⟶ 𝟙_ V)) (i : Fin n → (𝟙_ V ⟶ x)), ∑ a, p a ≫ i a = 𝟙 x := by
  obtain ⟨F, _, hF, _⟩ := hV
  have := hF.additive
  obtain ⟨n, p, i, hs⟩ : ∃ (n : ℕ) (p : Fin n → (F.obj x ⟶ 𝟙_ (FGModuleCat.{w} k)))
      (i : Fin n → (𝟙_ (FGModuleCat.{w} k) ⟶ F.obj x)), ∑ a, p a ≫ i a = 𝟙 (F.obj x) :=
    ⟨_, (fgModuleCatBasisBicone (F.obj x)).π, (fgModuleCatBasisBicone (F.obj x)).ι,
      fgModuleCatBasisBicone_total (F.obj x)⟩
  refine ⟨n, fun a => F.preimage (p a ≫ ε F), fun a => F.preimage (η F ≫ i a),
    F.map_injective ?_⟩
  rw [Functor.map_sum, F.map_id, ← hs]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [F.map_comp, F.map_preimage, F.map_preimage, Category.assoc, Functor.Monoidal.ε_η_assoc]

/-- The centre of the category of finite-dimensional vector spaces is braided equivalent to it. -/
theorem isBraidedEquivalent_center_fgModuleCat (k : Type w) [Field k] :
    IsBraidedEquivalent k (DrinfeldCenter (FGModuleCat.{w} k)) (FGModuleCat.{w} k) := by
  let F : FGModuleCat.{w} k ⥤ DrinfeldCenter (FGModuleCat.{w} k) := Center.ofBraided _
  have hE : F.IsEquivalence := isEquivalence_ofBraided (unitDetects_fgModuleCat k)
  let hM : F.Monoidal := inferInstanceAs (Center.ofBraided (FGModuleCat.{w} k)).Monoidal
  have hA : F.Additive := ⟨rfl⟩
  have hL : F.Linear k := ⟨fun _ _ => rfl⟩
  let hB : F.Braided :=
    { toMonoidal := hM
      braided := fun X Y => DrinfeldCenter.hom_ext
        ((Category.id_comp _).trans (Category.comp_id _).symm) }
  exact IsBraidedEquivalent.symm ⟨F, hB, IsTensorFunctor.of_isEquivalence F, hE⟩

variable [MonoidalPreadditive V] [MonoidalLinear k V]

/-- The centre of a category tensor equivalent to the vector spaces is braided equivalent to the
category of vector spaces. -/
theorem isBraidedEquivalent_center (hV : IsTensorEquivalent k V (FGModuleCat.{w} k)) :
    IsBraidedEquivalent k (DrinfeldCenter V) (FGModuleCat.{w} k) :=
  (DrinfeldCenter.isBraidedEquivalent_of_isTensorEquivalent (DrinfeldCenter.isInherited k V)
    (DrinfeldCenter.isInherited k _) hV).trans (isBraidedEquivalent_center_fgModuleCat k)

end FurtherTheorems.CentreMonoidality
