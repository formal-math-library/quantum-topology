/-
The dimension of the morphism spaces in the image of a tensor functor with a free object.
-/
import Canon.BraidRep.Basic
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.Semisimple.TensorClass
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Morphisms between the images of a tensor functor with a free object

Let `R : E ⥤ D` be a linear monoidal functor and `F` an object of `E` which is free for `R`: the
morphisms `F ⟶ M` have the dimension of the morphisms `𝟙 ⟶ R M`.  If `F` is a finite direct sum
of objects `Z j`, then for an object `N` with a dual

`dim (R N ⟶ R N') = ∑ j, dim (Z j ⊗ N ⟶ N')`,

since `(R N ⟶ R N') ≃ (𝟙 ⟶ R (N' ⊗ N*))` and `(Z j ⟶ N' ⊗ N*) ≃ (Z j ⊗ N ⟶ N')`.  When the
`Z j` are the powers of one object, the first of them the unit, two consequences follow: a
faithful `R` is full on `N ⟶ N'` as soon as no non-zero morphism `Z^j ⊗ N ⟶ N'` with `0 < j`
exists, and a non-zero morphism `R N ⟶ R N'` forces a non-zero morphism `Z^j ⊗ N ⟶ N'`.

## Main results

* `TensorCat.finrank_map_hom_eq_sum`: the dimension formula.
* `TensorCat.map_surjective_of_forall_eq_zero`: the criterion for `R` to be full on `N ⟶ N'`.
* `TensorCat.exists_ne_zero_of_map_hom_ne_zero`: a non-zero morphism between the images is
  detected by a power of `Z`.
* `TensorCat.forall_exists_ne_zero_of_map_hom_ne_zero`,
  `TensorCat.forall_map_surjective_of_forall_eq_zero`: the same for all objects of a rigid
  category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v₁ v₂ u₁ u₂

namespace TensorCat

variable {k : Type w} [Field k]
  {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  (R : E ⥤ D) [R.Monoidal]

/-- For a monoidal functor `R` and an object `N` with dual `Nd`, the morphisms `R N ⟶ R N'`
have the dimension of the morphisms from the unit to `R (N' ⊗ Nd)`. -/
theorem finrank_map_hom_eq_finrank_unit_hom (N N' Nd : E) [ExactPairing N Nd] :
    finrank k (R.obj N ⟶ R.obj N') = finrank k (𝟙_ D ⟶ R.obj (N' ⊗ Nd)) := by
  let _ : ExactPairing (R.obj N) (R.obj Nd) := Functor.Monoidal.mapExactPairing R N Nd
  rw [← (Linear.homCongr k (λ_ (R.obj N)) (Iso.refl (R.obj N'))).finrank_eq,
    (Semisimple.tensorRightHomLinearEquiv (k := k) (𝟙_ D) (R.obj N) (R.obj Nd)
      (R.obj N')).finrank_eq]
  exact (Linear.homCongr k (Iso.refl (𝟙_ D)) (Functor.Monoidal.μIso R N' Nd)).finrank_eq

variable [Preadditive E] [Linear k E] [MonoidalPreadditive E] [MonoidalLinear k E]
  [∀ X Y : E, Module.Finite k (X ⟶ Y)]

/-- **The dimension formula.**  Let `F` be a free object for the monoidal functor `R`, the
direct sum of the objects `Z j`.  For an object `N` with a dual, the dimension of the space of
the morphisms `R N ⟶ R N'` is the sum of the dimensions of the spaces of the morphisms
`Z j ⊗ N ⟶ N'`. -/
theorem finrank_map_hom_eq_sum {ι : Type} [Fintype ι] {Z : ι → E} {c : Bicone Z}
    (hc : c.IsBilimit) {F : E} (e : c.pt ≅ F)
    (hF : ∀ M : E, finrank k (F ⟶ M) = finrank k (𝟙_ D ⟶ R.obj M))
    (N N' Nd : E) [ExactPairing N Nd] :
    finrank k (R.obj N ⟶ R.obj N') = ∑ j, finrank k (Z j ⊗ N ⟶ N') := by
  have : HasBiproduct Z := HasBiproduct.mk ⟨c, hc⟩
  rw [finrank_map_hom_eq_finrank_unit_hom R N N' Nd, ← hF,
    ← (Linear.homCongr k ((biproduct.uniqueUpToIso Z hc).symm ≪≫ e)
      (Iso.refl (N' ⊗ Nd))).finrank_eq,
    Semisimple.finrank_biproduct_hom_eq_sum]
  exact Finset.sum_congr rfl fun j _ =>
    (Semisimple.tensorRightHomLinearEquiv (k := k) (Z j) N Nd N').finrank_eq.symm

section Powers

variable {p : ℕ} {Z : E} {c : Bicone fun j : Fin p => BraidRep.tensorPow Z j}
  (hc : c.IsBilimit) {F : E} (e : c.pt ≅ F)
  (hF : ∀ M : E, finrank k (F ⟶ M) = finrank k (𝟙_ D ⟶ R.obj M))

include hc e hF

/-- **Detection.**  Let the free object of the monoidal functor `R` be the direct sum of the
powers `Z^j`, `j < p`.  If there is a non-zero morphism `R N ⟶ R N'`, with `N` an object with a
dual, then there is a non-zero morphism `Z^j ⊗ N ⟶ N'` for some `j < p`. -/
theorem exists_ne_zero_of_map_hom_ne_zero [∀ X Y : D, Module.Finite k (X ⟶ Y)]
    (N N' Nd : E) [ExactPairing N Nd] (h : ∃ f : R.obj N ⟶ R.obj N', f ≠ 0) :
    ∃ j : ℕ, j < p ∧ ∃ g : BraidRep.tensorPow Z j ⊗ N ⟶ N', g ≠ 0 := by
  by_contra hcon
  have hzero : ∀ j : Fin p, finrank k (BraidRep.tensorPow Z j ⊗ N ⟶ N') = 0 := fun j => by
    have : Subsingleton (BraidRep.tensorPow Z j ⊗ N ⟶ N') :=
      ⟨fun g g' => by
        have h0 : ∀ g : BraidRep.tensorPow Z j ⊗ N ⟶ N', g = 0 := fun g => by
          by_contra hg
          exact hcon ⟨j, j.2, g, hg⟩
        rw [h0 g, h0 g']⟩
    exact finrank_zero_of_subsingleton
  have hsum := finrank_map_hom_eq_sum R hc e hF N N' Nd
  rw [Finset.sum_eq_zero fun j _ => hzero j] at hsum
  have : Subsingleton (R.obj N ⟶ R.obj N') := finrank_zero_iff.1 hsum
  obtain ⟨f, hf⟩ := h
  exact hf (Subsingleton.elim f 0)

/-- **Fullness.**  Let the free object of the faithful linear monoidal functor `R` be the direct
sum of the powers `Z^j`, `j < p`.  If there is no non-zero morphism `Z^j ⊗ N ⟶ N'` with
`0 < j < p`, where `N` is an object with a dual, then every morphism `R N ⟶ R N'` is the image
of a morphism `N ⟶ N'`. -/
theorem map_surjective_of_forall_eq_zero [∀ X Y : D, Module.Finite k (X ⟶ Y)] [R.Additive]
    [R.Linear k] [R.Faithful] (hp : 0 < p) (N N' Nd : E) [ExactPairing N Nd]
    (h : ∀ j : ℕ, 0 < j → j < p → ∀ f : BraidRep.tensorPow Z j ⊗ N ⟶ N', f = 0) :
    Function.Surjective fun f : N ⟶ N' => R.map f := by
  have hsum := finrank_map_hom_eq_sum R hc e hF N N' Nd
  rw [Finset.sum_eq_single (⟨0, hp⟩ : Fin p)] at hsum
  · have h0 : finrank k (BraidRep.tensorPow Z 0 ⊗ N ⟶ N') = finrank k (N ⟶ N') :=
      (Linear.homCongr k (λ_ N) (Iso.refl N')).finrank_eq
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := R.mapLinearMap k (X := N) (Y := N')) (h0.symm.trans hsum.symm)).1
      R.map_injective
  · intro j _ hj
    have hj0 : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h0 => hj (Fin.ext h0)
    have : Subsingleton (BraidRep.tensorPow Z j ⊗ N ⟶ N') :=
      ⟨fun g g' => by rw [h j hj0 j.2 g, h j hj0 j.2 g']⟩
    exact finrank_zero_of_subsingleton
  · intro h0
    exact absurd (Finset.mem_univ _) h0

variable [∀ X Y : D, Module.Finite k (X ⟶ Y)] [RigidCategory E]

/-- Detection in a rigid category: a non-zero morphism `R N ⟶ R N'` forces a non-zero morphism
`Z^j ⊗ N ⟶ N'` for some `j < p`. -/
theorem forall_exists_ne_zero_of_map_hom_ne_zero (N N' : E)
    (h : ∃ f : R.obj N ⟶ R.obj N', f ≠ 0) :
    ∃ j : ℕ, j < p ∧ ∃ g : BraidRep.tensorPow Z j ⊗ N ⟶ N', g ≠ 0 :=
  exists_ne_zero_of_map_hom_ne_zero R hc e hF N N' Nᘁ h

/-- Fullness in a rigid category: if there is no non-zero morphism `Z^j ⊗ N ⟶ N'` with
`0 < j < p`, then every morphism `R N ⟶ R N'` is the image of a morphism `N ⟶ N'`. -/
theorem forall_map_surjective_of_forall_eq_zero [R.Additive] [R.Linear k] [R.Faithful]
    (hp : 0 < p) (N N' : E)
    (h : ∀ j : ℕ, 0 < j → j < p → ∀ f : BraidRep.tensorPow Z j ⊗ N ⟶ N', f = 0) :
    Function.Surjective fun f : N ⟶ N' => R.map f :=
  map_surjective_of_forall_eq_zero R hc e hF hp N N' Nᘁ h

end Powers

end TensorCat
