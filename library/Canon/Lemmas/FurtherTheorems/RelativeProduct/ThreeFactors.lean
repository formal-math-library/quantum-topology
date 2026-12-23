import Canon.Lemmas.DeligneProduct.Variables
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.WittGroup.DeligneFPdim
import Canon.Lemmas.TensorCat.WittRelation.ProductExists

/-!
# Deligne products of three categories

* `FurtherTheorems.RelativeProduct.exists_three_factors`: three non-degenerate braided fusion
  categories lie in their Deligne product as subcategories that centralize each other.
* `FurtherTheorems.RelativeProduct.centralize_obj_of_isDeligneProduct`: what is centralized by the
  images of two categories is centralized by the image of their Deligne product.
-/

universe v u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Limits TensorCat

namespace FurtherTheorems.RelativeProduct

variable {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]

section Factors

variable [IsFusion ℂ M] [IsFusion ℂ N]

/-- Two non-degenerate braided fusion categories have a non-degenerate Deligne product. -/
theorem exists_isDeligneProduct (hM : HasTrivialMugerCenter M) (hN : HasTrivialMugerCenter N) :
    ∃ (P : Type (max 1 u₁ u₂)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear ℂ P)
      (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : IsFusion ℂ P) (T : M × N ⥤ P)
      (_ : T.Monoidal), IsDeligneProduct ℂ T ∧ IsProdBraided T ∧ HasTrivialMugerCenter P := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := M)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := N)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := N)
  let _ : RigidCategory M := IsMultitensor.rigidCategory ℂ M
  let _ : RigidCategory N := IsMultitensor.rigidCategory ℂ N
  have := IsLocallyFinite.hasFiniteBiproducts ℂ M
  have := IsLocallyFinite.hasFiniteBiproducts ℂ N
  let _ := matCompletionLinear ℂ (LinearProduct ℂ M N)
  have hT := DeligneProduct.isDeligneProduct_box ℂ M N
  have hb := DeligneProduct.isProdBraided_box ℂ M N
  let _ : RigidCategory (DeligneProduct ℂ M N) := hT.nonempty_rigidCategory.some
  exact ⟨DeligneProduct ℂ M N, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hT.isFusion, DeligneProduct.box ℂ M N, DeligneProduct.boxMonoidal ℂ M N, hT, hb,
    hasTrivialMugerCenter_of_isDeligneProduct hT hb hM hN⟩

variable {Q : Type u₃} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [BraidedCategory Q] [IsFusion ℂ Q]

/-- Three braided fusion categories with trivial Müger centre lie in a braided fusion category with
trivial Müger centre, their Deligne product, as subcategories that centralize each other. -/
theorem exists_three_factors (hM : HasTrivialMugerCenter M) (hN : HasTrivialMugerCenter N)
    (hQ : HasTrivialMugerCenter Q) :
    ∃ (R : Type (max 1 u₁ u₂ u₃)) (_ : Category.{v} R) (_ : Preadditive R) (_ : Linear ℂ R)
      (_ : MonoidalCategory R) (_ : BraidedCategory R) (_ : IsFusion ℂ R)
      (m : M ⥤ R) (_ : m.Braided) (n : N ⥤ R) (_ : n.Braided) (q : Q ⥤ R) (_ : q.Braided),
      HasTrivialMugerCenter R ∧ FPdimCat ℂ R = FPdimCat ℂ M * FPdimCat ℂ N * FPdimCat ℂ Q ∧
      m.Additive ∧ m.Linear ℂ ∧ n.Additive ∧ n.Linear ℂ ∧ q.Additive ∧ q.Linear ℂ ∧
      (∀ x y, Centralize (m.obj x) (n.obj y)) ∧ (∀ x y, Centralize (m.obj x) (q.obj y)) ∧
      ∀ x y, Centralize (n.obj x) (q.obj y) := by
  obtain ⟨P, _, _, _, _, _, _, T, _, hT, hb, hP⟩ := exists_isDeligneProduct hM hN
  obtain ⟨R, _, _, _, _, _, _, S, _, hS, hb', hR⟩ := exists_isDeligneProduct hP hQ
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have : Fact (IsProdBraided S) := ⟨hb'⟩
  have := hT.additive_fstFunctor
  have := hT.linear_fstFunctor
  have := hT.additive_sndFunctor
  have := hT.linear_sndFunctor
  have := hS.additive_fstFunctor
  have := hS.linear_fstFunctor
  have := hS.additive_sndFunctor
  have := hS.linear_sndFunctor
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fstFunctor T ⋙ fstFunctor S, inferInstance, sndFunctor T ⋙ fstFunctor S,
    inferInstance, sndFunctor S, inferInstance, hR, by rw [hS.FPdimCat_eq_mul, hT.FPdimCat_eq_mul],
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun x y => ?_, fun x y => PrTensorLemmas.centralize_sectL_sectR hb' _ _,
    fun x y => PrTensorLemmas.centralize_sectL_sectR hb' _ _⟩
  exact Centralize.map (fstFunctor S) (PrTensorLemmas.centralize_sectL_sectR hb x y)

end Factors

omit [MonoidalCategory M] [BraidedCategory M] [MonoidalCategory N] [BraidedCategory N] in
/-- An object that is centralized by the images of `M` and `N` is centralized by the image of their
Deligne product. -/
theorem centralize_obj_of_isDeligneProduct {P : Type u₃} [Category.{v} P] [Preadditive P]
    [Linear ℂ P] {R : Type u₄} [Category.{v} R] [Preadditive R] [MonoidalCategory R]
    [BraidedCategory R] [MonoidalPreadditive R] {T : M × N ⥤ P} (hT : IsDeligneProduct ℂ T)
    (Φ : P ⥤ R) [Φ.Additive] {F : M ⥤ R} {G : N ⥤ R} (e : T ⋙ Φ ≅ F.prod G ⋙ tensor R) {Z : R}
    (hF : ∀ x, Centralize (F.obj x) Z) (hG : ∀ y, Centralize (G.obj y) Z) (X : P) :
    Centralize (Φ.obj X) Z := by
  obtain ⟨n, x, y, b, ⟨hb⟩, ⟨i⟩⟩ := hT.exists_biproduct X
  exact Centralize.of_iso_left (Φ.mapIso i) (Centralize.of_isBilimit (isBilimitOfPreserves Φ hb)
    fun j => Centralize.of_iso_left (e.app (x j, y j)).symm ((hF (x j)).tensor_left (hG (y j))))

end FurtherTheorems.RelativeProduct
