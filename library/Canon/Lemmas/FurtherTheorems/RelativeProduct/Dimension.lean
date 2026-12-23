import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.FurtherTheorems.RelativeProduct.CanonicalAlgebra
import Canon.Lemmas.TensorCat.FPGauss.Deligne
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.StrongFrobenius.Core
import Canon.Lemmas.TensorCat.WittGroup.LocalDimension
import Canon.FurtherTheorems.RelativeProduct

/-!
# The dimension of the relative product

The gluing algebra `⨁ₓ T (ι x*, κ x)` of a symmetric fusion category `E` has the dimension of `E`
(`FurtherTheorems.RelativeProduct.FPdim_eq_of_isGluingAlgebra`), so a relative product over `E` of two
extensions has the product of their dimensions, divided by the square of the dimension of `E`
(`FurtherTheorems.IsRelativeProduct.FPdimCat_mul_sq`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u₁ u₂ u₃ u₄ u₅ u₆

namespace FurtherTheorems

namespace RelativeProduct

open TensorCat TensorCat.CanonicalAlgebra Published3

variable {E : Type u₁} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E]
  [IsFusion ℂ E]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion ℂ M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [IsFusion ℂ N]
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [IsFusion ℂ P]
  (ι : E ⥤ M) [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]
  (κ : E ⥤ N) [κ.Braided] [κ.Additive] [κ.Linear ℂ] [κ.Full] [κ.Faithful]
  (T : M × N ⥤ P) [T.Monoidal]

/-- The dimension of a gluing algebra is that of the symmetric category. -/
theorem FPdim_eq_of_isGluingAlgebra (hT : IsDeligneProduct ℂ T) {A : P} [MonObj A]
    (hA : IsGluingAlgebra (ι.prod κ ⋙ T) A) : FPdim A = FPdimCat ℂ E := by
  classical
  let _ := CanonicalAlgebra.fintypeSimpleClass E
  let _ : RigidCategory E := IsMultitensor.rigidCategory ℂ E
  have := IsLocallyFinite.hasFiniteBiproducts ℂ P
  have : Fact (IsDeligneProduct ℂ T) := ⟨hT⟩
  obtain ⟨i, -⟩ := exists_glue_iso ι κ T hA
  let e := Fintype.equivFin (TensorCat.SimpleClass E)
  let S : Fin (Fintype.card (TensorCat.SimpleClass E)) → P := fun i =>
    summand (pairFunctor (RevBraided.toRev ι) κ (revRev T))
      (fun c : TensorCat.SimpleClass E => c.out) (fun c : TensorCat.SimpleClass E => (c.out)ᘁ)
      (e.symm i)
  let φ : ⨁ S ≅ glue ι κ T := biproduct.whiskerEquiv e.symm fun i => Iso.refl (S i)
  rw [← FrobeniusPerron.FPdim_eq_of_iso (φ ≪≫ i)]
  refine (FPdim_bicone ℂ (biproduct.bicone S) (biproduct.isBilimit S)).trans ?_
  rw [FPdimCat, finsum_eq_sum_of_fintype, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  let _ := IsLocallyFinite.toAbelian ℂ E
  let _ := IsLocallyFinite.toAbelian ℂ M
  let _ := IsLocallyFinite.toAbelian ℂ N
  have := preservesFiniteLimits_of_isSemisimple ℂ ι
  have := preservesFiniteColimits_of_isSemisimple ℂ ι
  have := preservesFiniteLimits_of_isSemisimple ℂ κ
  have := preservesFiniteColimits_of_isSemisimple ℂ κ
  change FPdim (T.obj (ι.obj ((e.symm i).out)ᘁ, κ.obj (e.symm i).out)) = _
  rw [hT.FPdim_map_prod, FrobeniusPerron.FPdim_map_obj ℂ ℂ ι, FrobeniusPerron.FPdim_map_obj ℂ ℂ κ,
    show FPdim (((e.symm i).out)ᘁ : E) = FPdim (e.symm i).out from
      GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion ℂ (e.symm i).out
        (((e.symm i).out)ᘁ : E), sq]

end RelativeProduct

open TensorCat

variable {E : Type u₁} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [IsFusion ℂ E]
  {C : Type u₂} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₆} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D]
  {M : Type u₃} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion ℂ M]
  {N : Type u₄} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [IsFusion ℂ N]
  {Z : Type u₅} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z] [IsFusion ℂ Z]
  {η : E ⥤ C} [η.Braided] {θ : E ⥤ D} [θ.Braided] {ι : C ⥤ M} [ι.Braided] {κ : D ⥤ N} [κ.Braided]
  {j : C ⥤ Z} [j.Braided] {l : D ⥤ Z} [l.Braided]

/-- The dimension of the relative product of two extensions is the product of their dimensions,
divided by the square of the dimension of `E`. -/
theorem IsRelativeProduct.FPdimCat_mul_sq (h : IsRelativeProduct η θ ι κ j l) :
    FPdimCat ℂ Z * FPdimCat ℂ E ^ 2 = FPdimCat ℂ M * FPdimCat ℂ N := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩, ⟨_, hM, _, _, _, _, _⟩,
    ⟨_, hN, _, _, _, _, _⟩, P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hb, A, _, _, hA, hG, H, _,
    _, _, _, -⟩ := h
  have : IsFusion ℂ P := hT.isFusion
  let _ : RightRigidCategory P := (IsMultitensor.rigidCategory ℂ P).toRightRigidCategory
  have hP : HasTrivialMugerCenter P := hasTrivialMugerCenter_of_isDeligneProduct hT hb hM hN
  have : IsFusion ℂ (LocalMod A) := LocalMod.isFusion_of_isNondegenerate ℂ hP hA
  have : MonoidalPreadditive E := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ E := IsMultitensor.monoidalLinear
  have h1 : FPdimCat ℂ Z = FPdimCat ℂ (LocalMod A) :=
    FPdimCat_eq_of_isTensorEquivalent ℂ ⟨H, inferInstance, IsTensorFunctor.of_isEquivalence H, ‹_›⟩
  rw [h1, ← RelativeProduct.FPdim_eq_of_isGluingAlgebra (η ⋙ ι) (θ ⋙ κ) T hT hG,
    LocalMod.FPdimCat_mul_FPdim_sq ℂ hP hA, hT.FPdimCat_eq_mul]

end FurtherTheorems
