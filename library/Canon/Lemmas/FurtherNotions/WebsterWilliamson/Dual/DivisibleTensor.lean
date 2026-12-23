import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.GroupSections
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TorsionComplexes
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction

/-!
# Tensor products with divisible presheaves

If the sections of a presheaf of groups are locally divisible by `ℓ` and have no `ℓ`-torsion, then
the tensor products with the multiples of powers of `ℓ` and with the integers agree. So its tensor
products with torsion complexes are zero.

## Main results

* `WebsterWilliamson.isZero_groupTensor_of_isLevelTorsion`
-/

open CategoryTheory DerivedCategory Limits MonoidalCategory Opposite TensorProduct

noncomputable section

namespace WebsterWilliamson

open QuotientStack Charts

section Double

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}

theorem isIso_sheafTensor_map_map {R : Type} [CommRing R] {P P' Q : Cᵒᵖ ⥤ ModuleCat.{0} R}
    {f : P ⟶ P'} (hf : J.W (Q ◁ f)) (N : Sheaf J (ModuleCat.{0} R)) :
    IsIso (((sheafTensor J R).obj Q).map (((sheafTensor J R).map f).app N)) := by
  refine (NatIso.isIso_map_iff (sheafifyTensorIso J Q) (f ▷ N.obj)).1 ((J.W_iff _).1 ?_)
  change J.W (Q ◁ f ▷ N.obj)
  rw [whisker_assoc_symm, J.W.cancel_left_of_respectsIso, J.W.cancel_right_of_respectsIso]
  exact MorphismProperty.whiskerRight_mem J.W _ hf N.obj

theorem isIso_groupTensor_map_map (ℓ : ℕ) [Fact ℓ.Prime] {I I' M : Cᵒᵖ ⥤ ModuleCat.{0} ℤ}
    {σ : I ⟶ I'} (hσ : J.W (M ◁ σ)) (N : Sheaf J (ModuleCat.{0} ℤ_[ℓ])) :
    IsIso (((groupTensor J ℓ).obj M).map (((groupTensor J ℓ).map σ).app N)) := by
  let T := ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[ℓ])
  have : T.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj _).isLeftAdjoint
  have h : J.W (((Functor.whiskeringRight Cᵒᵖ _ _).obj T).map (M ◁ σ)) :=
    J.W_of_preservesSheafification T _ hσ
  rw [Functor.Monoidal.map_whiskerLeft, J.W.cancel_left_of_respectsIso,
    J.W.cancel_right_of_respectsIso] at h
  exact isIso_sheafTensor_map_map h N

end Double

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {S : QuotientStack k} {ℓ : ℕ} {M : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} ℤ}
  [Presheaf.IsLocallySurjective (etaleTopology S F) (ℓ • 𝟙 M)]

theorem isLocallySurjective_pow_nsmul (n : ℕ) :
    Presheaf.IsLocallySurjective (etaleTopology S F) (ℓ ^ n • 𝟙 M) := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul]
    infer_instance
  | succ n ih =>
    rw [show ℓ ^ (n + 1) • 𝟙 M = (ℓ ^ n • 𝟙 M) ≫ (ℓ • 𝟙 M) by simp [pow_succ', mul_smul]]
    infer_instance

variable [Fact ℓ.Prime] [h' : IsTorsionFree ℓ M]

/-- The tensor products of a divisible presheaf with the multiples of powers of `ℓ` and with the
integers agree. -/
theorem W_whiskerLeft_levelIdealι : (etaleTopology S F).W (M ◁ levelIdealι F S ℓ) := by
  have : Presheaf.IsLocallyInjective (etaleTopology S F) (M ◁ levelIdealι F S ℓ) := by
    refine Presheaf.isLocallyInjective_of_injective _ _ fun p ↦ ?_
    let a : ℤ := (ℓ : ℤ) ^ p.unop.level
    let e : ℤ ≃ₗ[ℤ] Ideal.span {a} := LinearEquiv.toSpanNonzeroSingleton ℤ ℤ a
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero))
    refine Function.Injective.of_comp_right (g := LinearMap.lTensor (M.obj p) e.toLinearMap) ?_
      (LinearMap.lTensor_surjective (M.obj p) (g := e.toLinearMap) e.surjective)
    have key (t : M.obj p ⊗[ℤ] ℤ) : LinearMap.lTensor (M.obj p) (Submodule.subtype _)
        (LinearMap.lTensor (M.obj p) e.toLinearMap t) = ℓ ^ p.unop.level • t := by
      induction t with
      | zero => rw [map_zero, map_zero, smul_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
      | tmul m z =>
        refine Eq.trans ?_ (TensorProduct.tmul_smul (ℓ ^ p.unop.level) m z)
        exact congrArg (m ⊗ₜ[ℤ] ·) ((mul_comm z a).trans (by rw [nsmul_eq_mul, Nat.cast_pow]))
    have h := (h'.injective_nsmul p).iterate p.unop.level
    rw [smul_iterate] at h
    let i := TensorProduct.rid ℤ (M.obj p)
    exact fun s t hst ↦ i.injective (h ((map_nsmul i _ s).symm.trans
      ((congrArg i ((key s).symm.trans (hst.trans (key t)))).trans (map_nsmul i _ t))))
  have : Presheaf.IsLocallySurjective (etaleTopology S F) (M ◁ levelIdealι F S ℓ) := ⟨fun {p} s ↦ by
    obtain ⟨m, rfl⟩ := (TensorProduct.rid ℤ (M.obj (op p))).symm.surjective s
    have := isLocallySurjective_pow_nsmul (M := M) (ℓ := ℓ) p.level
    refine (etaleTopology S F).superset_covering ?_
      (Presheaf.imageSieve_mem (etaleTopology S F) (ℓ ^ p.level • 𝟙 M) m)
    rintro q f ⟨t, ht⟩
    refine ⟨t ⊗ₜ[ℤ] ⟨(ℓ : ℤ) ^ p.level, Ideal.mem_span_singleton.2 (pow_dvd_pow _ f.level_le)⟩, ?_⟩
    change t ⊗ₜ[ℤ] ((ℓ : ℤ) ^ p.level : ℤ) = M.map f.op m ⊗ₜ[ℤ] (1 : ℤ)
    rw [← ht]
    refine Eq.trans ?_ (TensorProduct.smul_tmul (ℓ ^ p.level) t (1 : ℤ)).symm
    rw [nsmul_one, Nat.cast_pow]⟩
  exact (etaleTopology S F).W_of_isLocallyBijective _

/-- The tensor product of a divisible presheaf with a torsion complex is zero. -/
theorem isZero_groupTensor_of_isLevelTorsion {N : WeilComplex S F ℓ} (hN : IsLevelTorsion ℓ N) :
    IsZero (((groupTensor (etaleTopology S F) ℓ).obj M).mapDerivedPlus.obj N) := by
  let T := (groupTensor (etaleTopology S F) ℓ).obj M
  let α := (groupTensor (etaleTopology S F) ℓ).map (levelIdealι F S ℓ)
  have h : IsIso (T.mapDerivedPlus.map ((NatTrans.mapDerivedPlus α).app N)) := by
    have h := isIso_map_mapDerived T α (isIso_groupTensor_map_map ℓ W_whiskerLeft_levelIdealι) N.obj
    rw [← NatTrans.ι_map_mapDerivedPlus_app] at h
    exact @isIso_of_reflects_iso _ _ _ _ _ _ _ Plus.ι h _
  rw [show (NatTrans.mapDerivedPlus α).app N = 0 from hN, Functor.map_zero] at h
  obtain ⟨e, -⟩ := exists_groupTensor_const_iso (etaleTopology S F) ℓ
  exact ((isIsoZero_iff_source_target_isZero _ _).1 h).2.of_iso (T.mapDerivedPlus.mapIso
    ((NatIso.mapDerivedPlus e ≪≫ Functor.mapDerivedPlusId _).symm.app N))

end WebsterWilliamson
