import Canon.Lemmas.Algebra.Homology.KFlatLocal

/-!
# K-flatness at the local rings

A complex of modules is exact if its localisations at all maximal ideals are, and K-flat if these
are K-flat.

## Main results

* `FurtherNotions.KFlatTuples.exactAt_of_forall_maximal`: exactness.
* `FurtherNotions.KFlatTuples.isKFlat_of_forall_maximal`: K-flatness.
-/

universe u

open CategoryTheory Limits MonoidalCategory HomologicalComplex CochainComplex

noncomputable section

namespace FurtherNotions.KFlatTuples

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type u} [CommRing R]

/-- Elements of a localisation at a prime ideal are fractions, and those that vanish are killed by
an element outside the ideal. -/
theorem exists_of_isBaseChangeMap {S : Type u} [CommRing S] {φ : R →+* S} (P : Ideal R) [P.IsPrime]
    (hloc : letI := φ.toAlgebra; IsLocalization.AtPrime S P) {M N : Type u} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module S N] {u : M →+ N} (hu : φ.IsBaseChangeMap u) :
    (∀ y, ∃ s ∉ P, ∃ x, u x = φ s • y) ∧ ∀ x, u x = 0 → ∃ s ∉ P, s • x = 0 := by
  let := φ.toAlgebra
  let : Module R N := Module.compHom N φ
  have : IsScalarTower R S N := .of_algebraMap_smul fun _ _ => rfl
  let ul : M →ₗ[R] N := { u with map_smul' := hu.map_smul }
  have : IsLocalizedModule P.primeCompl ul := (isLocalizedModule_iff_isBaseChange _ S ul).2
    (hu.isBaseChange (φ := φ) rfl ul fun _ => rfl)
  refine ⟨fun y => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨x, s⟩, hx⟩ := IsLocalizedModule.surj P.primeCompl ul y
    exact ⟨s, s.2, x, hx.symm⟩
  · obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff P.primeCompl ul (m := x)).1 hx
    exact ⟨s, s.2, hs⟩

/-- If a flat extension of scalars makes a complex K-flat, its tensor products with acyclic
complexes become acyclic. -/
theorem exactAt_extend_tensorObj {S : Type u} [CommRing S] {φ : R →+* S} (hφ : φ.Flat)
    {C L : CochainComplex (ModuleCat.{u} R) ℤ} (hC : (extend φ C).IsKFlat) (hL : L.Acyclic)
    (n : ℤ) : (extend φ (HomologicalComplex.tensorObj C L)).ExactAt n := by
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} φ) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hφ
  have hL' : (extend φ L).Acyclic := fun m ↦ (hL m).map (ModuleCat.extendScalars φ)
  let rU := restrict φ (tensorUnit (ModuleCat.{u} S) (ComplexShape.up ℤ))
  let e (X : CochainComplex (ModuleCat.{u} R) ℤ) :
      restrict φ (extend φ X) ≅ HomologicalComplex.tensorObj rU X :=
    ((ModuleCat.restrictScalars φ).mapHomologicalComplex _).mapIso
      (HomologicalComplex.leftUnitor (extend φ X)).symm ≪≫ tensorExtendScalarsIso φ _ X
  let e' : restrict φ (extend φ (HomologicalComplex.tensorObj C L)) ≅
      restrict φ (HomologicalComplex.tensorObj (extend φ C) (extend φ L)) :=
    e (HomologicalComplex.tensorObj C L) ≪≫ (HomologicalComplex.associator rU C L).symm ≪≫
      HomologicalComplex₂.total.mapIso
        ((((curriedTensor (ModuleCat.{u} R)).mapBifunctorHomologicalComplex _ _).mapIso
          (e C).symm).app L) (ComplexShape.up ℤ) ≪≫
      (tensorExtendScalarsIso φ (extend φ C) L).symm
  have h₀ : (restrict φ
      (HomologicalComplex.tensorObj (extend φ C) (extend φ L))).ExactAt n :=
    (hC _ hL' n).map (ModuleCat.restrictScalars φ)
  exact (ShortComplex.exact_map_iff_of_faithful _ (ModuleCat.restrictScalars φ)).1
    (h₀.of_iso e'.symm)

variable {ι : Type*} (S : ι → Type u) [∀ i, CommRing (S i)] (φ : ∀ i, R →+* S i) (P : ι → Ideal R)
  [∀ i, (P i).IsPrime] (hloc : ∀ i, letI := (φ i).toAlgebra; IsLocalization.AtPrime (S i) (P i))
  (hP : ∀ M : Ideal R, M.IsMaximal → ∃ i, P i = M)

include hloc hP

/-- A complex is exact where its localisations at all maximal ideals are. -/
theorem exactAt_of_forall_maximal (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ)
    (h : ∀ i, (extend (φ i) K).ExactAt n) : K.ExactAt n := by
  rw [exactAt_iff' K (n - 1) n (n + 1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  intro (x : K.X n) (hx : K.d n (n + 1) x = 0)
  let I : Ideal R := (LinearMap.range (K.d (n - 1) n).hom).colon {(x : K.X n)}
  suffices I = ⊤ by
    obtain ⟨y, hy⟩ := Submodule.mem_colon_singleton.1 (show (1 : R) ∈ I from this ▸ trivial)
    exact ⟨y, hy.trans (one_smul R x)⟩
  by_contra hI
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨i, rfl⟩ := hP M hM
  let u (m : ℤ) : K.X m →+ (extend (φ i) K).X m := toExtend (φ i) K m
  have hu (m : ℤ) : (φ i).IsBaseChangeMap (u m) := ModuleCat.isBaseChangeMap_tmul (φ i) (K.X m)
  have key (m : ℤ) := exists_of_isBaseChangeMap (P i) (hloc i) (hu m)
  have hi := h i
  rw [exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hi
  obtain ⟨w, hw⟩ := hi (u n x) ((toExtend_d (φ i) K n (n + 1) x).trans
    ((congrArg (u (n + 1)) hx).trans (map_zero _)))
  obtain ⟨s, hs, y, hy⟩ := (key (n - 1)).1 w
  have hzero : u n (s • x - K.d (n - 1) n y) = 0 := by
    rw [map_sub, (hu n).map_smul, sub_eq_zero]
    refine Eq.trans ?_ (toExtend_d (φ i) K (n - 1) n y)
    change _ = (extend (φ i) K).d (n - 1) n (u (n - 1) y)
    rw [hy, map_smul]
    exact congrArg _ hw.symm
  obtain ⟨t, ht, h0⟩ := (key n).2 _ hzero
  refine (inferInstance : (P i).IsPrime).mem_or_mem (hIM ?_) |>.elim ht hs
  refine Submodule.mem_colon_singleton.2 ⟨t • y, ?_⟩
  rw [smul_sub, sub_eq_zero, ← mul_smul] at h0
  rw [map_smul, h0]

/-- A complex is K-flat if its localisations at all maximal ideals are. -/
theorem isKFlat_of_forall_maximal {C : CochainComplex (ModuleCat.{u} R) ℤ}
    (h : ∀ i, (extend (φ i) C).IsKFlat) : C.IsKFlat := fun L _ hL n =>
  exactAt_of_forall_maximal S φ P hloc hP _ n fun i =>
    exactAt_extend_tensorObj (by
      let := (φ i).toAlgebra
      have := hloc i
      exact IsLocalization.flat (S i) (P i).primeCompl) (h i) hL n

end FurtherNotions.KFlatTuples

end
