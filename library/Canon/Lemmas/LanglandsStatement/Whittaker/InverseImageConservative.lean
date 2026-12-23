import Canon.Lemmas.Algebra.Homology.SemifreeResolutionFunctor
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImage
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Inverse images to a flat cover are jointly conservative

Let `R → S i` be flat maps of algebras under which only the zero module has all inverse images
zero, as for `R[1/fᵢ]` when the `fᵢ` generate the unit ideal. Inverse images of modules over the
operators then jointly reflect isomorphisms, those of complexes jointly reflect
quasi-isomorphisms, and the functors they induce on derived categories jointly reflect
isomorphisms.

## Main results

* `DerivedGeometry.SmoothCrystals.isIso_of_forall_isIso_inverseImage`: modules.
* `DerivedGeometry.SmoothCrystals.quasiIso_of_forall_quasiIso_inverseImage`: complexes.
* `DerivedGeometry.SmoothCrystals.isIso_of_forall_isIso_derivedInverseImage`: derived categories.
* `DerivedGeometry.SmoothCrystals.isIso_of_forall_isIso_resolvedInverseImage`: the same for
  functors given on semifree resolutions.
* `DerivedGeometry.SmoothCrystals.subsingleton_of_forall_subsingleton_away`: basic opens.
-/

noncomputable section

open CategoryTheory Limits TensorProduct

universe u

namespace DerivedGeometry.SmoothCrystals

/-- A module with zero localisations at elements generating the unit ideal is zero. -/
theorem subsingleton_of_forall_subsingleton_away {R : Type u} [CommRing R] {ι : Type*} (f : ι → R)
    (hf : Ideal.span (Set.range f) = ⊤) {S : ι → Type u} [∀ i, CommRing (S i)]
    [∀ i, Algebra R (S i)] [∀ i, IsLocalization.Away (f i) (S i)] (M : Type u) [AddCommGroup M]
    [Module R M] (h : ∀ i, Subsingleton (S i ⊗[R] M)) : Subsingleton M := by
  refine subsingleton_of_forall_eq 0 fun m => ?_
  have hm : ∀ i, f i ∈ Ideal.radical (LinearMap.ker (LinearMap.toSpanSingleton R M m)) :=
      fun i => by
    have hloc : IsLocalizedModule (Submonoid.powers (f i)) (TensorProduct.mk R (S i) M 1) :=
      (isLocalizedModule_iff_isBaseChange (Submonoid.powers (f i)) (S i) _).2
        (TensorProduct.isBaseChange R M (S i))
    obtain ⟨⟨_, N, rfl⟩, hN⟩ := hloc.exists_of_eq (x₁ := m) (x₂ := 0) (Subsingleton.elim _ _)
    exact ⟨N, by simpa [Submonoid.smul_def] using hN⟩
  have htop : Ideal.radical (LinearMap.ker (LinearMap.toSpanSingleton R M m)) = ⊤ :=
    top_le_iff.1 (hf ▸ Ideal.span_le.2 (Set.range_subset_iff.2 hm))
  rw [Ideal.radical_eq_top] at htop
  simpa using (htop ▸ Submodule.mem_top :
    (1 : R) ∈ LinearMap.ker (LinearMap.toSpanSingleton R M m))

attribute [local instance] functionsModule

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]
  {ι : Type*} {S : ι → Type u} [∀ i, CommRing (S i)] [∀ i, Algebra k (S i)]
  [∀ i, Algebra R (S i)] [∀ i, IsScalarTower k R (S i)] [∀ i, Module.Flat R (S i)]
  (hS : ∀ (M : Type u) [AddCommGroup M] [Module R M],
    (∀ i, Subsingleton (S i ⊗[R] M)) → Subsingleton M)

include hS in
/-- **Inverse images to a cover jointly reflect isomorphisms of modules.** -/
theorem isIso_of_forall_isIso_inverseImage {M N : ModuleCat.{u} (differentialOperators k R)}
    (φ : M ⟶ N) (h : ∀ i, IsIso ((inverseImage k R (S i)).map φ)) : IsIso φ := by
  have hb : ∀ i, Function.Bijective (LinearMap.lTensor (S i) (functionsMap φ)) := fun i =>
    (ConcreteCategory.isIso_iff_bijective ((inverseImage k R (S i)).map φ)).1 (h i)
  refine (ConcreteCategory.isIso_iff_bijective φ).2 ⟨?_, ?_⟩
  · refine LinearMap.ker_eq_bot.1 (Submodule.subsingleton_iff_eq_bot.1
      (hS (LinearMap.ker (functionsMap φ)) fun i => subsingleton_of_forall_eq 0 fun x => ?_))
    refine Module.Flat.lTensor_preserves_injective_linearMap (M := S i)
      (LinearMap.ker (functionsMap φ)).subtype (Submodule.injective_subtype _) ((hb i).1 ?_)
    rw [map_zero, map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      LinearMap.comp_ker_subtype, LinearMap.lTensor_zero, LinearMap.zero_apply]
  · refine LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1
      (hS (N ⧸ LinearMap.range (functionsMap φ)) fun i => subsingleton_of_forall_eq 0 fun x => ?_))
    obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective (S i)
      (Submodule.mkQ_surjective (LinearMap.range (functionsMap φ))) x
    obtain ⟨z, rfl⟩ := (hb i).2 y
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.range_mkQ_comp,
      LinearMap.lTensor_zero, LinearMap.zero_apply]

include hS in
/-- **Inverse images to a cover jointly reflect quasi-isomorphisms.** -/
theorem quasiIso_of_forall_quasiIso_inverseImage
    {K L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (φ : K ⟶ L)
    (h : ∀ i, QuasiIso (((inverseImage k R (S i)).mapHomologicalComplex _).map φ)) :
    QuasiIso φ := by
  refine ⟨fun n => (quasiIsoAt_iff φ n).2 ?_⟩
  let γ : ShortComplex.LeftHomologyMapData
      ((HomologicalComplex.shortComplexFunctor _ _ n).map φ)
      (K.sc n).leftHomologyData (L.sc n).leftHomologyData := default
  refine γ.quasiIso_iff.2 (isIso_of_forall_isIso_inverseImage hS _ fun i => ?_)
  have := (preservesFiniteLimits_colimits_inverseImage (k := k) (R := R) (S := S i)).1
  have := (preservesFiniteLimits_colimits_inverseImage (k := k) (R := R) (S := S i)).2
  exact (γ.map (inverseImage k R (S i))).quasiIso_iff.1
    ((quasiIsoAt_iff _ n).1 ((h i).quasiIsoAt n))

variable [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [∀ i, HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k (S i)))]
  {G : ∀ i, DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k (S i)))}
  (e : ∀ i, DerivedCategory.Q ⋙ G i ≅
    (inverseImage k R (S i)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)

include hS e in
/-- **Derived inverse images to a cover jointly reflect isomorphisms.** -/
theorem isIso_of_forall_isIso_derivedInverseImage
    {X Y : DerivedCategory (ModuleCat.{u} (differentialOperators k R))} (φ : X ⟶ Y)
    (h : ∀ i, IsIso ((G i).map φ)) : IsIso φ := by
  let eX := DerivedCategory.Q.objObjPreimageIso X
  let eY := DerivedCategory.Q.objObjPreimageIso Y
  obtain ⟨K, s, hs, g, hg⟩ := DerivedCategory.right_fac (eX.hom ≫ φ ≫ eY.inv)
  have hφ : φ = eX.inv ≫ (inv (DerivedCategory.Q.map s) ≫ DerivedCategory.Q.map g) ≫ eY.hom := by
    rw [← hg]
    simp
  suffices IsIso (DerivedCategory.Q.map g) by rw [hφ]; infer_instance
  refine (DerivedCategory.isIso_Q_map_iff_quasiIso _ g).2
    (quasiIso_of_forall_quasiIso_inverseImage hS g fun i => ?_)
  have hG : IsIso ((DerivedCategory.Q ⋙ G i).map g) := by
    have hgi : DerivedCategory.Q.map g = DerivedCategory.Q.map s ≫ (eX.hom ≫ φ ≫ eY.inv) := by
      rw [hg, IsIso.hom_inv_id_assoc]
    rw [Functor.comp_map, hgi]
    have := h i
    simp only [Functor.map_comp]
    infer_instance
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 ((NatIso.isIso_map_iff (e i) g).1 hG)

include hS in
omit e in
/-- **Derived inverse images, given on semifree resolutions, jointly reflect isomorphisms.** -/
theorem isIso_of_forall_isIso_resolvedInverseImage
    (e' : ∀ i, DerivedCategory.Q ⋙ G i ≅
      (CochainComplex.SemifreeResolution.functor (differentialOperators k R) ⋙
        (inverseImage k R (S i)).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)
    {X Y : DerivedCategory (ModuleCat.{u} (differentialOperators k R))} (φ : X ⟶ Y)
    (h : ∀ i, IsIso ((G i).map φ)) : IsIso φ := by
  refine isIso_of_forall_isIso_derivedInverseImage hS (fun i => ?_) φ h
  let Ψ := (inverseImage k R (S i)).mapHomologicalComplex (ComplexShape.up ℤ)
  let α := Functor.whiskerRight
    (CochainComplex.SemifreeResolution.augmentation (differentialOperators k R))
    (Ψ ⋙ DerivedCategory.Q)
  have : ∀ L, IsIso (α.app L) := fun L => by
    have := (preservesFiniteLimits_colimits_inverseImage (k := k) (R := R) (S := S i)).1
    have := (preservesFiniteLimits_colimits_inverseImage (k := k) (R := R) (S := S i)).2
    have := CochainComplex.SemifreeResolution.quasiIso_augmentation_app
      (differentialOperators k R) L
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
      (inferInstanceAs (QuasiIso (Ψ.map _)))
  have := NatIso.isIso_of_isIso_app α
  exact e' i ≪≫ asIso α

end DerivedGeometry.SmoothCrystals

end
