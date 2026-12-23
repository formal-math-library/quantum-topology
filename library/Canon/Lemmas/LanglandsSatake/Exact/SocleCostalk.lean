/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Exact.CostalkGeneric
import Canon.Lemmas.LanglandsSatake.Exact.InvariantCostalk
import Canon.Lemmas.LanglandsSatake.Exact.SocleTor
import Canon.Lemmas.SatakeCategory.SmoothPullbackSubobject

/-!
# Costalks of invariant D-modules without sections supported on an orbit

The costalk of an invariant D-module at a rational point is in degrees at least the dimension `d`
of its orbit. It is in degrees at least `d + 1` when no non-zero element of the stalk at the
generic point of the orbit is killed by the maximal ideal, as for a quasi-coherent module that
receives no non-zero map from one supported on a closed subset with the orbit.

## Main results

* `LanglandsSatake.eq_zero_of_maximalIdeal_smul`
* `LanglandsSatake.isGE_shriekPullback_of_isInvariantAlong_of_socle`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands TopologicalSpace
open scoped ZeroObject

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra additive_extendScalars

/-- A module with zero extension along a faithfully flat map is zero. -/
theorem isZero_of_isZero_extendScalars {A C : Type u} [CommRing A] [CommRing C] {f : A →+* C}
    (hf : f.FaithfullyFlat) {M : ModuleCat.{u} A}
    (h : IsZero ((ModuleCat.extendScalars.{u, u, u} f).obj M)) : IsZero M := by
  have := ModuleCat.reflectsIsomorphisms_extendScalars_of_faithfullyFlat hf
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf.flat
  let E := ModuleCat.extendScalars.{u, u, u} f
  have h0 : IsIso (E.map (0 : M ⟶ (0 : ModuleCat.{u} A))) :=
    ⟨⟨0, h.eq_of_src _ _, (E.map_isZero (isZero_zero _)).eq_of_src _ _⟩⟩
  have h1 : IsIso (0 : M ⟶ (0 : ModuleCat.{u} A)) := isIso_of_reflects_iso _ E
  exact IsZero.of_iso (isZero_zero _) (@asIso _ _ _ _ _ h1)

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Z.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- **Elements killed by the maximal ideal.** If a quasi-coherent D-module receives no non-zero
map from one that vanishes on an open, its stalks off the open have no non-zero element killed by
the maximal ideal. -/
theorem eq_zero_of_maximalIdeal_smul [NoetherianSpace X.left] (hM : isQuasicoherentDModule X M)
    {O : X.left.Opens}
    (hsub : ∀ P, isQuasicoherentDModule X P → IsZeroOn P O → ∀ i : P ⟶ M, i = 0)
    {η : X.left} (hη : η ∉ O) (m : StalkModule X M η)
    (hm : ∀ f ∈ IsLocalRing.maximalIdeal (X.left.presheaf.stalk η), stalkCoeff X η f • m = 0) :
    m = 0 := by
  classical
  obtain ⟨U, hηU, hU, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := X) η
  let := stalkAlgebra X hηU
  have := hU.isLocalization_stalk ⟨η, hηU⟩
  let p := (hU.primeIdealOf ⟨η, hηU⟩).asIdeal
  have hloc := isModuleLocalization_moduleGerm X M hU c hηU hM
  let Φ := differentialFrameOn X hU c
  obtain ⟨s, hs, t, ht⟩ := hloc.surj m
  have : IsNoetherianRing Γ(X.left, U) :=
    have : Algebra.Smooth k Γ(X.left, U) := smooth_sections (k := k) hU
    Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨G, hG⟩ : p.FG := IsNoetherian.noetherian p
  have hann : ∀ g : G, ∃ u ∈ p.primeCompl, Φ.coeff u • Φ.coeff g.1 • t = 0 := fun g => by
    have hg : algebraMap Γ(X.left, U) (X.left.presheaf.stalk η) g.1 ∈
        IsLocalRing.maximalIdeal (X.left.presheaf.stalk η) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (X.left.presheaf.stalk η) p g.1).2
        (hG ▸ Ideal.subset_span g.2)
    have h0 : (stalkFrame X hU c hηU).coeff (algebraMap _ _ g.1) • m = 0 := hm _ hg
    refine hloc.exists_of_eq_zero _ ?_
    rw [← hloc.coeff_smul, ← ht, ← DifferentialFrame.IsModuleLocalization.coeff_smul_mul, mul_comm,
      DifferentialFrame.IsModuleLocalization.coeff_smul_mul, h0, smul_zero]
  choose u hu hut using hann
  let u₀ := ∏ g, u g
  have hu₀ : u₀ ∈ p.primeCompl := Submonoid.prod_mem _ fun g _ => hu g
  have hu₀t : ∀ g : G, Φ.coeff g.1 • Φ.coeff u₀ • t = 0 := fun g => by
    obtain ⟨v, hv⟩ : u g ∣ u₀ := Finset.dvd_prod_of_mem u (Finset.mem_univ g)
    rw [← mul_smul, ← map_mul, hv, show g.1 * (u g * v) = v * (u g * g.1) by ring, map_mul,
      mul_smul, map_mul, mul_smul, hut, smul_zero]
  have hres : ∀ g : G, restrictDSection M (X.left.basicOpen_le g.1)
      (Φ.coeff u₀ • t : DSections M U) = 0 := fun g => by
    let M' := (forgetAction X).obj M
    let t' : Γ(M', U) := Φ.coeff u₀ • t
    have ht' : g.1 • t' = 0 := by
      refine Eq.trans ?_ (hu₀t g)
      rw [coe_differentialFrameOn_coeff]
      rfl
    have h0 : M'.res (X.left.basicOpen_le g.1) (g.1 • t') =
        M'.res (X.left.basicOpen_le g.1) 0 := congrArg _ ht'
    rw [Scheme.Modules.res_smul] at h0
    have hu : IsUnit (X.left.presheaf.map (homOfLE (X.left.basicOpen_le g.1)).op g.1) :=
      RingedSpace.isUnit_res_basicOpen X.left.toRingedSpace g.1
    show (M'.res (X.left.basicOpen_le g.1) t' : Γ(M', X.left.basicOpen g.1)) = 0
    exact (hu.smul_eq_zero).1
      (h0.trans (map_zero (M'.presheaf.map (homOfLE (X.left.basicOpen_le g.1)).op).hom))
  obtain ⟨P, i, hP, hP0, hi⟩ := exists_subobject_of_restrict_eq_zero (O := O) hM
    fun A _ => NoetherianSpace.isCompact _
  obtain ⟨y, hy⟩ := hi U (Φ.coeff u₀ • t : DSections M U) (by
    refine dSections_ext_nhds fun x hx => ?_
    obtain ⟨g, hg⟩ : ∃ g : G, x ∈ X.left.basicOpen g.1 := by
      by_contra! h
      have hle : p ≤ (hU.primeIdealOf ⟨x, hx.1⟩).asIdeal := hG ▸ Ideal.span_le.2 fun g hg =>
        by_contra fun hxg =>
          h ⟨g, hg⟩ ((Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨x, hx.1⟩ g).2 hxg)
      have hsp := ((PrimeSpectrum.le_iff_specializes (hU.primeIdealOf ⟨η, hηU⟩)
        (hU.primeIdealOf ⟨x, hx.1⟩)).1 hle).map hU.fromSpec.continuous
      rw [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at hsp
      exact hη (hsp.mem_open O.isOpen hx.2)
    refine ⟨X.left.basicOpen g.1 ⊓ O, inf_le_inf_right O (X.left.basicOpen_le g.1), ⟨hg, hx.2⟩, ?_⟩
    rw [map_zero]
    refine (restrictDSection_restrictDSection _ _ _).trans ?_
    refine (restrictDSection_restrictDSection (X.left.basicOpen_le g.1) inf_le_left _).symm.trans ?_
    rw [hres, map_zero])
  have hzero : Φ.coeff u₀ • t = 0 := by
    rw [hsub P hP hP0 i] at hy
    exact hy.symm
  have hu : ∀ v ∈ p.primeCompl, IsUnit ((stalkFrame X hU c hηU).coeff (algebraMap _ _ v)) :=
    fun v hv => (IsLocalization.map_units (X.left.presheaf.stalk η) (⟨v, hv⟩ : p.primeCompl)).map _
  rw [← (hu s hs).smul_eq_zero, ht, ← (hu u₀ hu₀).smul_eq_zero, hloc.coeff_smul, hzero, map_zero]

/-- **The Tor of an invariant module** with the residue field vanishes at a point where it does at
a translate. -/
theorem isZero_leftDerived_stalk_iff_of_isInvariantAlong {a p : Z ⟶ X} [Flat a.left] [Flat p.left]
    (hinv : IsInvariantAlong a p M) (ξ : Z.left) {x : X.left} (hx : p.left ξ = x) {L : Type u}
    [CommRing L] (hL : IsField L) (π : X.left.presheaf.stalk x →+* L) (hπ : Function.Surjective π)
    (j : ℕ) :
    IsZero (((ModuleCat.extendScalars.{u, u, u} π).leftDerived j).obj (functionStalk M x)) ↔
      IsZero (((ModuleCat.extendScalars.{u, u, u} (IsLocalRing.residue
        (X.left.presheaf.stalk (a.left ξ)))).leftDerived j).obj (functionStalk M (a.left ξ))) := by
  subst hx
  obtain ⟨N, φ, ψ, hφ, hψ⟩ := hinv
  rw [← isZero_leftDerived_residue_iff (p.left.stalkMap ξ).hom (Flat.stalkMap p.left ξ) hL π hπ,
    ← isZero_leftDerived_residue_iff (a.left.stalkMap ξ).hom (Flat.stalkMap a.left ξ)
      (Field.toIsField _) (IsLocalRing.residue _) IsLocalRing.residue_surjective]
  exact (Functor.mapIso _ ((nonempty_stalkPullbackIso hψ ξ).some ≪≫
    (nonempty_stalkPullbackIso hφ ξ).some.symm)).isZero_iff

/-- A module invariant along flat maps is zero at a point where it is zero at a translate. -/
theorem isZero_stalk_of_isInvariantAlong {a p : Z ⟶ X} [Flat a.left] [Flat p.left]
    (hinv : IsInvariantAlong a p M) (ξ : Z.left) (h : IsZero (functionStalk M (a.left ξ))) :
    IsZero (functionStalk M (p.left ξ)) := by
  obtain ⟨N, φ, ψ, hφ, hψ⟩ := hinv
  have hp : (p.left.stalkMap ξ).hom.FaithfullyFlat := by
    let := (p.left.stalkMap ξ).hom.toAlgebra
    have : Module.Flat (X.left.presheaf.stalk (p.left ξ)) (Z.left.presheaf.stalk ξ) :=
      Flat.stalkMap p.left ξ
    have : IsLocalHom (algebraMap (X.left.presheaf.stalk (p.left ξ)) (Z.left.presheaf.stalk ξ)) :=
      inferInstanceAs (IsLocalHom (p.left.stalkMap ξ).hom)
    exact Module.FaithfullyFlat.of_flat_of_isLocalHom
  refine isZero_of_isZero_extendScalars hp (IsZero.of_iso ?_
    ((nonempty_stalkPullbackIso hψ ξ).some ≪≫ (nonempty_stalkPullbackIso hφ ξ).some.symm))
  exact (ModuleCat.extendScalars.{u, u, u} (a.left.stalkMap ξ).hom).map_isZero h

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'}
    (SheafOfModules.{u} (differentialOperatorSheaf (Over.mk (𝟙 (Spec (CommRingCat.of k))))))]
  [Smooth (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom]
  [QuasiCompact (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom]

/-- **Costalks of invariant modules without sections supported on an orbit.** For `M` invariant
along flat `a, p : Z → X` and a rational point `x` of the form `p ξ` in the closure of `a ξ`, the
costalk of `M` at `x` is in degrees above the dimension of that closure if no non-zero element of
the stalk at `a ξ` is killed by the maximal ideal. -/
theorem isGE_shriekPullback_of_isInvariantAlong_of_socle {a p : Z ⟶ X} [Flat a.left]
    [Flat p.left] (hinv : IsInvariantAlong a p M)
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {ξ : Z.left}
    (hξ : p.left ξ = x.left (IsLocalRing.closedPoint k))
    (hcl : x.left (IsLocalRing.closedPoint k) ∈ closure ({a.left ξ} : Set X.left)) {d : ℕ}
    (hd : (d : WithBot ℕ∞) ≤ topologicalKrullDim ↥(closure ({a.left ξ} : Set X.left)))
    (hM : ∀ m : functionStalk M (a.left ξ),
      (∀ f ∈ IsLocalRing.maximalIdeal (X.left.presheaf.stalk (a.left ξ)), f • m = 0) → m = 0) :
    ((shriekPullback x).obj ((DerivedCategory.singleFunctor _ 0).obj M)).IsGE (d + 1 : ℤ) := by
  obtain ⟨n, hn⟩ := Opens.mem_iSup.1 ((iSup_dimensionLocus X).ge
    (trivial : x.left (IsLocalRing.closedPoint k) ∈ (⊤ : X.left.Opens)))
  have hη : a.left ξ ∈ dimensionLocus X n :=
    (specializes_iff_mem_closure.2 hcl).mem_open (dimensionLocus X n).isOpen hn
  obtain ⟨r, y, hr, hspan, hy⟩ := exists_regular_generators hη hd
  rcases r with _ | r
  · have h0 : IsZero (functionStalk M (a.left ξ)) :=
      ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun m => hM m fun f hf => by
        rw [hspan, Set.range_eq_empty, Ideal.span_empty, Ideal.mem_bot] at hf
        rw [hf, zero_smul])
    have h1 := isZero_stalk_of_isInvariantAlong hinv ξ h0
    rw [hξ] at h1
    obtain ⟨e⟩ := nonempty_shriekPullback_point_iso x hn ((DerivedCategory.singleFunctor _ 0).obj M)
    have h2 := isZero_derivedInverseImage_point_of_subsingleton x M fun z => by
      obtain rfl : z = IsLocalRing.closedPoint k :=
        (inferInstance : Subsingleton (PrimeSpectrum k)).elim _ _
      exact ModuleCat.isZero_iff_subsingleton.1 h1
    refine (DerivedCategory.isGE_iff _ _).2 fun i _ => Functor.map_isZero _ (IsZero.of_iso ?_ e)
    exact Functor.map_isZero _ h2
  · refine isGE_shriekPullback_point x M hn (r := r) (by omega) fun L _ hL π hπ j hj => ?_
    refine (isZero_leftDerived_stalk_iff_of_isInvariantAlong hinv ξ hξ hL π hπ j).2 ?_
    exact isZero_leftDerived_extendScalars_of_socle _ IsLocalRing.residue_surjective y
      (IsLocalRing.ker_residue.trans hspan) hy _
      (fun m hm => hM m fun f hf => hm f (IsLocalRing.ker_residue.ge hf)) hj

end LanglandsSatake

end
