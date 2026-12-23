import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.FiniteDirectImage
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.DisjointSections
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.LatticeExtension
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.VanishingCohomology
import Canon.Lemmas.GeometricCanonicalBasis.Lattice.FiniteEtaleFrames
import Canon.Lemmas.GeometricCanonicalBasis.Lattice.FramesReduction
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.ExtendByZero

/-!
# Direct images along smooth curves

Let `V` be an integrally closed domain with algebraically closed field of fractions and `Spec C` a
smooth curve over `V` with disjoint sections. Let `M` be a sheaf of `ℚ̄_ℓ`-modules on the complement
of the sections that is trivial modulo a uniformizer. We show that the direct image to `Spec V` of
the extension by zero of `M` is lisse.

## Main results

* `CongruentFrames.exists_isReduction_extendByZero`: the lattice in the extension by zero.
* `isLisse_pushforward_curve`: the direct image is lisse.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

/-- The spectrum of the quotient by the radical of a principal ideal. -/
theorem range_comap_of_ker_eq_radical {C D : Type*} [CommRing C] [CommRing D] {s : C →+* D}
    (hs : Function.Surjective s) {c : C} (hc : RingHom.ker s = (Ideal.span {c}).radical) :
    Set.range (PrimeSpectrum.comap s) = {x | c ∈ x.asIdeal} := by
  rw [range_comap_of_surjective _ s hs, hc, PrimeSpectrum.zeroLocus_radical,
    PrimeSpectrum.zeroLocus_span]
  exact Set.ext fun x ↦ Set.singleton_subset_iff

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)}

/-- The residue field of a finite extension of `ℚ_ℓ` has characteristic `ℓ`. -/
theorem nsmul_quotient_uniformizer {ϖ : integerRing ℓ E} (hϖ : ∀ x ∈ E, ‖x‖ < 1 ↔ ‖x‖ ≤ ‖ϖ.1‖)
    (hϖ₀ : ϖ ≠ 0) (x : integerRing ℓ E ⧸ Ideal.span {ϖ}) : ℓ • x = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine (map_nsmul (Ideal.Quotient.mk _) ℓ y).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2
    ((mem_span_uniformizer hϖ hϖ₀).2 ?_))
  rw [nsmul_eq_mul, Subring.coe_mul, Subring.coe_natCast, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (norm_prime ℓ).2 y.2.2

section ExtendByZero

variable {U X Z : Scheme.{u}} {j : U ⟶ X} [IsOpenImmersion j] [QuasiCompact j] {i : Z ⟶ X}
  [IsClosedImmersion i] (h : IsCompl (Set.range i) (Set.range j))

include h

/-- The extension by zero of a sheaf is a sheaf. -/
theorem exists_iso_extendByZero_single (M : AdicSheaf ℓ U) : ∃ L : AdicSheaf ℓ X,
    Nonempty ((AdicComplex.extendByZero ℓ j).obj ((Plus.singleFunctor _ 0).obj M) ≅
      (Plus.singleFunctor _ 0).obj L) ∧ Nonempty (M ≅ (AdicSheaf.pullback ℓ j).obj L) ∧
        IsZero ((AdicSheaf.pullback ℓ i).obj L) := by
  let K : AdicComplex ℓ U := (Plus.singleFunctor _ 0).obj M
  obtain ⟨L, ⟨e⟩⟩ := exists_iso_plusSingleFunctor_obj ((AdicComplex.extendByZero ℓ j).obj K) 0
  let s {Y : Scheme.{u}} (f : Y ⟶ X) : (AdicSheaf.pullback ℓ f).obj L ≅
      (Plus.homologyFunctor _ 0).obj
        ((AdicComplex.pullback ℓ f).obj ((AdicComplex.extendByZero ℓ j).obj K)) :=
    (homologySingleIso _ 0).symm ≪≫ (Plus.homologyFunctor _ 0).mapIso
      (((AdicComplex.pullbackSingleIso ℓ f 0).app L).symm ≪≫
        (AdicComplex.pullback ℓ f).mapIso e.symm)
  refine ⟨L, ⟨e⟩, ⟨(homologySingleIso M 0).symm ≪≫ (Plus.homologyFunctor _ 0).mapIso
    (asIso ((AdicComplex.extendByZeroAdjunction ℓ j).unit.app K)) ≪≫ (s j).symm⟩, ?_⟩
  exact ((Plus.homologyFunctor _ 0).map_isZero ((isRecollement h).isZero_obj_leftAdjoint
    (AdicComplex.extendByZeroAdjunction ℓ j) K)).of_iso (s i)

/-- Let `M` be a sheaf with congruent frames on the open complement of a closed subscheme. Its
extension by zero has a lattice whose reduction is the sheaf of locally constant functions that
vanish on the closed subscheme. -/
theorem CongruentFrames.exists_isReduction_extendByZero {M : AdicSheaf ℓ U}
    [FiniteDimensional ℚ_[ℓ] E] {I : Type} [Fintype I] [DecidableEq I] (Φ : CongruentFrames E M I)
    {ϖ : integerRing ℓ E} (hϖ : ∀ x ∈ E, ‖x‖ < 1 ↔ ‖x‖ ≤ ‖ϖ.1‖) (hϖ₀ : ϖ ≠ 0) :
    ∃ L : AdicSheaf ℓ X,
      Nonempty ((AdicComplex.extendByZero ℓ j).obj ((Plus.singleFunctor _ 0).obj M) ≅
        (Plus.singleFunctor _ 0).obj L) ∧
      ∃ (L₀ : AdicLattice (integerRing ℓ E) ϖ.1 L) (π : ∀ V : X.ProEt, L₀.obj V →+
        (vanishingSheaf (Set.range i) (I → integerRing ℓ E ⧸ Ideal.span {ϖ})).obj.obj (op V)),
          L₀.IsReduction π := by
  obtain ⟨L, e, ⟨e'⟩, hL⟩ := exists_iso_extendByZero_single h M
  have := discreteTopology_quotient_uniformizer hϖ hϖ₀
  exact ⟨L, e, exists_isReduction_of_isZero_pullback j i h (fun h ↦ hϖ₀ (Subtype.ext h)) hL _
    ((Φ.ofIso e').isReduction_reduction hϖ hϖ₀)⟩

end ExtendByZero

/-- **Direct images along smooth curves are lisse**: let `Spec C` be a smooth curve over `V` with
disjoint sections and `M` a sheaf on the complement of the sections that is trivial modulo a
uniformizer. Then the direct image of the extension by zero of `M` is lisse. -/
theorem isLisse_pushforward_curve (k : Type u) [Field k] [IsAlgClosed k] {V : Type u} [CommRing V]
    [Algebra k V] [IsDomain V] [IsIntegrallyClosed V] [IsAlgClosed (FractionRing V)]
    (hℓ : IsUnit (ℓ : V)) {C : Type u} [CommRing C] [Algebra V C] (hC : IsLocallyEtaleOverLine V C)
    {m : ℕ} {s : C →ₐ[V] (Fin m → V)} (hs : Function.Surjective s) {c : C}
    (hc : RingHom.ker s = (Ideal.span {c}).radical) {U : Scheme.{u}} (i : U ⟶ Spec (.of C))
    [IsOpenImmersion i] [QuasiCompact i] (hi : Set.range i = {x : PrimeSpectrum C | c ∉ x.asIdeal})
    {M : AdicSheaf ℓ U} [FiniteDimensional ℚ_[ℓ] E] {I : Type} [Fintype I] [DecidableEq I]
    (frames : CongruentFrames E M I) :
    ((AdicComplex.pushforward ℓ (Spec.map (CommRingCat.ofHom (algebraMap V C)))).obj
      ((AdicComplex.extendByZero ℓ i).obj ((Plus.singleFunctor _ 0).obj M))).IsLisse := by
  have hℓ' : (ℓ : k) ≠ 0 := fun h ↦ hℓ.ne_zero (by rw [← map_natCast (algebraMap k V), h, map_zero])
  let z : Spec (.of (Fin m → V)) ⟶ Spec (.of C) := Spec.map (CommRingCat.ofHom s.toRingHom)
  have : IsClosedImmersion z := .spec_of_surjective _ hs
  have hz : IsCompl (Set.range z) (Set.range i) := by
    have h : Set.range z = {x : PrimeSpectrum C | c ∈ x.asIdeal} :=
      range_comap_of_ker_eq_radical (s := s.toRingHom) hs hc
    rw [h, hi]
    exact isCompl_compl
  obtain ⟨ϖ, hϖ₀, hϖ⟩ : ∃ ϖ : integerRing ℓ E, ϖ ≠ 0 ∧ ∀ x ∈ E, ‖x‖ < 1 ↔ ‖x‖ ≤ ‖ϖ.1‖ := by
    obtain ⟨ϖ, hE, hϖ₀, hϖ⟩ := exists_uniformizer E
    exact ⟨⟨ϖ, hE, ((hϖ ϖ hE).2 le_rfl).le⟩, fun h ↦ hϖ₀ (congrArg Subtype.val h), hϖ⟩
  obtain ⟨L, ⟨e⟩, L₀, π, hπ⟩ := frames.exists_isReduction_extendByZero hz hϖ hϖ₀
  let N := I → integerRing ℓ E ⧸ Ideal.span {ϖ}
  have := discreteTopology_quotient_uniformizer hϖ hϖ₀
  have := finite_quotient_uniformizer hϖ₀ hϖ
  have hN (x : N) : ℓ • x = 0 := funext fun i ↦ nsmul_quotient_uniformizer hϖ hϖ₀ (x i)
  have h (n : ℤ) := isLocallyConstantPresheaf_curve hC hs hℓ' N hN n
  obtain ⟨m, hm⟩ := exists_subsingleton_curve hC hs hℓ' N hN
  refine ObjectProperty.prop_of_iso AdicComplex.IsLisse
    ((AdicComplex.pushforward ℓ _).mapIso e.symm)
      ⟨⟨m, (plus_isLE_iff _ _).2 fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
  · exact AdicLattice.isZero_of_subsingleton hϖ₀ hϖ _ hπ h n (hm n hn.le)
  · obtain ⟨J, _, ⟨e⟩⟩ := AdicLattice.exists_iso_free hϖ₀ hϖ _ hπ h n
    exact isLisse_of_iso e.symm (isLisse_free J)

end ComparisonTheorems.GeometricCanonicalBasis
