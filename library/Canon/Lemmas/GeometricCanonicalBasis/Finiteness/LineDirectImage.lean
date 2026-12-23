/-
Direct images of constructible complexes from a projective line are generically lisse.
-/
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.LineChart
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.LineSubschemes
import Canon.Lemmas.GeometricCanonicalBasis.GenericallyLisse
import Canon.Lemmas.GeometricCanonicalBasis.Generation.Devissage

/-!
# Direct images from a projective line

Let `f : P ⟶ Spec A` be a projective line over a domain and `K` a constructible complex on `P`. Over
every large normal ring the derived direct image of `K` is lisse. By devissage `K` is a sheaf, which
is lisse on an open subset `h ≠ 0` of the affine line. The complement of this subset is finite over
the generic point, and the extension by zero is known on both charts and their intersection.

## Main results

* `ProjectiveLine.pushforwardLisse`: the theorem for all large normal rings.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial DerivedCategory

attribute [local instance] HasDerivedCategory.standard

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime]

section

variable {A : Type u} (Ω : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field Ω]
  [IsAlgClosed Ω] [Algebra A Ω] [FaithfulSMul A Ω] [Algebra.IsAlgebraic A Ω]
  (k₀ : Type u) [Field k₀] [IsAlgClosed k₀] [NeZero (ℓ : k₀)] [Algebra k₀ A]

section

variable {R E : Type u} [CommRing R] [CommRing E] [Algebra R E] [FaithfulSMul R E]
  [Algebra.Etale R E] [Module.Finite R E] {F : AdicSheaf ℓ (Spec (.of R))} (hF : F.IsLisse)
  {E' : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)} [FiniteDimensional ℚ_[ℓ] E'] {I : Type}
  [Fintype I] [DecidableEq I] (frames : CongruentFrames E'
    ((AdicSheaf.pullback ℓ (Spec.map (CommRingCat.ofHom (algebraMap R E)))).obj F) I)
  {P : Scheme.{u}} {f : P ⟶ Spec (.of A)} (k : Spec (.of R) ⟶ P) [IsOpenImmersion k]
  [QuasiCompact k]

include k₀ hF frames

/-- The extension of a lisse sheaf by zero from an open subset `h ≠ 0` of the affine line, on an
open subset `g ≠ 0`. -/
theorem pushforwardLisse_pullback_chart {g h : A[X]} (hh : h ≠ 0) {T : Scheme.{u}} (t' : T ⟶ P)
    [IsOpenImmersion t'] [QuasiCompact t'] (t : T ⟶ Spec (.of A[X])) [IsOpenImmersion t]
    (ht : Set.range t = {x : PrimeSpectrum A[X] | g ∉ x.asIdeal})
    (htt' : t ≫ Spec.map (CommRingCat.ofHom (C : A →+* A[X])) = t' ≫ f)
    (hk : Set.range k ⊆ Set.range t')
    (hkt : t '' (t' ⁻¹' Set.range k) = {x : PrimeSpectrum A[X] | h ∉ x.asIdeal}) :
    AdicComplex.pushforwardLisse Ω (t' ≫ f) ((AdicComplex.pullback ℓ t').obj
      ((AdicComplex.extendByZero ℓ k).obj ((Plus.singleFunctor _ 0).obj F))) := by
  let j := IsOpenImmersion.lift t' k hk
  have sq := (IsOpenImmersion.isPullback_lift_id k t' hk).flip
  have : IsOpenImmersion j := MorphismProperty.of_isPullback sq ‹_›
  have : QuasiCompact j := MorphismProperty.of_isPullback sq ‹_›
  let M : AdicComplex ℓ (Spec (.of R)) := (Plus.singleFunctor _ 0).obj F
  have := AdicComplex.isIso_extendByZeroBaseChange sq M
  rw [← htt']
  refine ObjectProperty.prop_of_iso _ ((AdicComplex.extendByZero ℓ j).mapIso
    ((AdicComplex.pullbackId ℓ).symm.app M) ≪≫
      asIso ((AdicComplex.extendByZeroBaseChange sq.w).app M))
        (pushforwardLisse_chart Ω k₀ hF frames hh t ht j ?_)
  rw [← hkt, ← range_eq_preimage_of_isPullback sq]
  exact Set.range_comp t j

/-- The extension of a lisse sheaf by zero from an affine open subset of a projective line that has
the form `h ≠ 0` in both charts. -/
theorem pushforwardLisse_extendByZero (L : ProjectiveLine f)
    {e : Spec (.of A[X]) ⟶ 𝔸(PUnit.{u + 1}; Spec (.of A))} [IsIso e]
    (he : e ≫ 𝔸(PUnit.{u + 1}; Spec (.of A)) ↘ Spec (.of A) = Spec.map (CommRingCat.ofHom C))
    {h₁ h₂ : A[X]} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hk₁ : Set.range k ⊆ Set.range (e ≫ L.z))
    (hk₂ : Set.range k ⊆ Set.range (e ≫ L.w))
    (hkh₁ : (e ≫ L.z) ⁻¹' Set.range k = {x : PrimeSpectrum A[X] | h₁ ∉ x.asIdeal})
    (hkh₂ : (e ≫ L.w) ⁻¹' Set.range k = {x : PrimeSpectrum A[X] | h₂ ∉ x.asIdeal}) :
    AdicComplex.pushforwardLisse Ω f
      ((AdicComplex.extendByZero ℓ k).obj ((Plus.singleFunctor _ 0).obj F)) := by
  have hz : (e ≫ L.z) ≫ f = Spec.map (CommRingCat.ofHom C) := by rw [Category.assoc, L.z_comp, he]
  have hw : (e ≫ L.w) ≫ f = Spec.map (CommRingCat.ofHom C) := by rw [Category.assoc, L.w_comp, he]
  have := L.isProper
  have : QuasiCompact (e ≫ L.z) := by
    have : QuasiCompact ((e ≫ L.z) ≫ f) := hz ▸ inferInstance
    exact .of_comp _ f
  have : QuasiCompact (e ≫ L.w) := by
    have : QuasiCompact ((e ≫ L.w) ≫ f) := hw ▸ inferInstance
    exact .of_comp _ f
  have h1 : Set.range (𝟙 (Spec (.of A[X]))) = {x : PrimeSpectrum A[X] | 1 ∉ x.asIdeal} :=
    Set.ext fun x ↦ ⟨fun _ h ↦ x.2.ne_top ((Ideal.eq_top_iff_one _).2 h), fun _ ↦ ⟨x, rfl⟩⟩
  have sq := IsPullback.of_hasPullback (e ≫ L.z) (e ≫ L.w)
  have hfst := range_eq_preimage_of_isPullback sq.flip
  have hew : Set.range (e ≫ L.w) = Set.range L.w := e.surjective.range_comp L.w
  -- the intersection of the two charts
  obtain ⟨g, hg⟩ : ∃ g : A[X], (e ≫ L.z) ⁻¹' Set.range (e ≫ L.w) =
      {x : PrimeSpectrum A[X] | g ∉ x.asIdeal} := by
    refine ⟨_, Eq.trans ?_ (congrArg SetLike.coe (basicOpen_eq_of_affine'
      (e.appTop (AffineSpace.coord (Spec (.of A)) PUnit.unit))))⟩
    rw [← Scheme.preimage_basicOpen_top, ← L.preimage_opensRange, hew]
    rfl
  have hk' : (e ≫ L.z) ⁻¹' Set.range k ⊆ Set.range (pullback.fst (e ≫ L.z) (e ≫ L.w)) :=
    (Set.preimage_mono hk₂).trans hfst.ge
  refine AdicComplex.pushforwardLisse_of_cover sq (fun x ↦ ?_)
    (pushforwardLisse_pullback_chart Ω k₀ hF frames k hh₁ (e ≫ L.z) (𝟙 _) h1 ?_ hk₁ ?_)
    (pushforwardLisse_pullback_chart Ω k₀ hF frames k hh₂ (e ≫ L.w) (𝟙 _) h1 ?_ hk₂ ?_)
    (pushforwardLisse_pullback_chart Ω k₀ hF frames k (g := g) hh₁ (pullback.fst _ _ ≫ e ≫ L.z)
      (pullback.fst _ _) ?_ ?_ ?_ ?_)
  · rw [hew, show Set.range (e ≫ L.z) = Set.range L.z from e.surjective.range_comp L.z]
    exact L.range_union.ge (Set.mem_univ x)
  · rw [hz, Category.id_comp]
  · rw [← hkh₁]
    exact Set.image_id _
  · rw [hw, Category.id_comp]
  · rw [← hkh₂]
    exact Set.image_id _
  · rw [← hg, hfst]
  · rw [Category.assoc, hz]
  · intro y hy
    obtain ⟨u, rfl⟩ := hk₁ hy
    obtain ⟨v, rfl⟩ := hk' hy
    exact ⟨v, rfl⟩
  · rw [← hkh₁]
    exact Set.image_preimage_eq_of_subset hk'

end

variable {P : Scheme.{u}} {f : P ⟶ Spec (.of A)}

include k₀ in
/-- **Direct images from a projective line.** Let `f` be a projective line over a noetherian domain
`A` that contains an algebraically closed field, where `ℓ` is invertible. Over every large normal
subring of an algebraic closure of the fraction field of `A` the derived direct image of a
constructible complex is lisse. -/
theorem ProjectiveLine.pushforwardLisse (L : ProjectiveLine f) {K : AdicComplex ℓ P}
    (hK : K.IsConstructible) : AdicComplex.pushforwardLisse Ω f K := by
  have := L.isIntegral
  have := L.isProper
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian P := {}
  -- it suffices to treat a sheaf `F`
  obtain ⟨⟨b, hb⟩, hK⟩ := hK
  let Q : ObjectProperty (AdicComplex ℓ P) := AdicComplex.pushforwardLisse Ω f
  refine prop_of_homology Q hb fun n ↦ ?_
  let F := (Plus.homologyFunctor _ n).obj K
  let M : AdicComplex ℓ P := (Plus.singleFunctor _ 0).obj F
  refine Q.prop_of_iso (((Plus.singleFunctors _).shiftIso (-n) n 0 (by lia)).app F)
    (Q.le_shift (-n) M ?_)
  obtain ⟨U, hη, hF⟩ := exists_isLisse_pullback (hK n)
  -- an open subset that is principal in both charts
  obtain ⟨e, _, he⟩ := exists_isIso_affineLine A
  let z := e ≫ L.z
  let w := e ≫ L.w
  have hη' (t : Spec (.of A[X]) ⟶ P) [IsOpenImmersion t] : genericPoint P ∈ t.opensRange :=
    ((genericPoint_spec P).mem_open_set_iff t.opensRange.2).2
      ⟨t (⊥ : PrimeSpectrum A[X]), trivial, ⟨_, rfl⟩⟩
  have hz := isAffineOpen_opensRange z
  have hw := isAffineOpen_opensRange w
  obtain ⟨fz, fw, hzw, hηW, hWU⟩ := exists_basicOpen_eq_le hz hw (hη' z) (hη' w) hη
  have hW := hz.basicOpen fz
  let A₁ : Type u := Γ(P, P.basicOpen fz)
  have : Nonempty (P.basicOpen fz) := ⟨⟨_, hηW⟩⟩
  have : IsNoetherianRing A₁ := IsLocallyNoetherian.component_noetherian ⟨_, hW⟩
  let F₁ := (AdicSheaf.pullback ℓ hW.fromSpec).obj F
  have hF₁ : F₁.IsLisse := by
    have h : Set.range hW.fromSpec ⊆ Set.range U.ι := by
      rw [hW.range_fromSpec, Scheme.Opens.range_ι]
      exact hWU
    have := isLisse_pullback_comp (IsOpenImmersion.lift U.ι hW.fromSpec h) hF
    rwa [IsOpenImmersion.lift_fac] at this
  -- a smaller open subset with a finite étale covering on which `F` has lattices
  obtain ⟨a, ha, B, _, _, _, _, _, r, E, _, ⟨frames⟩⟩ := hF₁.exists_finite_etale_congruentFrames
  let R := Localization.Away a
  let c : Spec (.of R) ⟶ Spec (.of A₁) := Spec.map (CommRingCat.ofHom (algebraMap A₁ R))
  let k : Spec (.of R) ⟶ P := c ≫ hW.fromSpec
  have hk : Set.range k = P.basicOpen a := by
    refine (Set.range_comp hW.fromSpec c).trans ?_
    rw [← hW.fromSpec_image_basicOpen]
    exact congrArg (hW.fromSpec '' ·) (PrimeSpectrum.localization_away_comap_range R a)
  have hηa : genericPoint P ∈ P.basicOpen a := by
    refine ((genericPoint_spec P).mem_open_set_iff (P.basicOpen a).2).2 ?_
    rw [Set.univ_inter]
    refine Set.nonempty_iff_ne_empty.2 fun h ↦ ha ?_
    exact (basicOpen_eq_bot_iff a).1 (TopologicalSpace.Opens.ext h)
  have : IsOpenImmersion c := IsOpenImmersion.of_isLocalization a
  have : QuasiCompact k := inferInstance
  have hkz : Set.range k ⊆ Set.range z := hk ▸ (P.basicOpen_le a).trans (P.basicOpen_le fz)
  have hkw : Set.range k ⊆ Set.range w :=
    hk ▸ (P.basicOpen_le a).trans (hzw.le.trans (P.basicOpen_le fw))
  obtain ⟨gz, hgz⟩ := exists_basicOpen_eq_basicOpen hz rfl a
  obtain ⟨gw, hgw⟩ := exists_basicOpen_eq_basicOpen hw hzw a
  obtain ⟨h₁, hh₁⟩ := exists_preimage_basicOpen z gz
  obtain ⟨h₂, hh₂⟩ := exists_preimage_basicOpen w gw
  rw [hgz, ← hk] at hh₁
  rw [hgw, ← hk] at hh₂
  have hne {t : Spec (.of A[X]) ⟶ P} {h : A[X]} (hkt : Set.range k ⊆ Set.range t)
      (ht : t ⁻¹' Set.range k = {x : PrimeSpectrum A[X] | h ∉ x.asIdeal}) : h ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hkt (hk.ge hηa)
    exact (ht.le (show t x ∈ Set.range k from hx ▸ hk.ge hηa)) (Ideal.zero_mem _)
  have hmain := pushforwardLisse_extendByZero Ω k₀ (hF₁.pullback c) frames k L he (hne hkz hh₁)
    (hne hkw hh₂) hkz hkw hh₁ hh₂
  -- the complement
  obtain ⟨Z, i, _, hi⟩ := exists_isCompl_range k
  obtain ⟨δ, hδ⟩ := AdicComplex.exists_triangle_extendByZero hi M
  refine Q.ext_of_isTriangulatedClosed₂ _ hδ (Q.prop_of_iso ((AdicComplex.extendByZero ℓ k).mapIso
    ((AdicComplex.pullbackSingleIso ℓ k 0).app F ≪≫ (Plus.singleFunctor _ 0).mapIso
      ((AdicSheaf.pullbackComp ℓ c hW.fromSpec).app F).symm).symm) hmain)
        (L.pushforwardLisse_pushforward Ω i ?_ ((isConstructible_single (hK n) 0).pullback i))
  intro h
  exact hi.disjoint.le_bot ⟨h.ge (Set.mem_univ _), hk.ge hηa⟩

end

end ComparisonTheorems.GeometricCanonicalBasis
