/-
Direct images of extensions by zero from an open subset of a line over a large normal ring.
-/
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.ChartReduction
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.CurveCharts
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.CurveDirectImage
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.PushforwardLisse
import Canon.Lemmas.GeometricCanonicalBasis.Generation.IntegralBaseChange
import Canon.Lemmas.GeometricCanonicalBasis.Lattice.FiniteEtaleFrames
import Canon.Lemmas.GeometricCanonicalBasis.LisseConnected
import Canon.Lemmas.GeometricCanonicalBasis.PrincipalOpen

/-!
# Direct images from the charts of a line

Let `F` be a lisse sheaf on an open subset `h ≠ 0` of the affine line over a domain `A`, and let `T`
be a larger open subset `g ≠ 0`. Over a large normal ring `V` the derived direct image of the
extension of `F` by zero to `T` is lisse: on a finite étale covering, `F` has a lattice with
constant reduction, and the covering is an open part of a smooth curve over `V`, which is integral
over `T` and contains the covering as the complement of disjoint sections.

## Main results

* `isLisse_pushforward_chart`: the theorem for a given model of the curve.
* `pushforwardLisse_chart`: the theorem for all large normal rings.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial TensorProduct Filter DerivedCategory

attribute [local instance] Polynomial.algebra HasDerivedCategory.standard

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime]

section

variable {A V : Type u} [CommRing A] [CommRing V] [Algebra A V]

variable (A V) in
/-- The affine line is compatible with base change. -/
theorem isPullback_polynomial : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap A[X] V[X])))
    (Spec.map (CommRingCat.ofHom (C : V →+* V[X]))) (Spec.map (CommRingCat.ofHom (C : A →+* A[X])))
      (Spec.map (CommRingCat.ofHom (algebraMap A V))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout A A[X] V V[X])

variable (k₀ : Type u) [Field k₀] [IsAlgClosed k₀] [Algebra k₀ V] [IsDomain V]
  [IsIntegrallyClosed V] [IsAlgClosed (FractionRing V)] (hℓ : IsUnit (ℓ : V)) {g h : A[X]}
  (hh : h.map (algebraMap A V) ≠ 0)
  (hg : ∀ r : V, (h.map (algebraMap A V)).eval r = 0 →
    (g.map (algebraMap A V)).eval r = 0 ∨ IsUnit ((g.map (algebraMap A V)).eval r))
  {R E B : Type u} [CommRing R] [Algebra A[X] R] [CommRing E] [Algebra R E] [FaithfulSMul R E]
  [Algebra A[X] E] [IsScalarTower A[X] R E] [Algebra.Etale R E] [Module.Finite R E]
  [CommRing B] [Algebra V B] [Algebra V[X] B] [IsScalarTower V V[X] B] [Algebra A[X] B]
  [Algebra E B] [IsScalarTower A[X] V[X] B] [IsScalarTower A[X] E B]
  [Algebra.IsPushout A[X] V[X] E B] {n : ℕ} (H : IsCurveModel B (h.map (algebraMap A V)) n)
  {T : Scheme.{u}} (t : T ⟶ Spec (.of A[X])) [IsOpenImmersion t]
  (ht : Set.range t = {x : PrimeSpectrum A[X] | g ∉ x.asIdeal})
  (j : Spec (.of R) ⟶ T) [IsOpenImmersion j] [QuasiCompact j]
  (hj : j ≫ t = Spec.map (CommRingCat.ofHom (algebraMap A[X] R)))
  (hjh : Set.range (j ≫ t) = {x : PrimeSpectrum A[X] | h ∉ x.asIdeal})
  {F : AdicSheaf ℓ (Spec (.of R))} (hF : AdicComplex.CommutesWithIntegral (Spec (.of k₀))
    ((AdicComplex.extendByZero ℓ j).obj ((Plus.singleFunctor _ 0).obj F)))
  {E' : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)} [FiniteDimensional ℚ_[ℓ] E'] {I : Type}
  [Fintype I] [DecidableEq I] (frames : CongruentFrames E'
    ((AdicSheaf.pullback ℓ (Spec.map (CommRingCat.ofHom (algebraMap R E)))).obj F) I)

include hℓ hh hg H ht hj hjh hF frames in
/-- Let `T` be the open subset `g ≠ 0` of the line over `A` and `F` a sheaf on the smaller open
subset `h ≠ 0`, with lattices of constant reduction on a finite étale covering. If the covering has
a model over `V` and `g` is zero or a unit at each root of `h` in `V`, then the direct image over
`V` of the extension of `F` by zero to `T` is lisse. -/
theorem isLisse_pushforward_chart {T' : Scheme.{u}} {p : T' ⟶ T} {q : T' ⟶ Spec (.of V)}
    (sq : IsPullback p q (t ≫ Spec.map (CommRingCat.ofHom (C : A →+* A[X])))
      (Spec.map (CommRingCat.ofHom (algebraMap A V)))) :
    ((AdicComplex.pushforward ℓ q).obj ((AdicComplex.pullback ℓ p).obj
      ((AdicComplex.extendByZero ℓ j).obj ((Plus.singleFunctor _ 0).obj F)))).IsLisse := by
  let P : Spec (.of V[X]) ⟶ Spec (.of A[X]) := Spec.map (CommRingCat.ofHom (algebraMap A[X] V[X]))
  have sq₀ := isPullback_polynomial A V
  -- `T'` is an open part of the line over `V`
  let t' : T' ⟶ Spec (.of V[X]) := sq₀.lift (p ≫ t) q ((Category.assoc _ _ _).trans sq.w)
  have ht'q : t' ≫ Spec.map (CommRingCat.ofHom (C : V →+* V[X])) = q := sq₀.lift_snd _ _ _
  have sqT : IsPullback p t' t P := by
    refine IsPullback.of_bot ?_ (sq₀.lift_fst _ _ _).symm sq₀
    rwa [ht'q]
  have : IsOpenImmersion t' := MorphismProperty.of_isPullback sqT ‹_›
  -- the open part `W'` of `T'` and its finite étale covering `Spec B`
  let W' := pullback j p
  let j' : W' ⟶ T' := pullback.snd j p
  let w : W' ⟶ Spec (.of R) := pullback.fst j p
  have sqW : IsPullback w j' j p := .of_hasPullback j p
  have sqW' : IsPullback w (j' ≫ t') (j ≫ t) P := sqW.paste_vert sqT
  let v : Spec (.of E) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R E))
  let b : Spec (.of B) ⟶ Spec (.of E) := Spec.map (CommRingCat.ofHom (algebraMap E B))
  let b' : Spec (.of B) ⟶ Spec (.of V[X]) := Spec.map (CommRingCat.ofHom (algebraMap V[X] B))
  have hv : v ≫ j ≫ t = Spec.map (CommRingCat.ofHom (algebraMap A[X] E)) := by
    rw [hj, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have sqB : IsPullback b b' (v ≫ j ≫ t) P := by
    rw [hv]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_of_isPushout A[X] V[X] E B)).flip
  let v' : Spec (.of B) ⟶ W' := sqW'.lift (b ≫ v) b' ((Category.assoc _ _ _).trans sqB.w)
  have hv'b : v' ≫ j' ≫ t' = b' := sqW'.lift_snd _ _ _
  have sqv : IsPullback b v' v w := by
    refine IsPullback.of_bot ?_ (sqW'.lift_fst _ _ _).symm sqW'
    rwa [hv'b]
  have : IsFinite v := (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  have : Etale v := HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 inferInstance)
  have : Surjective v := surjective_SpecMap_of_isIntegral R E
  have : IsFinite v' := MorphismProperty.of_isPullback sqv ‹_›
  have : Etale v' := MorphismProperty.of_isPullback sqv ‹_›
  have : Surjective v' := MorphismProperty.of_isPullback sqv ‹_›
  -- the model of the curve and its part over `T'`
  let C₀ := integralClosure V[X] B
  let γ : C₀ := algebraMap V[X] C₀ (g.map (algebraMap A V))
  let η : C₀ := algebraMap V[X] C₀ (h.map (algebraMap A V))
  let C' := Localization.Away γ
  let c₀ : Spec (.of C₀) ⟶ Spec (.of V[X]) := Spec.map (CommRingCat.ofHom (algebraMap V[X] C₀))
  let k : Spec (.of C') ⟶ Spec (.of C₀) := Spec.map (CommRingCat.ofHom (algebraMap C₀ C'))
  let i₀ : Spec (.of B) ⟶ Spec (.of C₀) := Spec.map (CommRingCat.ofHom (algebraMap C₀ B))
  have hi₀ : i₀ ≫ c₀ = b' := (Spec.map_comp _ _).symm
  have := H.isLocalization
  have : IsOpenImmersion k := IsOpenImmersion.of_isLocalization γ
  have : IsOpenImmersion i₀ := IsOpenImmersion.of_isLocalization η
  have hk : Set.range k = {x : PrimeSpectrum C₀ | γ ∉ x.asIdeal} :=
    PrimeSpectrum.localization_away_comap_range C' γ
  have hi₀' : Set.range i₀ = {x : PrimeSpectrum C₀ | η ∉ x.asIdeal} :=
    PrimeSpectrum.localization_away_comap_range B η
  have ht' : Set.range t' = P ⁻¹' {x : PrimeSpectrum A[X] | g ∉ x.asIdeal} :=
    ht ▸ range_eq_preimage_of_isPullback sqT
  have hj't' : Set.range (j' ≫ t') = P ⁻¹' {x : PrimeSpectrum A[X] | h ∉ x.asIdeal} :=
    hjh ▸ range_eq_preimage_of_isPullback sqW'
  have hkt' : Set.range k = c₀ ⁻¹' Set.range t' := by
    rw [hk, ht']
    rfl
  have hi₀t' : Set.range i₀ = c₀ ⁻¹' Set.range (j' ≫ t') := by
    rw [hi₀', hj't']
    rfl
  let π : Spec (.of C') ⟶ T' := IsOpenImmersion.lift t' (k ≫ c₀) (by
    rintro _ ⟨x, rfl⟩
    exact hkt'.le ⟨x, rfl⟩)
  have hπ : π ≫ t' = k ≫ c₀ := IsOpenImmersion.lift_fac _ _ _
  let i : Spec (.of B) ⟶ Spec (.of C') := IsOpenImmersion.lift k i₀ (by
    rw [hkt', hi₀t']
    refine Set.preimage_mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨j' x, rfl⟩)
  have hi : i ≫ k = i₀ := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion i := by
    have : IsOpenImmersion (i ≫ k) := by rwa [hi]
    exact .of_comp i k
  have sqk : IsPullback π k t' c₀ := IsOpenImmersion.isPullback _ _ _ _ hπ.symm
    (TopologicalSpace.Opens.ext hkt'.symm)
  have : IsIntegralHom c₀ :=
    IsIntegralHom.SpecMap_iff.2 (algebraMap_isIntegral_iff.2 inferInstance)
  have : IsIntegralHom π := MorphismProperty.of_isPullback sqk.flip ‹_›
  have hiv : i ≫ π = v' ≫ j' := by
    rw [← cancel_mono t', Category.assoc, hπ, ← Category.assoc, hi, hi₀, Category.assoc, hv'b]
  have hik (x : Spec (.of C')) : x ∈ Set.range i ↔ k x ∈ Set.range i₀ := by
    rw [← hi]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, congrArg k hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, k.isOpenEmbedding.injective hy⟩⟩
  have sqi : IsPullback i v' π j' := by
    refine (IsOpenImmersion.isPullback _ _ _ _ hiv (TopologicalSpace.Opens.ext ?_)).flip
    ext x
    have h₂ : π x ∈ Set.range j' ↔ t' (π x) ∈ Set.range (j' ≫ t') :=
      ⟨fun ⟨y, hy⟩ ↦ ⟨y, congrArg t' hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, t'.isOpenEmbedding.injective hy⟩⟩
    have h₃ : t' (π x) = c₀ (k x) := congr($hπ x)
    refine h₂.trans (Iff.trans ?_ (hik x).symm)
    rw [h₃, hi₀t']
    rfl
  let F' := (AdicSheaf.pullback ℓ w).obj F
  have e : (AdicComplex.pullback ℓ p).obj ((AdicComplex.extendByZero ℓ j).obj
      ((Plus.singleFunctor _ 0).obj F)) ≅ (AdicComplex.extendByZero ℓ j').obj
        ((Plus.singleFunctor _ 0).obj F') := by
    have := AdicComplex.isIso_extendByZeroBaseChange sqW ((Plus.singleFunctor _ 0).obj F)
    exact (asIso ((AdicComplex.extendByZeroBaseChange sqW.w).app _)).symm ≪≫
      (AdicComplex.extendByZero ℓ j').mapIso ((AdicComplex.pullbackSingleIso ℓ w 0).app F)
  refine ObjectProperty.prop_of_iso AdicComplex.IsLisse
    ((AdicComplex.pushforward ℓ q).mapIso e.symm) ?_
  have : IsAffineHom (j' ≫ t') := MorphismProperty.of_isPullback sqW' inferInstance
  have : IsAffine W' := isAffine_of_isAffineHom (j' ≫ t')
  have : Nonempty W' := by
    obtain ⟨x, -⟩ : (⊥ : PrimeSpectrum V[X]) ∈ Set.range (j' ≫ t') := by
      rw [hj't']
      exact hh
    exact ⟨x⟩
  have : IsIntegral W' := isIntegral_of_isOpenImmersion (j' ≫ t')
  have : Nonempty (Spec (.of B)) := ⟨(v'.surjective (Classical.arbitrary W')).choose⟩
  refine isLisse_pushforward_of_finite_etale q (Spec.map (CommRingCat.ofHom (algebraMap k₀ V))) sqi
    (ObjectProperty.prop_of_iso (AdicComplex.CommutesWithIntegral _) e (hF.pullback p)) ?_
  -- the theorem for curves
  have hπq : π ≫ q = Spec.map (CommRingCat.ofHom (algebraMap V C')) := by
    rw [← ht'q, ← Category.assoc, hπ, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
    exact (congrArg (algebraMap C₀ C') (IsScalarTower.algebraMap_apply V V[X] C₀ x).symm).trans
      (IsScalarTower.algebraMap_apply V C₀ C' x).symm
  obtain ⟨m, s, hs, hker⟩ := H.exists_surjective_away C' hg
  have hi' : Set.range i = {x : PrimeSpectrum C' | algebraMap C₀ C' η ∉ x.asIdeal} :=
    Set.ext fun x ↦ (hik x).trans (by rw [hi₀']; rfl)
  let frames' : CongruentFrames E' ((AdicSheaf.pullback ℓ v').obj F') I :=
    (frames.pullback b).ofIso ((AdicSheaf.pullbackComp ℓ b v).app F ≪≫
      eqToIso (by rw [sqv.w]) ≪≫ ((AdicSheaf.pullbackComp ℓ v' w).app F).symm)
  rw [hπq]
  have : Algebra.Etale C₀ C' := .of_isLocalizationAway γ
  exact isLisse_pushforward_curve k₀ hℓ (H.isLocallyEtaleOverLine C') hs hker i hi' frames'

end

section

variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type u} (Ω : Type u) [CommRing A] [IsDomain A] [Field Ω]
  [IsAlgClosed Ω] [Algebra A Ω] [FaithfulSMul A Ω] [Algebra.IsAlgebraic A Ω] [IsNoetherianRing A]
  (k₀ : Type u) [Field k₀] [IsAlgClosed k₀] [NeZero (ℓ : k₀)] [Algebra k₀ A] {R E : Type u}
  [CommRing R] [CommRing E] [Algebra R E] [FaithfulSMul R E] [Algebra.Etale R E]
  [Module.Finite R E] {F : AdicSheaf ℓ (Spec (.of R))} (hF : F.IsLisse)
  {E' : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)} [FiniteDimensional ℚ_[ℓ] E'] {I : Type}
  [Fintype I] [DecidableEq I] (frames : CongruentFrames E'
    ((AdicSheaf.pullback ℓ (Spec.map (CommRingCat.ofHom (algebraMap R E)))).obj F) I)

include k₀ hF frames

/-- Let `T` be the open subset `g ≠ 0` of the line over `A` and `F` a lisse sheaf on the smaller
open subset `h ≠ 0`, with lattices of constant reduction on a finite étale covering. Over every
large normal ring the direct image of the extension of `F` by zero to `T` is lisse. -/
theorem pushforwardLisse_chart {g h : A[X]} (hh : h ≠ 0) {T : Scheme.{u}}
    (t : T ⟶ Spec (.of A[X])) [IsOpenImmersion t]
    (ht : Set.range t = {x : PrimeSpectrum A[X] | g ∉ x.asIdeal}) (j : Spec (.of R) ⟶ T)
    [IsOpenImmersion j] [QuasiCompact j]
    (hj : Set.range (j ≫ t) = {x : PrimeSpectrum A[X] | h ∉ x.asIdeal}) :
    AdicComplex.pushforwardLisse Ω (t ≫ Spec.map (CommRingCat.ofHom (C : A →+* A[X])))
      ((AdicComplex.extendByZero ℓ j).obj ((Plus.singleFunctor _ 0).obj F)) := by
  have hK : AdicComplex.CommutesWithIntegral (Spec (.of k₀))
      ((AdicComplex.extendByZero ℓ j).obj ((Plus.singleFunctor _ 0).obj F)) := by
    have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
    have : TopologicalSpace.NoetherianSpace T := t.isOpenEmbedding.isInducing.noetherianSpace
    have : IsNoetherian T := {}
    exact (isConstructible_extendByZero j
      (isConstructible_single (isConstructible_of_isLisse hF) 0)).commutesWithIntegral
        (t ≫ Spec.map (CommRingCat.ofHom (C.comp (algebraMap k₀ A))))
  let φ : CommRingCat.of A[X] ⟶ .of R := Spec.preimage (j ≫ t)
  let : Algebra A[X] R := φ.hom.toAlgebra
  have hφ : Spec.map (CommRingCat.ofHom (algebraMap A[X] R)) = j ≫ t := Spec.map_preimage _
  have : IsLocalization.Away h R := by
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A[X] R))) := by
      rw [hφ]
      infer_instance
    exact isLocalization_away_of_range (by rw [hφ, hj])
  let : Algebra A[X] E := Algebra.compHom E (algebraMap A[X] R)
  have : IsScalarTower A[X] R E := .of_algebraMap_eq' rfl
  obtain ⟨a, ha, n, H⟩ := exists_isCurveModel (A := A) (K := Ω) R (E := E) hh
  filter_upwards [eventually_mem A (algebraMap A Ω a)⁻¹,
    eventually_eval_eq_zero_or_isUnit Ω g hh] with V hV hg hVΩ T' p q sq
  have hinj := FaithfulSMul.algebraMap_injective A Ω
  have hinj' : Function.Injective (algebraMap A V) := fun x y h ↦ hinj (congrArg Subtype.val h)
  have : Algebra.IsAlgebraic V Ω := .extendScalars (R := A) hinj'
  have : IsFractionRing V Ω := IsIntegralClosure.isFractionRing_of_algebraic V V
    fun x hx ↦ Subtype.ext hx
  have : IsIntegrallyClosed V := (isIntegrallyClosed_iff_isIntegrallyClosedIn Ω).2 hVΩ
  have : IsAlgClosed (FractionRing V) :=
    IsAlgClosed.of_ringEquiv Ω _ (FractionRing.algEquiv V Ω).symm.toRingEquiv
  let B := V[X] ⊗[A[X]] E
  let : Algebra E B := Algebra.TensorProduct.rightAlgebra
  let : Algebra k₀ V := Algebra.compHom V (algebraMap k₀ A)
  have hℓ : IsUnit (ℓ : V) := by
    rw [← map_natCast (algebraMap k₀ V)]
    exact (NeZero.ne (ℓ : k₀)).isUnit.map _
  exact isLisse_pushforward_chart k₀ hℓ ((Polynomial.map_ne_zero_iff hinj').2 hh) hg
    (H V hV hVΩ B) t ht j hφ.symm hj hK frames sq

end

end ComparisonTheorems.GeometricCanonicalBasis
