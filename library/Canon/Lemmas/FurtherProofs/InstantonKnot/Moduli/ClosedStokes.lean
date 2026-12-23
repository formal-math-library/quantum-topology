/-
Stokes' theorem on the solutions of an equation on a closed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyValue
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveAtlas
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherParameters

/-!
# Stokes' theorem on closed four-manifolds

Let the solutions of an equation of anti-self-duality on a closed four-manifold be regular and
compact up to gauge equivalence.  Then the integral of the derivative of a basic form over them is
zero.  So forms which differ by such a derivative have the same integral.

## Main results

* `FurtherProofs.InstantonKnot.IsOrientedAtlas.integral_eq_zero`: compact spaces with
  parametrisations.
* `FurtherProofs.InstantonKnot.Family.value_eq`: gauge equivalent solutions.
* `FurtherProofs.InstantonKnot.Family.integrable_value`: values of forms are integrable.
* `FurtherProofs.InstantonKnot.Family.integral_eq_zero_of_isExtDeriv`: the solutions.
* `FurtherProofs.InstantonKnot.Family.integral_eq_of_isExtDeriv`: forms with the same integral.
-/

open scoped Manifold ContDiff
open Set Filter Topology Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Atlas

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {S ι : Type*} [MeasurableSpace S]
  [Finite ι] {V : ι → Set E} {φ : ι → E → S}

/-- Integrals for two measures which agree in finitely many parametrisations. -/
private theorem integral_eq_of_forall {μ μ' : Measure S} {g g' : ι → E → ℝ}
    (hg : ∀ i, IsDensityChart μ ν (V i) (φ i) (g i))
    (hg' : ∀ i, IsDensityChart μ' ν (V i) (φ i) (g' i)) (hcov : ∀ x, ∃ i, ∃ s ∈ V i, φ i s = x)
    {f f' : S → ℝ} (h : ∀ i, ∀ s ∈ V i, g i s * f (φ i s) = g' i s * f' (φ i s))
    (hf : Integrable f' μ') : ∫ x, f x ∂μ = ∫ x, f' x ∂μ' := by
  obtain ⟨n, ⟨c⟩⟩ := Finite.exists_equiv_fin ι
  let A : Fin n → Set S := disjointed fun a => φ (c.symm a) '' V (c.symm a)
  have hAd : Pairwise (Function.onFun Disjoint A) := disjoint_disjointed _
  have hV (i : ι) : MeasurableSet (φ i '' V i) :=
    (hg i).measurableSet_image (hg i).measurableSet Subset.rfl
  have hAm (a : Fin n) : MeasurableSet (A a) := by
    rw [show A a = _ from disjointed_eq_inter_compl _ a]
    exact (hV _).inter (.iInter fun d => .iInter fun _ => (hV _).compl)
  have hAU : ⋃ a, A a = univ := by
    rw [iUnion_disjointed]
    exact eq_univ_of_forall fun x => mem_iUnion.2 ((hcov x).elim fun i hi =>
      ⟨c i, by simpa using hi⟩)
  have h1 (a : Fin n) : IntegrableOn f (A a) μ ∧ ∫ x in A a, f x ∂μ = ∫ x in A a, f' x ∂μ' := by
    have hB := (hg (c.symm a)).measurableSet_inter_preimage (hAm a)
    have hBA : φ (c.symm a) '' (V (c.symm a) ∩ φ (c.symm a) ⁻¹' A a) = A a := by
      rw [image_inter_preimage, inter_eq_right]
      exact disjointed_subset _ a
    have h2 := hf.integrableOn (s := A a)
    rw [← hBA, (hg' _).integrableOn_image_iff hB inter_subset_left] at h2
    rw [← hBA, (hg _).integrableOn_image_iff hB inter_subset_left,
      (hg _).setIntegral_image hB inter_subset_left, (hg' _).setIntegral_image hB inter_subset_left]
    exact ⟨(integrableOn_congr_fun (fun s hs => h _ s hs.1) hB).2 h2,
      setIntegral_congr_fun hB fun s hs => h _ s hs.1⟩
  rw [← setIntegral_univ, ← setIntegral_univ (μ := μ'), ← hAU,
    integral_iUnion_fintype hAm hAd fun a => (h1 a).1,
    integral_iUnion_fintype hAm hAd fun a => hf.integrableOn]
  exact Finset.sum_congr rfl fun a _ => (h1 a).2

/-- **Stokes' theorem** on a compact space with parametrisations: the integral of the derivatives
`b'` of forms `b` is zero. -/
theorem IsOrientedAtlas.integral_eq_zero [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] [ν.IsAddHaarMeasure] [PseudoEMetricSpace S]
    [CompactSpace S] [BorelSpace S] {k : ℕ} {b : ι → E → E [⋀^Fin k]→L[ℝ] ℝ}
    {b' : ι → E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ} (h : IsOrientedAtlas V φ b)
    (h' : IsOrientedAtlas V φ b') (hb : ∀ i, ∀ s ∈ V i, extDeriv (b i) s = b' i s)
    (e : Basis (Fin (k + 1)) ℝ E) (hcov : ∀ x, ∃ i, ∃ s ∈ V i, φ i s = x) {μ : Measure S}
    {g : ι → E → ℝ} (hg : ∀ i, IsDensityChart μ ν (V i) (φ i) (g i)) {f : S → ℝ}
    (hf : ∀ i, ∀ s ∈ V i, g i s * f (φ i s) = b' i s e) : ∫ x, f x ∂μ = 0 := by
  obtain ⟨μ', g', hg', h0, hgg⟩ := exists_isDensityChart (V := V) (φ := φ) ν h.isOpen
    h.isOpenEmbedding fun i j s t hs ht hst => by
      obtain ⟨θ, θ', h1, h2, h3, h4, -⟩ := h.change i j hs ht hst
      exact ⟨θ, θ', h1, h2, h3, h4.ne'⟩
  have hA : IsFormAtlas V φ g' b :=
    { isOpen := h.isOpen
      isOpenEmbedding := h.isOpenEmbedding
      locallyLipschitzOn := h.locallyLipschitzOn
      pos := fun i _ hs => h0 i _ hs
      contDiffOn := h.contDiffOn
      change := fun i j s t hs ht hst => by
        obtain ⟨θ, θ', h1, h2, h3, h4, h5⟩ := h.change i j hs ht hst
        refine ⟨θ, θ', h1, h2, h3, h4, ?_, h5⟩
        rw [hgg i j s θ θ' hs (h1 ▸ ht) h2 h3, abs_of_pos h4, h1] }
  choose i s hs hx using hcov
  have h1 (j : ι) (t : E) (ht : t ∈ V j) :
      g' j t * (b' (i (φ j t)) (s (φ j t)) e / g' (i (φ j t)) (s (φ j t))) = b' j t e := by
    obtain ⟨θ, θ', h1, h2, h3, h4, h5⟩ := h'.change j (i (φ j t)) ht (hs _) (hx _).symm
    have h6 := hgg j _ t θ θ' ht (h1 ▸ hs _) h2 h3
    rw [h1, abs_of_pos h4] at h6
    rw [h5, compContinuousLinearMap_basis, h6, mul_assoc, mul_div_cancel₀ _ (h0 _ _ (hs _)).ne']
  have h2 := hA.integral_eq_zero e hg' isCompact_univ (fun x _ => ⟨i x, s x, hs x, hx x⟩)
    (fun _ _ _ h => (h trivial).elim) (f := fun x => b' (i x) (s x) e / g' (i x) (s x))
    (fun _ h => (h trivial).elim) fun j t ht => by rw [h1 j t ht, hb j t ht]
  exact (integral_eq_of_forall hg hg' (fun x => ⟨i x, s x, hs x, hx x⟩)
    (fun j t ht => (hf j t ht).trans (h1 j t ht).symm) h2.1).trans h2.2

end Atlas

namespace Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {k : ℕ}

section Value

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} {K : Set (Λ × (M → FormSpace))} [(P.problem fun _ _ => ()).IsInvariant K]
  {S 𝒟 : Set (M → FormSpace)} {o : P.Signs S}
  (hcov : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, ∃ V γ,
    o.IsPositiveFamily (EuclideanSpace.basisFun (Fin k) ℝ).toBasis V γ ∧ ∃ s ∈ V, γ s = z)
  (hgap : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, ∃ D, F.HasGap z.field D)
  (hS : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, z.field ∈ S)
include hgap hS

/-- The value of a basic form in a positive family. -/
theorem Signs.IsPositiveFamily.density_mul_value {V : Set (EuclideanSpace ℝ (Fin k))}
    {γ : EuclideanSpace ℝ (Fin k) → (P.problem fun _ _ => ()).SolutionSpace K}
    (h : o.IsPositiveFamily (EuclideanSpace.basisFun (Fin k) ℝ).toBasis V γ)
    {Ω : SectionForm M FormSpace k} (hΩ : F.IsBasic 𝒟 Ω) {s : EuclideanSpace ℝ (Fin k)}
    (hs : s ∈ V) (h𝒟 : (γ s).field ∈ 𝒟) :
    orbitDensity (Problem.coordinates k) γ s * (P.problem fun _ _ => ()).value o.sgn (Ω.onPairs Λ)
      ((γ s).parameter, (γ s).field) = Ω.pullback (fun u => (γ u).field) s
        (EuclideanSpace.basisFun (Fin k) ℝ).toBasis := by
  rw [(h.isPositiveChart (fun s _ => hgap (γ s)) fun s _ => hS (γ s)).density_mul_value hs]
  · refine congrArg (Ω (γ s).field) (funext fun j => ?_)
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  · exact fun y j ξ hξ hξ0 hy => hΩ.apply_eq_zero h𝒟 (γ s).isSolution.isField.1 hξ hξ0
      (congrArg Prod.snd hy)

include hcov

/-- **Gauge equivalent solutions** have the same value. -/
theorem value_eq (ho : o.IsInvariant) {Ω : SectionForm M FormSpace k} (hΩ : F.IsBasic 𝒟 Ω)
    {z z' : (P.problem fun _ _ => ()).SolutionSpace K} (hz : z.field ∈ 𝒟) (hz' : z'.field ∈ 𝒟)
    (h : (OrbitSpace.mk z : OrbitSpace F.boundedGaugeGroup _) = OrbitSpace.mk z') :
    (P.problem fun _ _ => ()).value o.sgn (Ω.onPairs Λ) (z.parameter, z.field) =
      (P.problem fun _ _ => ()).value o.sgn (Ω.onPairs Λ) (z'.parameter, z'.field) := by
  obtain ⟨g, rfl⟩ := OrbitSpace.mk_eq_iff.1 h
  obtain ⟨V, γ, hγ, s, hs, rfl⟩ := hcov z
  obtain ⟨C, hC⟩ := F.imaginaryForms.exists_isEmbedded
  obtain ⟨R, hR⟩ := exists_coordinates_smul_eq (k := k) hC (fun z => by
    obtain ⟨V, γ, h1, s, hs, rfl⟩ := hcov z
    simpa using isRegularPair_of_isInvertible (h1.isInvertible s hs)) g (γ s)
  have h1 := hγ.density_mul_value hgap hS hΩ hs hz
  have h2 := (hγ.smul ho hS g).density_mul_value hgap hS hΩ hs hz'
  obtain ⟨L, hL⟩ := hγ.isOrbitChart.velocity s hs
  have h3 : orbitDensity (Problem.coordinates k) γ s =
      |(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))).det| *
        orbitDensity (Problem.coordinates k) (fun u => g • γ u) s := by
    refine orbitDensity_eq (R := R) ?_
    have h4 : (fun u => Problem.coordinates k (g • γ s) (g • γ u)) =ᶠ[𝓝 s]
        R ∘ fun u => Problem.coordinates k (γ s) (γ u) :=
      (hγ.isOrbitChart.continuousOn.continuousAt (hγ.isOpen.mem_nhds hs)).eventually hR
    rw [ContinuousLinearMap.comp_id, h4.fderiv_eq, hL.fderiv]
    exact (R.toContinuousLinearEquiv.hasFDerivAt.comp s hL).fderiv
  have h4 : orbitDensity (Problem.coordinates k) γ s ≠ 0 := by
    rw [orbitDensity, hL.fderiv]
    exact abs_ne_zero.2 (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  rw [show (ContinuousLinearMap.id ℝ _).det = 1 from LinearMap.det_id, abs_one, one_mul] at h3
  rw [hΩ.pullback_smul hγ.isOpen hγ.isSmoothFamily hs hz, ← h1, ← h3] at h2
  exact (mul_left_cancel₀ h4 h2).symm

end Value

omit [CompactSpace M] in
/-- The solutions of a proper equation are compact up to gauge equivalence. -/
private theorem compactSpace_orbitSpace {P : Family F Unit} (hp : P.IsProperAt ()) :
    CompactSpace (OrbitSpace F.boundedGaugeGroup ((P.problem fun _ _ => ()).SolutionSpace univ)) :=
  ⟨(isCompact_image_mk (K := univ) isCompact_univ (fun _ _ => hp)
    fun _ _ _ => trivial).of_isClosed_subset isClosed_univ fun q _ =>
      q.exists_mk_eq.imp fun _ hz => ⟨trivial, hz⟩⟩

section Integral

variable {P : Family F Unit} {S 𝒟 : Set (M → FormSpace)} {o : P.Signs S} (ho : o.IsInvariant)
  (hcov : ∀ z : (P.problem fun _ _ => ()).SolutionSpace univ, ∃ V γ,
    o.IsPositiveFamily (EuclideanSpace.basisFun (Fin k) ℝ).toBasis V γ ∧ ∃ s ∈ V, γ s = z)
  (hgap : ∀ z : (P.problem fun _ _ => ()).SolutionSpace univ, ∃ D, F.HasGap z.field D)
  (hS : ∀ z : (P.problem fun _ _ => ()).SolutionSpace univ, z.field ∈ S) (hp : P.IsProperAt ())
  (h𝒟 : ∀ z : (P.problem fun _ _ => ()).SolutionSpace univ, z.field ∈ 𝒟)
include ho hcov hgap hS hp h𝒟

/-- **The value of a basic form is integrable** over the solutions. -/
theorem integrable_value {Ω : SectionForm M FormSpace k} {Ω' : SectionForm M FormSpace (k + 1)}
    (hΩ : F.IsBasic 𝒟 Ω) (hd : F.forms.IsExtDeriv 𝒟 Ω Ω') :
    Integrable (fun q : OrbitSpace F.boundedGaugeGroup
      ((P.problem fun _ _ => ()).SolutionSpace univ) => (P.problem fun _ _ => ()).value o.sgn
        (Ω.onPairs Unit) (q.exists_mk_eq.choose.parameter, q.exists_mk_eq.choose.field))
          ((P.problem fun _ _ => ()).volume univ k) := by
  have := compactSpace_orbitSpace hp
  rw [← integrableOn_univ]
  refine LocallyIntegrable.integrableOn_isCompact (fun q => ?_) isCompact_univ
  obtain ⟨z, rfl⟩ := q.exists_mk_eq
  obtain ⟨V, γ, hγ, s, hs, rfl⟩ := hcov z
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hγ.isOpen.mem_nhds hs)
  have h2 := (isVolume_volume hcov hgap).2 _ _ hγ.isOrbitChart
  refine ⟨(fun s => OrbitSpace.mk (γ s)) '' Metric.closedBall s r, ?_, ?_⟩
  · have h3 := hγ.isOpenEmbedding.isOpenMap.image_mem_nhds (x := ⟨s, hs⟩)
      (preimage_coe_mem_nhds_subtype.2 (mem_nhdsWithin_of_mem_nhds
        (Metric.closedBall_mem_nhds s hr)))
    refine mem_of_superset h3 ?_
    rintro - ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rw [h2.integrableOn_image_iff Metric.isClosed_closedBall.measurableSet hrV]
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall s r) ?_
    refine ContinuousOn.congr (f := fun u => Ω.pullback (fun s => (γ s).field) u
      (EuclideanSpace.basisFun (Fin k) ℝ).toBasis) ?_ fun u hu => ?_
    · exact (((ContinuousAlternatingMap.apply ℝ _ ℝ _).continuous.comp_continuousOn
        (hd.contDiffOn hγ.isOpen hγ.isSmoothFamily fun _ _ => h𝒟 _).continuousOn)).mono hrV
    · exact (congrArg _ (value_eq hcov hgap hS ho hΩ (h𝒟 _) (h𝒟 _)
        (OrbitSpace.exists_mk_eq _).choose_spec)).trans
          (hγ.density_mul_value hgap hS hΩ (hrV hu) (h𝒟 _))

end Integral

/-- **Stokes' theorem on a closed four-manifold**: the integral of the derivative `Ω'` of a basic
form `Ω` over the solutions is zero, if they are compact and belong to positive families. -/
theorem integral_eq_zero_of_isExtDeriv {P : Family F Unit} {S 𝒟 : Set (M → FormSpace)}
    {o : P.Signs S} (ho : o.IsInvariant)
    (hcov : ∀ z : (P.problem fun _ _ => ()).SolutionSpace univ, ∃ V γ,
      o.IsPositiveFamily (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis V γ ∧ ∃ s ∈ V, γ s = z)
    (hgap : ∀ z : (P.problem fun _ _ => ()).SolutionSpace univ, ∃ D, F.HasGap z.field D)
    (hS : ∀ z : (P.problem fun _ _ => ()).SolutionSpace univ, z.field ∈ S) (hp : P.IsProperAt ())
    {Ω : SectionForm M FormSpace k} {Ω' : SectionForm M FormSpace (k + 1)} (hΩ : F.IsBasic 𝒟 Ω)
    (hΩ' : F.IsBasic 𝒟 Ω') (hd : F.forms.IsExtDeriv 𝒟 Ω Ω')
    (h𝒟 : ∀ z : (P.problem fun _ _ => ()).SolutionSpace univ, z.field ∈ 𝒟) :
    (P.problem fun _ _ => ()).integral univ o.sgn (Ω'.onPairs Unit) = 0 := by
  have := compactSpace_orbitSpace hp
  obtain ⟨n, V, γ, hγ, h2⟩ := exists_fin_isPositiveFamily isCompact_univ fun z _ => hcov z
  refine (isOrientedAtlas ho hS hgap hγ hΩ hd h𝒟).integral_eq_zero
    (isOrientedAtlas ho hS hgap hγ hΩ' hd.closed h𝒟)
    (fun i s hs => hd.extDeriv_eq (hγ i).isOpen (hγ i).isSmoothFamily (fun _ _ => h𝒟 _) s hs)
    (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis (fun q => h2 q trivial)
    (fun i => (isVolume_volume hcov hgap).2 _ _ (hγ i).isOrbitChart) fun i s hs => ?_
  rw [← (hγ i).density_mul_value hgap hS hΩ' hs (h𝒟 _),
    value_eq hcov hgap hS ho hΩ' (h𝒟 _) (h𝒟 _) (OrbitSpace.exists_mk_eq _).choose_spec]

/-- **Forms which differ by a derivative** have the same integral over the solutions. -/
theorem integral_eq_of_isExtDeriv {P : Family F Unit} {S 𝒟 : Set (M → FormSpace)}
    {o : P.Signs S} (ho : o.IsInvariant)
    (hcov : ∀ z : (P.problem fun _ _ => ()).SolutionSpace univ, ∃ V γ,
      o.IsPositiveFamily (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis V γ ∧ ∃ s ∈ V, γ s = z)
    (hgap : ∀ z : (P.problem fun _ _ => ()).SolutionSpace univ, ∃ D, F.HasGap z.field D)
    (hS : ∀ z : (P.problem fun _ _ => ()).SolutionSpace univ, z.field ∈ S) (hp : P.IsProperAt ())
    (h𝒟 : ∀ z : (P.problem fun _ _ => ()).SolutionSpace univ, z.field ∈ 𝒟)
    {β : SectionForm M FormSpace k} {Ω Ω₁ : SectionForm M FormSpace (k + 1)}
    {Ω' : SectionForm M FormSpace (k + 2)} (hβ : F.IsBasic 𝒟 β) (hΩ : F.IsBasic 𝒟 Ω)
    (hΩ₁ : F.IsBasic 𝒟 Ω₁) (hd : F.forms.IsExtDeriv 𝒟 β (Ω₁ - Ω))
    (hd' : F.forms.IsExtDeriv 𝒟 Ω Ω') :
    (P.problem fun _ _ => ()).integral univ o.sgn (Ω₁.onPairs Unit) =
      (P.problem fun _ _ => ()).integral univ o.sgn (Ω.onPairs Unit) := by
  have h1 : F.IsBasic 𝒟 (Ω₁ - Ω) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ Ω]
    exact hΩ₁.add (hΩ.const_smul _)
  have h2 := integral_eq_zero_of_isExtDeriv ho hcov hgap hS hp hβ h1 hd h𝒟
  have h3 := integral_add (integrable_value ho hcov hgap hS hp h𝒟 h1 hd.closed)
    (integrable_value ho hcov hgap hS hp h𝒟 hΩ hd')
  exact (integral_congr_ae (ae_of_all _ fun _ => (congrArg (_ * ·) (sub_add_cancel _ _).symm).trans
    (mul_add _ _ _))).trans (h3.trans ((congrArg (· + _) h2).trans (zero_add _)))

end Family

end FurtherProofs.InstantonKnot
