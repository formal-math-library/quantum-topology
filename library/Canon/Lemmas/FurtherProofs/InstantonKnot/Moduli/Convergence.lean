/-
Integrals over spaces that converge in parametrisations.
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Density

/-!
# Integrals over spaces that converge in parametrisations

The spaces of solutions for long necks do not converge as sets, but near each point of the limit
they are parametrised by one ball, and the parametrisations and the densities converge.  Outside
finitely many such parts the integrals are small.  There may be several sheets near each point.

## Main results

* `FurtherProofs.InstantonKnot.tendsto_setIntegral_biUnion`: the integrals over finitely many
  parts converge.
* `FurtherProofs.InstantonKnot.tendsto_integral_of_charts`: the integrals converge.
-/

open MeasureTheory Set Filter Metric
open scoped Topology

namespace FurtherProofs.InstantonKnot

namespace IsDensityChart

variable {E S : Type*} [MeasurableSpace E] [MeasurableSpace S] {μ : Measure S} {ν : Measure E}
  {V A : Set E} {φ : E → S} {g : E → ℝ}

/-- Images of measurable sets are measurable. -/
theorem measurableSet_image (h : IsDensityChart μ ν V φ g) (hA : MeasurableSet A) (hAV : A ⊆ V) :
    MeasurableSet (φ '' A) := by
  have h1 := h.measurableEmbedding.measurableSet_image.2 (measurable_subtype_coe hA)
  rwa [domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hAV] at h1

/-- The parameters of a measurable set form a measurable set. -/
theorem measurableSet_inter_preimage (h : IsDensityChart μ ν V φ g) {B : Set S}
    (hB : MeasurableSet B) : MeasurableSet (V ∩ φ ⁻¹' B) := by
  rw [← Subtype.image_preimage_coe]
  exact h.measurableSet.subtype_image (h.measurableEmbedding.measurable hB)

/-- Parametrisations of smaller parts. -/
theorem mono (h : IsDensityChart μ ν V φ g) (hA : MeasurableSet A) (hAV : A ⊆ V) :
    IsDensityChart μ ν A φ g where
  measurableSet := hA
  measurableEmbedding := h.measurableEmbedding.comp (f := Set.inclusion hAV)
    ⟨inclusion_injective hAV, measurable_inclusion hAV, fun {B} hB => by
      have h1 : inclusion hAV '' B = Subtype.val ⁻¹' (Subtype.val '' B) := by
        ext ⟨x, hx⟩
        simp [Subtype.ext_iff]
      exact h1 ▸ measurable_subtype_coe (hA.subtype_image hB)⟩
  nonneg hs := h.nonneg (hAV hs)
  aemeasurable := h.aemeasurable.mono_measure (Measure.restrict_mono hAV le_rfl)
  measure_image hB hBA := h.measure_image hB (hBA.trans hAV)

end IsDensityChart

section

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {f : S → ℝ} (hf : Integrable f μ)
  {A B : Set S} (hA : MeasurableSet A)

include hf hA

/-- The integral over a union, part by part. -/
theorem setIntegral_union_eq (hB : MeasurableSet B) :
    ∫ x in A ∪ B, f x ∂μ = ∫ x in B, f x ∂μ + ∫ x in A \ B, f x ∂μ := by
  rw [union_comm, ← union_sdiff_self, setIntegral_union disjoint_sdiff_right (hA.diff hB)
    hf.integrableOn hf.integrableOn]

/-- An integral differs from that over a part by at most the integral of the absolute value outside
the part. -/
theorem abs_integral_sub_setIntegral_le {ε : ℝ} (h : ∫ x in Aᶜ, |f x| ∂μ ≤ ε) :
    |∫ x, f x ∂μ - ∫ x in A, f x ∂μ| ≤ ε := by
  rw [← integral_add_compl hA hf, add_sub_cancel_left]
  exact abs_integral_le_integral_abs.trans h

end

section Compact

variable {ι : Type*} {l : Filter ι} {S : ι → Type*} {E E' : Type*} [TopologicalSpace E]
  [TopologicalSpace E'] {K : Set E} {K' : Set E'} (hK : IsCompact K) (hK' : IsCompact K')
  {φ : ∀ i, E → S i} {φ' : ∀ i, E' → S i} {𝒢 : E → Filter (Σ i, S i)} {𝒢' : E' → Filter (Σ i, S i)}
  (hφ : ∀ s ∈ K, Tendsto (fun p => (⟨p.1, φ p.1 p.2⟩ : Σ i, S i)) (l ×ˢ 𝓝 s) (𝒢 s))
  (hφ' : ∀ t ∈ K', Tendsto (fun p => (⟨p.1, φ' p.1 p.2⟩ : Σ i, S i)) (l ×ˢ 𝓝 t) (𝒢' t))

include hK hφ

/-- The images of a compact set of parameters leave the points which are far from all limits. -/
theorem eventually_notMem_image_of_isCompact {𝓕 : Filter (Σ i, S i)} (hF : Tendsto Sigma.fst 𝓕 l)
    (hd : ∀ s ∈ K, Disjoint (𝒢 s) 𝓕) : ∀ᶠ x in 𝓕, x.2 ∉ φ x.1 '' K := by
  have h1 : ∀ᶠ p in 𝓕 ×ˢ 𝓝ˢ K, φ p.1.1 p.2 ≠ p.1.2 :=
    hK.mem_prod_nhdsSet_of_forall fun s hs => by
      obtain ⟨U, hU, V, hV, hUV⟩ := Filter.disjoint_iff.1 (hd s hs)
      filter_upwards [(hφ s hs).comp (hF.prodMap tendsto_id) hU, tendsto_fst.eventually hV]
        with p h2 h3 h4
      have h5 : (⟨p.1.1, φ p.1.1 p.2⟩ : Σ i, S i) ∈ U := h2
      rw [h4] at h5
      exact disjoint_left.1 hUV h5 h3
  refine h1.curry.mono fun x hx => ?_
  rintro ⟨s, hs, h2⟩
  exact hx.self_of_nhdsSet s hs h2

include hK' hφ'

/-- The images of compact sets of parameters are disjoint at late stages, if their limits are far
from each other. -/
theorem eventually_disjoint_image (hd : ∀ s ∈ K, ∀ t ∈ K', Disjoint (𝒢 s) (𝒢' t)) :
    ∀ᶠ i in l, Disjoint (φ i '' K) (φ' i '' K') := by
  have h1 : ∀ᶠ p in l ×ˢ 𝓝ˢ (K ×ˢ K'), φ p.1 p.2.1 ≠ φ' p.1 p.2.2 :=
    (hK.prod hK').mem_prod_nhdsSet_of_forall fun q hq => by
      obtain ⟨U, hU, V, hV, hUV⟩ := Filter.disjoint_iff.1 (hd _ hq.1 _ hq.2)
      have h2 : Tendsto (fun p : ι × E × E' => (p.1, p.2.1)) (l ×ˢ 𝓝 q) (l ×ˢ 𝓝 q.1) :=
        tendsto_id.prodMap (continuous_fst.tendsto q)
      have h3 : Tendsto (fun p : ι × E × E' => (p.1, p.2.2)) (l ×ˢ 𝓝 q) (l ×ˢ 𝓝 q.2) :=
        tendsto_id.prodMap (continuous_snd.tendsto q)
      filter_upwards [(hφ _ hq.1).comp h2 hU, (hφ' _ hq.2).comp h3 hV] with p h4 h5 h6
      have h7 : (⟨p.1, φ p.1 p.2.1⟩ : Σ i, S i) ∈ U := h4
      rw [h6] at h7
      exact disjoint_left.1 hUV h7 h5
  refine h1.curry.mono fun i hi => disjoint_left.2 ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h2⟩
  exact hi.self_of_nhdsSet (s, t) ⟨hs, ht⟩ h2.symm

end Compact

variable {ι S' D : Type*} {l : Filter ι} {S : ι → Type*} {E : S' → Type*}
  [∀ c, NormedAddCommGroup (E c)] [Finite D] {𝒩 : S' → Filter (Σ i, S i)}
  (sep : ∀ c c', c ≠ c' → Disjoint (𝒩 c) (𝒩 c'))
  {r : S' → ℝ} {φ : ∀ c, D → ∀ i, E c → S i} {φ' : ∀ c, E c → S'}
  (conv : ∀ c d, ∀ t ∈ closedBall 0 (r c),
    Tendsto (fun p => (⟨p.1, φ c d p.1 p.2⟩ : Σ i, S i)) (l ×ˢ 𝓝 t) (𝒩 (φ' c t)))
  (near : ∀ c, ∀ t ∈ ball 0 (r c), ∀ᶠ x in 𝒩 (φ' c t),
    x.2 ∈ ⋃ d, φ c d x.1 '' closedBall 0 (r c))

include conv in
omit [Finite D] in
/-- The points with a fixed parameter converge. -/
theorem tendsto_of_mem_closedBall {c : S'} (d : D) {t : E c} (ht : t ∈ closedBall 0 (r c)) :
    Tendsto (fun i => (⟨i, φ c d i t⟩ : Σ i, S i)) l (𝒩 (φ' c t)) :=
  (conv c d t ht).comp (tendsto_id.prodMk tendsto_const_nhds)

include conv near in
omit [Finite D] in
/-- Points of a part of the limit with an inner parameter lie in the part at late stages. -/
theorem eventually_mem_image {c c' : S'} (d : D) {t : E c} (ht : t ∈ closedBall 0 (r c)) {s : E c'}
    (hs : s ∈ ball 0 (r c')) (h : φ' c t = φ' c' s) :
    ∀ᶠ i in l, φ c d i t ∈ ⋃ d, φ c' d i '' closedBall 0 (r c') :=
  (tendsto_of_mem_closedBall conv d ht).eventually (h ▸ near c' s hs)

include sep conv in
/-- Points outside a part of the limit lie outside the part at late stages. -/
theorem eventually_notMem_image {c c' : S'} [ProperSpace (E c')] (d : D) {t : E c}
    (ht : t ∈ closedBall 0 (r c)) (h : φ' c t ∉ φ' c' '' closedBall 0 (r c')) :
    ∀ᶠ i in l, φ c d i t ∉ ⋃ d, φ c' d i '' closedBall 0 (r c') := by
  simp only [mem_iUnion, not_exists, mem_image, not_and]
  refine eventually_all.2 fun d' => ?_
  have h1 := eventually_notMem_image_of_isCompact (isCompact_closedBall 0 (r c')) (conv c' d')
    (𝓕 := map (fun i => (⟨i, φ c d i t⟩ : Σ i, S i)) l) tendsto_id fun s hs =>
      (sep _ _ fun e => h ⟨s, hs, e⟩).mono_right (tendsto_of_mem_closedBall conv d ht)
  exact h1.mono fun i hi s hs h2 => hi ⟨s, hs, h2⟩

variable [∀ c, NormedSpace ℝ (E c)] [∀ c, FiniteDimensional ℝ (E c)]
  [∀ c, MeasurableSpace (E c)] [∀ c, BorelSpace (E c)] [∀ i, MeasurableSpace (S i)]
  [MeasurableSpace S'] {μ : ∀ i, Measure (S i)} {μ' : Measure S'} {ν : ∀ c, Measure (E c)}
  [∀ c, (ν c).IsAddHaarMeasure] {h : ∀ i, S i → ℝ} {h' : S' → ℝ}
  (hi : ∀ᶠ i in l, Integrable (h i) (μ i)) (hi' : Integrable h' μ') (hr : ∀ c, 0 < r c)
  {g : ∀ c, D → ι → E c → ℝ} {g' : ∀ c, E c → ℝ}
  (disj : ∀ c d d', d ≠ d' → ∀ᶠ i in l,
    Disjoint (φ c d i '' closedBall 0 (r c)) (φ c d' i '' closedBall 0 (r c)))
  (chart : ∀ c d, ∀ᶠ i in l,
    IsDensityChart (μ i) (ν c) (closedBall 0 (r c)) (φ c d i) (g c d i))
  (chart' : ∀ c, IsDensityChart μ' (ν c) (closedBall 0 (r c)) (φ' c) (g' c))
  (dens : ∀ c d, ∀ t ∈ closedBall 0 (r c),
    Tendsto (fun p => g c d p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 (g' c t)))
  (val : ∀ c, Tendsto (fun x => h x.1 x.2) (𝒩 c) (𝓝 (h' c)))

include conv dens val in
omit [Finite D] [∀ c, NormedSpace ℝ (E c)] [∀ c, FiniteDimensional ℝ (E c)]
  [∀ c, MeasurableSpace (E c)] [∀ c, BorelSpace (E c)] [∀ i, MeasurableSpace (S i)]
  [MeasurableSpace S'] in
/-- The products of the densities and of the functions converge. -/
theorem tendsto_mul_apply {c : S'} (d : D) {t : E c} (ht : t ∈ closedBall 0 (r c)) :
    Tendsto (fun p => g c d p.1 p.2 * h p.1 (φ c d p.1 p.2)) (l ×ˢ 𝓝 t)
      (𝓝 (g' c t * h' (φ' c t))) :=
  (dens c d t ht).mul ((val _).comp (conv c d t ht))

include conv dens val in
omit [Finite D] [∀ c, MeasurableSpace (E c)] [∀ c, BorelSpace (E c)] [∀ i, MeasurableSpace (S i)]
  [MeasurableSpace S'] in
/-- These products are bounded at late stages. -/
theorem eventually_abs_le (c : S') (d : D) :
    ∃ M, ∀ᶠ i in l, ∀ t ∈ closedBall 0 (r c), |g c d i t * h i (φ c d i t)| ≤ M := by
  have : ProperSpace (E c) := FiniteDimensional.proper_real (E c)
  refine (isCompact_closedBall (0 : E c) (r c)).induction_on ⟨0, by simp⟩
    (fun s t hst ⟨M, hM⟩ => ⟨M, hM.mono fun i hi x hx => hi x (hst hx)⟩)
    (fun s t ⟨M, hM⟩ ⟨M', hM'⟩ => ⟨max M M', ?_⟩) fun t ht => ?_
  · filter_upwards [hM, hM'] with i h1 h2 x hx
    exact hx.elim (fun hx => (h1 x hx).trans (le_max_left _ _)) fun hx =>
      (h2 x hx).trans (le_max_right _ _)
  · obtain ⟨p, hp, q, hq, H⟩ := eventually_prod_iff.1
      ((tendsto_mul_apply conv dens val d ht).abs.eventually_le_const (lt_add_one _))
    exact ⟨{x | q x}, mem_nhdsWithin_of_mem_nhds hq, _, hp.mono fun i hi x hx => H hi hx⟩

include chart in
omit [∀ c, NormedSpace ℝ (E c)] [∀ c, FiniteDimensional ℝ (E c)] [MeasurableSpace S']
  [∀ c, (ν c).IsAddHaarMeasure] in
/-- Finitely many parts are measurable. -/
theorem eventually_measurableSet (C : Finset S') :
    ∀ᶠ i in l, MeasurableSet (⋃ c ∈ C, ⋃ d, φ c d i '' closedBall 0 (r c)) := by
  filter_upwards [(Finset.eventually_all C).2 fun c _ => eventually_all.2 (chart c)] with i hn
  exact C.measurableSet_biUnion fun c hc => .iUnion fun d =>
    (hn c hc d).measurableSet_image measurableSet_closedBall subset_rfl

variable [l.IsCountablyGenerated]

include sep conv near hi hr chart chart' dens val

/-- The integrals over a part less finitely many others converge. -/
theorem tendsto_setIntegral_diff (c : S') (d : D) (C : Finset S') :
    Tendsto (fun i => ∫ x in φ c d i '' closedBall 0 (r c) \
      ⋃ c' ∈ C, ⋃ d, φ c' d i '' closedBall 0 (r c'), h i x ∂μ i) l
        (𝓝 (∫ x in φ' c '' closedBall 0 (r c) \ ⋃ c' ∈ C, φ' c' '' closedBall 0 (r c'),
          h' x ∂μ')) := by
  have : ∀ c, ProperSpace (E c) := fun c => FiniteDimensional.proper_real (E c)
  set B := closedBall (0 : E c) (r c)
  set U := fun i => ⋃ c' ∈ C, ⋃ d, φ c' d i '' closedBall 0 (r c')
  set U' := ⋃ c' ∈ C, φ' c' '' closedBall 0 (r c')
  let A i := B ∩ φ c d i ⁻¹' (U i)ᶜ
  let A' := B ∩ φ' c ⁻¹' U'ᶜ
  let F i s := g c d i s * h i (φ c d i s)
  let F' s := g' c s * h' (φ' c s)
  -- the integrals in the parameters
  have hU'm : MeasurableSet U' := C.measurableSet_biUnion fun c' _ =>
    (chart' c').measurableSet_image measurableSet_closedBall subset_rfl
  have e' : ∫ x in φ' c '' B \ U', h' x ∂μ' = ∫ s, A'.indicator F' s ∂ν c := by
    have hA : MeasurableSet A' := (chart' c).measurableSet_inter_preimage hU'm.compl
    rw [integral_indicator hA, ← (chart' c).setIntegral_image hA inter_subset_left,
      image_inter_preimage, sdiff_eq]
  have e : ∀ᶠ i in l, Integrable ((A i).indicator (F i)) (ν c) ∧
      ∫ x in φ c d i '' B \ U i, h i x ∂μ i = ∫ s, (A i).indicator (F i) s ∂ν c := by
    filter_upwards [hi, eventually_measurableSet chart C, chart c d] with i hi hn hc
    have hA : MeasurableSet (A i) := hc.measurableSet_inter_preimage hn.compl
    refine ⟨((hc.integrableOn_image_iff hA inter_subset_left _).1
      hi.integrableOn).integrable_indicator hA, ?_⟩
    rw [integral_indicator hA, ← hc.setIntegral_image hA inter_subset_left, image_inter_preimage,
      sdiff_eq]
  rw [e']
  refine Tendsto.congr' (e.mono fun n hn => hn.2.symm) ?_
  -- spheres do not matter
  have hs : ∀ᵐ s ∂ν c, s ∉ sphere (0 : E c) (r c) :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere_of_ne_zero (ν c) 0 (hr c).ne')
  have hZ : μ' (⋃ c' ∈ C, φ' c' '' sphere 0 (r c')) = 0 := by
    refine (measure_biUnion_null_iff C.countable_toSet).2 fun c' _ => ?_
    rw [(chart' c').measure_image isClosed_sphere.measurableSet sphere_subset_closedBall,
      Measure.restrict_eq_zero.2 (Measure.addHaar_sphere_of_ne_zero (ν c') 0 (hr c').ne'),
      lintegral_zero_measure]
  have hg : ∀ᵐ s ∂ν c, s ∈ B → φ' c s ∈ (⋃ c' ∈ C, φ' c' '' sphere 0 (r c')) → g' c s = 0 := by
    have hT := (chart' c).measurableSet_inter_preimage (C.measurableSet_biUnion fun c' _ =>
      (chart' c').measurableSet_image isClosed_sphere.measurableSet sphere_subset_closedBall)
    have h₀ := measure_mono_null (image_inter_preimage (φ' c) B _ ▸ inter_subset_right) hZ
    rw [(chart' c).measure_image hT inter_subset_left,
      lintegral_eq_zero_iff' ((chart' c).aemeasurable_ofReal inter_subset_left),
      Filter.EventuallyEq, ae_restrict_iff' hT] at h₀
    filter_upwards [h₀] with s hs hsB hsZ
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 (hs ⟨hsB, hsZ⟩)) ((chart' c).nonneg hsB)
  obtain ⟨M, hM⟩ := eventually_abs_le conv dens val c d
  refine tendsto_integral_filter_of_dominated_convergence (B.indicator fun _ => |M|)
    (e.mono fun n hn => hn.1.aestronglyMeasurable) ?_ ?_ ?_
  · filter_upwards [hM] with i hn
    refine .of_forall fun s => ?_
    by_cases hsA : s ∈ A i
    · rw [indicator_of_mem hsA, indicator_of_mem hsA.1]
      exact (hn s hsA.1).trans (le_abs_self M)
    · rw [indicator_of_notMem hsA, norm_zero]
      exact indicator_nonneg (fun _ _ => abs_nonneg M) s
  · exact (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  · filter_upwards [hg] with s hg
    by_cases hsB : s ∈ B
    · have hF : Tendsto (fun i => F i s) l (𝓝 (F' s)) :=
        (tendsto_mul_apply conv dens val d hsB).comp (tendsto_id.prodMk tendsto_const_nhds)
      by_cases h₁ : ∃ c' ∈ C, φ' c s ∈ φ' c' '' ball 0 (r c')
      · obtain ⟨c', hc', t, ht, hst⟩ := h₁
        rw [indicator_of_notMem fun h => h.2
          (mem_biUnion hc' ⟨t, ball_subset_closedBall ht, hst⟩)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_mem_image conv near d hsB ht hst.symm] with i hn
        exact (indicator_of_notMem (fun h => h.2 (mem_biUnion hc' hn)) _).symm
      by_cases h₂ : φ' c s ∈ U'
      · obtain ⟨c', hc', t, ht, hst⟩ := mem_iUnion₂.1 h₂
        have h₀ : F' s = 0 := by
          have := hg hsB (mem_biUnion hc' ⟨t, by_contra fun h => h₁
            ⟨c', hc', t, lt_of_le_of_ne ht h, hst⟩, hst⟩)
          simp only [F', this, zero_mul]
        rw [indicator_of_notMem fun h => h.2 h₂]
        rw [h₀] at hF
        exact squeeze_zero_norm (fun n => norm_indicator_le_norm_self _ _)
          (tendsto_zero_iff_norm_tendsto_zero.1 hF)
      · rw [indicator_of_mem (show s ∈ A' from ⟨hsB, h₂⟩)]
        refine hF.congr' ?_
        filter_upwards [(Finset.eventually_all C).2 fun c' hc' => eventually_notMem_image sep conv
          d hsB fun h => h₂ (mem_biUnion hc' h)] with i hn
        refine (indicator_of_mem (show s ∈ A i from ⟨hsB, fun h => ?_⟩) _).symm
        obtain ⟨c', hc', h⟩ := mem_iUnion₂.1 h
        exact hn c' hc' h
    · rw [indicator_of_notMem fun h => hsB h.1]
      exact tendsto_const_nhds.congr fun n => (indicator_of_notMem (fun h => hsB h.1) _).symm

include hi' disj

/-- The integrals over finitely many parts converge. -/
theorem tendsto_setIntegral_biUnion (C : Finset S') :
    Tendsto (fun i => ∫ x in ⋃ c ∈ C, ⋃ d, φ c d i '' closedBall 0 (r c), h i x ∂μ i) l
      (𝓝 (Nat.card D * ∫ x in ⋃ c ∈ C, φ' c '' closedBall 0 (r c), h' x ∂μ')) := by
  classical
  have := Fintype.ofFinite D
  have hm' (c : S') : MeasurableSet (φ' c '' closedBall 0 (r c)) :=
    (chart' c).measurableSet_image measurableSet_closedBall subset_rfl
  induction C using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert c C _ ih =>
    simp only [Finset.set_biUnion_insert]
    rw [setIntegral_union_eq hi' (hm' c) (C.measurableSet_biUnion fun c' _ => hm' c'), mul_add]
    have h1 := tendsto_finsetSum Finset.univ fun d _ =>
      tendsto_setIntegral_diff sep conv near hi hr chart chart' dens val c d C
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul] at h1
    refine (ih.add h1).congr' ?_
    filter_upwards [hi, eventually_all.2 (chart c), eventually_measurableSet chart C,
      eventually_all.2 fun d => eventually_all.2 fun d' => eventually_imp_distrib_left.2
        (disj c d d')] with i hi hc hC hd
    have h2 (d : D) : MeasurableSet (φ c d i '' closedBall 0 (r c)) :=
      (hc d).measurableSet_image measurableSet_closedBall subset_rfl
    rw [setIntegral_union_eq hi (.iUnion h2) hC, iUnion_sdiff, integral_iUnion_fintype
      (fun d => (h2 d).diff hC) (fun d d' hdd => (hd d d' hdd).mono sdiff_subset sdiff_subset)
        fun d => hi.integrableOn]

/-- The integrals converge if they are small outside finitely many parts. -/
theorem tendsto_integral_of_tail
    (tail : ∀ ε > 0, ∃ C : Finset S',
      (∀ᶠ i in l, ∫ x in (⋃ c ∈ C, ⋃ d, φ c d i '' closedBall 0 (r c))ᶜ, |h i x| ∂μ i ≤ ε) ∧
        ∫ x in (⋃ c ∈ C, φ' c '' closedBall 0 (r c))ᶜ, |h' x| ∂μ' ≤ ε) :
    Tendsto (fun i => ∫ x, h i x ∂μ i) l (𝓝 (Nat.card D * ∫ x, h' x ∂μ')) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set m := (Nat.card D : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨C, hC, hC'⟩ := tail (ε / (3 * (m + 1))) (by positivity)
  have h' := abs_integral_sub_setIntegral_le hi' (C.measurableSet_biUnion fun c' _ =>
    (chart' c').measurableSet_image measurableSet_closedBall subset_rfl) hC'
  have h1 : ε / (3 * (m + 1)) ≤ ε / 3 :=
    div_le_div_of_nonneg_left hε.le three_pos (by linarith)
  have h2 : m * (ε / (3 * (m + 1))) ≤ ε / 3 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) three_pos]
    nlinarith
  filter_upwards [hi, hC, eventually_measurableSet chart C, Metric.tendsto_nhds.1
    (tendsto_setIntegral_biUnion sep conv near hi hi' hr disj chart chart' dens val C) (ε / 3)
      (by positivity)] with i hi hn hn' hn''
  have h := abs_integral_sub_setIntegral_le hi hn' hn
  have h3 := mul_le_mul_of_nonneg_left h' hm
  rw [← abs_of_nonneg hm, ← abs_mul, abs_of_nonneg hm, mul_sub] at h3
  rw [Real.dist_eq] at hn'' ⊢
  rw [abs_lt] at hn'' ⊢
  rw [abs_le] at h h3
  constructor <;> linarith [h.1, h.2, h3.1, h3.2, hn''.1, hn''.2]

/-- **Integrals over spaces that converge in parametrisations.**  The filter `𝒩 c` describes the
points of the stages `S i` near the point `c` of the limit `S'`.  Near each `c` the limit is
parametrised by a ball, and the stages by one such ball for each element of `D`; the
parametrisations converge, and so do the densities.  Outside sets with small integrals the stages
are compact.  Then the integrals converge. -/
theorem tendsto_integral_of_charts
    (cover : ∃ C : Set S', C.Countable ∧ ∀ x, ∃ c ∈ C, x ∈ φ' c '' ball 0 (r c))
    (tail : ∀ ε : ℝ, 0 < ε → ∃ Q : ∀ i, Set (S i),
      (∀ᶠ i in l, ∫⁻ x in Q i, ‖h i x‖ₑ ∂μ i ≤ ENNReal.ofReal ε) ∧
        ∀ l' : Filter (Σ i, S i), l'.NeBot → Tendsto Sigma.fst l' l → (∀ᶠ x in l', x.2 ∉ Q x.1) →
          ∃ c, (l' ⊓ 𝒩 c).NeBot) :
    Tendsto (fun i => ∫ x, h i x ∂μ i) l (𝓝 (Nat.card D * ∫ x, h' x ∂μ')) := by
  classical
  refine tendsto_integral_of_tail sep conv near hi hi' hr disj chart chart' dens val
    fun ε hε => ?_
  obtain ⟨C, hC, hC'⟩ := cover
  obtain ⟨Q, hQ, hQ'⟩ := tail ε hε
  obtain ⟨F, hF, hFC⟩ : ∃ F : ℕ → Finset S', Monotone F ∧ ∀ c ∈ C, ∃ m, c ∈ F m := by
    obtain rfl | h0 := C.eq_empty_or_nonempty
    · exact ⟨fun _ => ∅, monotone_const, fun c hc => hc.elim⟩
    · obtain ⟨f, rfl⟩ := hC.exists_eq_range h0
      refine ⟨fun m => (Finset.range m).image f, fun m n hmn => Finset.image_subset_image
        (Finset.range_subset_range.2 hmn), ?_⟩
      rintro _ ⟨m, rfl⟩
      exact ⟨m + 1, Finset.mem_image_of_mem f (Finset.self_mem_range_succ m)⟩
  -- the parts of the stages
  obtain ⟨m, hm⟩ : ∃ m, ∀ᶠ i in l, (⋃ c ∈ F m, ⋃ d, φ c d i '' closedBall 0 (r c))ᶜ ⊆ Q i := by
    by_contra! hcon
    let A (m : ℕ) : Set (Σ i, S i) :=
      {x | x.2 ∉ (⋃ c ∈ F m, ⋃ d, φ c d x.1 '' closedBall 0 (r c)) ∧ x.2 ∉ Q x.1}
    have hA : Antitone A := fun m n hmn x hx =>
      ⟨fun h => hx.1 (biUnion_subset_biUnion_left (hF hmn) h), hx.2⟩
    have h1 : (⨅ m, comap Sigma.fst l ⊓ 𝓟 (A m)).NeBot := by
      refine iInf_neBot_of_directed' (directed_of_isDirected_le fun m n hmn =>
        inf_le_inf_left _ (principal_mono.2 (hA hmn))) fun m => ?_
      refine inf_principal_neBot_iff.2 fun V hV => ?_
      obtain ⟨V', hV', hVV⟩ := hV
      obtain ⟨i, hi, hi'⟩ := ((hcon m).and_eventually hV').exists
      obtain ⟨x, hx, hx'⟩ := not_subset.1 hi
      exact ⟨⟨i, x⟩, hVV hi', hx, hx'⟩
    obtain ⟨c, hc⟩ := hQ' _ h1 (tendsto_iff_comap.2 ((iInf_le _ 0).trans inf_le_left))
      (mem_iInf_of_mem 0 (mem_inf_of_right fun x hx => hx.2))
    obtain ⟨c', hc', t, ht, rfl⟩ := hC' c
    obtain ⟨m, hm⟩ := hFC c' hc'
    obtain ⟨x, h2, h3⟩ := hc.nonempty_of_mem (inter_mem_inf
      (mem_iInf_of_mem m (mem_inf_of_right (mem_principal_self (A m)))) (near c' t ht))
    exact h2.1 (mem_biUnion hm h3)
  -- the parts of the limit
  have hU (m : ℕ) : MeasurableSet (⋃ c ∈ F m, φ' c '' closedBall 0 (r c)) :=
    (F m).measurableSet_biUnion fun c _ =>
      (chart' c).measurableSet_image measurableSet_closedBall subset_rfl
  have h1 := tendsto_setIntegral_of_antitone (μ := μ') (f := fun x => |h' x|)
    (fun m => (hU m).compl) (fun m n hmn => compl_subset_compl.2
      (biUnion_subset_biUnion_left (hF hmn))) ⟨0, hi'.abs.integrableOn⟩
  have h2 : ⋂ m, (⋃ c ∈ F m, φ' c '' closedBall 0 (r c))ᶜ = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨c, hc, t, ht, rfl⟩ := hC' x
    obtain ⟨m, hm⟩ := hFC c hc
    exact mem_iInter.1 hx m (mem_biUnion hm ⟨t, ball_subset_closedBall ht, rfl⟩)
  rw [h2, setIntegral_empty] at h1
  obtain ⟨n, hn, hmn⟩ := ((h1.eventually_le_const hε).and (eventually_ge_atTop m)).exists
  refine ⟨F n, ?_, hn⟩
  filter_upwards [hi, hm, hQ] with i hi h3 h4
  refine (integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable.restrict).trans_le
    (ENNReal.toReal_le_of_le_ofReal hε.le ((lintegral_mono_set ?_).trans h4))
  exact (compl_subset_compl.2 (biUnion_subset_biUnion_left (hF hmn))).trans h3

end FurtherProofs.InstantonKnot
