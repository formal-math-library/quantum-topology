/-
Families over the triangle that converge on compact sets and at the vertices converge uniformly.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.UniformCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSections

/-!
# Uniform convergence of families over the triangle

Families over the triangle that converge with all derivatives on compact sets, and converge
towards each vertex, converge uniformly over the punctured triangle.  Families that are paths in
the ends do so when these paths converge.

## Main results

* `FurtherTheory.FloerNaturality.comeTogether_of_vertices`: uniform convergence from that on
  compact sets and at the vertices.
* `FurtherTheory.FloerNaturality.comeTogether_of_ends`: uniform convergence for paths in the ends.
* `FurtherTheory.FloerNaturality.exists_compact_values`: a family that is paths in the ends takes
  its values on a compact set.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FloerAnalysis
open HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis.FamilySpace (familyCoefficients familyDomain)

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- Functions that converge with one derivative on a compact set of a product are eventually close
there, with their derivatives along the second factor. -/
theorem eventually_slice_close_prod {A E B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B] {ι : Type*}
    {l : Filter ι} {S : Set A} {O : Set E} (hS : UniqueDiffOn ℝ S) (hO : IsOpen O)
    {g : ι → A × E → B} {g₀ : A × E → B} (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (S ×ˢ O))
    (hg₀ : ContDiffOn ℝ ∞ g₀ (S ×ˢ O)) {K : Set (A × E)} (hKS : K ⊆ S ×ˢ O)
    (hconv : ∀ k : ℕ, TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ k (g i) (S ×ˢ O))
      (iteratedFDerivWithin ℝ k g₀ (S ×ˢ O)) l K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ q ∈ K, ‖g i q - g₀ q‖ ≤ ε ∧
      ‖fderiv ℝ (fun v => g i (q.1, v)) q.2 - fderiv ℝ (fun v => g₀ (q.1, v)) q.2‖ ≤ ε := by
  have hslice : ∀ h : A × E → B, ContDiffOn ℝ ∞ h (S ×ˢ O) → ∀ q ∈ S ×ˢ O,
      fderiv ℝ (fun v => h (q.1, v)) q.2 =
        (fderivWithin ℝ h (S ×ˢ O) q).comp (ContinuousLinearMap.inr ℝ A E) := fun h hh q hq =>
    ((((hh.differentiableOn (by simp)) _ hq).hasFDerivWithinAt.comp q.2
      ((hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2).hasFDerivWithinAt (s := O))
      (show MapsTo (Prod.mk q.1) O (S ×ˢ O) from fun _ hv => ⟨hq.1, hv⟩)).hasFDerivAt
        (hO.mem_nhds hq.2)).fderiv
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hconv 0) ε hε,
    Metric.tendstoUniformlyOn_iff.1 (hconv 1) ε hε] with i h0 h1 q hq
  constructor
  · refine le_trans (le_of_eq ?_) (h0 q hq).le
    rw [dist_comm, dist_eq_norm, iteratedFDerivWithin_zero_eq_comp,
      iteratedFDerivWithin_zero_eq_comp,
      Function.comp_apply, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]
  · rw [hslice _ (hg i) q (hKS hq), hslice _ hg₀ q (hKS hq), ← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inr_le_one ℝ _ _)).trans ?_)
    rw [norm_fderivWithin_sub_eq_dist (hS.prod hO.uniqueDiffOn q (hKS hq)), dist_comm]
    exact (h1 q hq).le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {ι : Type*} {f : Filter ι} {F : ι → EndomorphismFamily 𝓘(ℝ, E) X}
  {F₀ : EndomorphismFamily 𝓘(ℝ, E) X}

/-- **Uniform convergence.**  Families over the triangle that converge on compact sets, and
towards each vertex with one derivative in the point of the manifold, converge uniformly over the
punctured triangle. -/
theorem comeTogether_of_vertices
    (hs : ∀ i x₀, ContDiffOn ℝ ∞ (familyCoefficients (F i) x₀) (familyDomain E x₀))
    (hs₀ : ∀ x₀, ContDiffOn ℝ ∞ (familyCoefficients F₀ x₀) (familyDomain E x₀))
    (ht : Tendsto F f (𝓝 F₀))
    (hv : ∀ v ∈ ({-Complex.I, -1, Complex.I} : Set ℂ),
      ComeTogether (f ×ˢ 𝓝[puncturedTriangle] v) (fun k => F k.1 k.2) fun k => F₀ k.2) :
    ComeTogether (f ×ˢ 𝓟 puncturedTriangle) (fun k => F k.1 k.2) fun k => F₀ k.2 := by
  intro x₀ C hC hCt ε hε
  choose pa hpa pb hpb hclose using fun v : ({-Complex.I, -1, Complex.I} : Set ℂ) =>
    eventually_prod_iff.1 (hv v v.2 x₀ C hC hCt ε hε)
  choose U hUo hvU hU using fun v => mem_nhdsWithin.1 (hpb v)
  set L : Set ℂ := closedBall 0 1 \ ⋃ v, U v
  have hL : IsCompact L := (isCompact_closedBall _ _).diff (isOpen_iUnion hUo)
  have hLs : L ⊆ puncturedTriangle := fun z hz =>
    ⟨hz.1, fun hzv => hz.2 (mem_iUnion.2 ⟨⟨z, hzv⟩, hvU _⟩)⟩
  refine eventually_prod_principal_iff.2 ?_
  filter_upwards [eventually_all.2 hpa, eventually_slice_close_prod
    FamilySpace.uniqueDiffOn_puncturedTriangle (isOpen_extChartAt_target x₀) (fun i => hs i x₀)
    (hs₀ x₀) (prod_mono hLs hCt)
    (fun k => FamilySpace.tendsto_nhds_iff.1 ht x₀ k _ (hL.prod hC) (prod_mono hLs hCt)) hε]
    with i hi hcore z hz y hy
  by_cases hzU : z ∈ ⋃ v, U v
  · obtain ⟨v, hzv⟩ := mem_iUnion.1 hzU
    exact hclose v (hi v) (hU v ⟨hzv, hz⟩) y hy
  · exact hcore (z, y) ⟨⟨hz.1, hzU⟩, hy⟩

/-- Families that near a vertex are the values of paths at one coordinate converge there when the
paths do. -/
theorem comeTogether_of_path {P : ι → EndomorphismPath 𝓘(ℝ, E) X} {P₀ : EndomorphismPath 𝓘(ℝ, E) X}
    (hP : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (P i) x₀) (PathSpace.chartDomain E x₀))
    (hP₀ : ∀ x₀, ContDiffOn ℝ ∞ (coefficients P₀ x₀) (PathSpace.chartDomain E x₀))
    (ht : Tendsto P f (𝓝 P₀)) {v : ℂ} {σ : ℂ → ℝ}
    (hF : ∀ᶠ z in 𝓝[puncturedTriangle] v,
      σ z ∈ Icc (0 : ℝ) 1 ∧ F₀ z = P₀ (σ z) ∧ ∀ i, F i z = P i (σ z)) :
    ComeTogether (f ×ˢ 𝓝[puncturedTriangle] v) (fun k => F k.1 k.2) fun k => F₀ k.2 := by
  intro x₀ C hC hCt ε hε
  have hsub : Icc (0 : ℝ) 1 ×ˢ C ⊆ PathSpace.chartDomain E x₀ := prod_mono subset_rfl hCt
  refine eventually_prod_iff.2 ⟨_, eventually_slice_close_prod (uniqueDiffOn_Icc zero_lt_one)
    (isOpen_extChartAt_target x₀) (fun i => hP i x₀) (hP₀ x₀) hsub
    (fun k => PathSpace.tendsto_nhds_iff.1 ht x₀ k _ (isCompact_Icc.prod hC) hsub) hε, _, hF,
    fun {i} hi {z} ⟨hσ, h₀, hi'⟩ y hy => ?_⟩
  have h := hi (σ z, y) ⟨hσ, hy⟩
  simp only [h₀, hi' i]
  exact h

/-- The strip coordinate of a point of the punctured triangle lies in `[0, 1]`. -/
theorem stripCoordinate_mem_Icc_of_mem {z : ℂ} (hz : z ∈ puncturedTriangle) :
    stripCoordinate z ∈ Icc (0 : ℝ) 1 :=
  stripCoordinate_mem_Icc_of_norm_le (mem_closedBall_zero_iff.1 hz.1) (fun h => hz.2 (Or.inl h))
    fun h => hz.2 (Or.inr (Or.inr h))

/-- The strip coordinate at the vertex `-1` of a point of its end lies in `[0, 1]`. -/
theorem stripCoordinate_I_mul_mem_Icc {z : ℂ} (hz : z ∈ puncturedTriangle) {T : ℝ}
    (hzT : Complex.I * z ∈ incomingEnd T) : stripCoordinate (Complex.I * z) ∈ Icc (0 : ℝ) 1 := by
  refine stripCoordinate_mem_Icc_of_norm_le (by simpa using hz.1)
    (fun h => hz.2 (Or.inr (Or.inl (mul_left_cancel₀ Complex.I_ne_zero (by simpa using h)))))
    fun h => ?_
  rw [h, incomingEnd, mem_ofPred_eq, Complex.I_mul_I, add_neg_cancel, norm_zero] at hzT
  exact absurd hzT (by positivity : (0 : ℝ) ≤ _).not_gt

/-- **Uniform convergence of families that are paths in the ends**, when they converge on compact
sets and the paths converge. -/
theorem comeTogether_of_ends {T : ℝ} {P : ι → Fin 3 → EndomorphismPath 𝓘(ℝ, E) X}
    {P₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, E) X}
    (hP : ∀ i k x₀, ContDiffOn ℝ ∞ (coefficients (P i k) x₀) (PathSpace.chartDomain E x₀))
    (hP₀ : ∀ k x₀, ContDiffOn ℝ ∞ (coefficients (P₀ k) x₀) (PathSpace.chartDomain E x₀))
    (hPt : ∀ k, Tendsto (fun i => P i k) f (𝓝 (P₀ k)))
    (hs : ∀ i x₀, ContDiffOn ℝ ∞ (familyCoefficients (F i) x₀) (familyDomain E x₀))
    (hs₀ : ∀ x₀, ContDiffOn ℝ ∞ (familyCoefficients F₀ x₀) (familyDomain E x₀))
    (ht : Tendsto F f (𝓝 F₀))
    (hF : ∀ i, ∀ z ∈ puncturedTriangle, (z ∈ incomingEnd T → F i z = P i 0 (stripCoordinate z)) ∧
      (Complex.I * z ∈ incomingEnd T → F i z = P i 1 (stripCoordinate (Complex.I * z))) ∧
      (z ∈ outgoingEnd T → F i z = P i 2 (stripCoordinate z)))
    (hF₀ : ∀ z ∈ puncturedTriangle, (z ∈ incomingEnd T → F₀ z = P₀ 0 (stripCoordinate z)) ∧
      (Complex.I * z ∈ incomingEnd T → F₀ z = P₀ 1 (stripCoordinate (Complex.I * z))) ∧
      (z ∈ outgoingEnd T → F₀ z = P₀ 2 (stripCoordinate z))) :
    ComeTogether (f ×ˢ 𝓟 puncturedTriangle) (fun k => F k.1 k.2) fun k => F₀ k.2 := by
  have h1 : -Complex.I ∈ incomingEnd T := by
    show _ * ‖_‖ < ‖_‖
    norm_num [mul_neg, Complex.I_mul_I]
  have h3 : Complex.I ∈ outgoingEnd T := by
    show _ * ‖_‖ < ‖_‖
    norm_num [Complex.I_mul_I]
  refine comeTogether_of_vertices hs hs₀ ht fun v hv => ?_
  rcases hv with rfl | rfl | rfl
  · refine comeTogether_of_path (fun i => hP i 0) (hP₀ 0) (hPt 0) (σ := stripCoordinate) ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_incomingEnd T).mem_nhds h1)] with z hz hzT
    exact ⟨stripCoordinate_mem_Icc_of_mem hz, (hF₀ z hz).1 hzT, fun i => (hF i z hz).1 hzT⟩
  · refine comeTogether_of_path (fun i => hP i 1) (hP₀ 1) (hPt 1)
      (σ := fun z => stripCoordinate (Complex.I * z)) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (((isOpen_incomingEnd T).preimage (continuous_const_mul Complex.I)).mem_nhds
        (show Complex.I * -1 ∈ incomingEnd T by simpa using h1))] with z hz hzT
    exact ⟨stripCoordinate_I_mul_mem_Icc hz hzT, (hF₀ z hz).2.1 hzT, fun i => (hF i z hz).2.1 hzT⟩
  · refine comeTogether_of_path (fun i => hP i 2) (hP₀ 2) (hPt 2) (σ := stripCoordinate) ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_outgoingEnd T).mem_nhds h3)] with z hz hzT
    exact ⟨stripCoordinate_mem_Icc_of_mem hz, (hF₀ z hz).2.2 hzT, fun i => (hF i z hz).2.2 hzT⟩

/-- A family over the triangle that is paths in the ends takes all its values on a compact set. -/
theorem exists_compact_values {T : ℝ} {P : Fin 3 → EndomorphismPath 𝓘(ℝ, E) X}
    (hF : ∀ z ∈ puncturedTriangle, (z ∈ incomingEnd T → F₀ z = P 0 (stripCoordinate z)) ∧
      (Complex.I * z ∈ incomingEnd T → F₀ z = P 1 (stripCoordinate (Complex.I * z))) ∧
      (z ∈ outgoingEnd T → F₀ z = P 2 (stripCoordinate z))) :
    ∃ C ⊆ puncturedTriangle, IsCompact C ∧ ∀ z ∈ puncturedTriangle, ∃ z' ∈ C, F₀ z = F₀ z' := by
  set L := |T| + 1
  have hL : 0 < L := by positivity
  have hTL : T < L := (le_abs_self T).trans_lt (lt_add_one _)
  -- arcs across the three ends
  have hre : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ t : ℝ, ((s : ℂ) + t * Complex.I).re ∈ Icc (0 : ℝ) 1 :=
    fun hs t => by simpa using hs
  have hmem : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ t ≠ (0 : ℝ),
      trianglePoint (s, t) ∈ puncturedTriangle := fun hs t ht =>
    trianglePoint_mem ⟨⟨hs, trivial⟩, fun e => ht (congrArg Prod.snd e)⟩
  have hsc : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ t : ℝ, stripCoordinate (trianglePoint (s, t)) = s :=
    fun hs t => by
      simpa [discChart, trianglePoint] using
        stripCoordinate_inv_mul_discChart (r := 1) norm_one (hre hs t)
  have hin : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ {T' : ℝ}, T' < L →
      trianglePoint (s, -L) ∈ incomingEnd T' := fun hs T' hT =>
    stripMap_mem_incomingEnd (hre hs _) (by simpa using hT)
  have hout : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → trianglePoint (s, L) ∈ outgoingEnd T := fun hs =>
    stripMap_mem_outgoingEnd (hre hs _) (by simpa using hTL)
  have harc : ∀ s ∈ Icc (0 : ℝ) 1, -Complex.I * trianglePoint (s, -L) ∈ puncturedTriangle := by
    intro s hs
    have hm := hmem hs _ (neg_ne_zero.2 hL.ne')
    have hi := hin hs hL
    generalize trianglePoint (s, -L) = m at hm hi
    refine ⟨by simpa using hm.1, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun e => ?_, fun e => hm.2 (Or.inl ?_), fun e => hm.2 (Or.inr (Or.inl ?_))⟩
    · obtain rfl : m = 1 := by linear_combination Complex.I * e + (m - 1) * Complex.I_mul_I
      simp [incomingEnd, Complex.norm_def, Complex.normSq_apply] at hi
    · linear_combination Complex.I * e + m * Complex.I_mul_I
    · linear_combination Complex.I * e + (m + 1) * Complex.I_mul_I
  have hc : ∀ t : ℝ, ContinuousOn (fun s : ℝ => trianglePoint (s, t)) (Icc 0 1) := fun t =>
    contDiffOn_trianglePoint.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs => ⟨hs, trivial⟩
  refine ⟨(closedBall 0 1 \ (incomingEnd T ∪ (Complex.I * ·) ⁻¹' incomingEnd T ∪ outgoingEnd T)) ∪
      ((fun s : ℝ => trianglePoint (s, -L)) '' Icc 0 1 ∪
        ((fun s : ℝ => -Complex.I * trianglePoint (s, -L)) '' Icc 0 1 ∪
          (fun s : ℝ => trianglePoint (s, L)) '' Icc 0 1)),
    union_subset (sdiff_ends_subset T) (union_subset
      (image_subset_iff.2 fun s hs => hmem hs _ (neg_ne_zero.2 hL.ne')) (union_subset
        (image_subset_iff.2 harc) (image_subset_iff.2 fun s hs => hmem hs _ hL.ne'))),
    (isCompact_sdiff_ends T).union ((isCompact_Icc.image_of_continuousOn (hc _)).union
      ((isCompact_Icc.image_of_continuousOn (continuousOn_const.mul (hc _))).union
        (isCompact_Icc.image_of_continuousOn (hc _)))), fun z hz => ?_⟩
  by_cases h₁ : z ∈ incomingEnd T
  · have hσ := stripCoordinate_mem_Icc_of_mem hz
    refine ⟨_, Or.inr (Or.inl (mem_image_of_mem _ hσ)), ?_⟩
    rw [(hF _ hz).1 h₁, (hF _ (hmem hσ _ (neg_ne_zero.2 hL.ne'))).1 (hin hσ hTL), hsc hσ]
  by_cases h₂ : Complex.I * z ∈ incomingEnd T
  · have hσ := stripCoordinate_I_mul_mem_Icc hz h₂
    have hrot : ∀ m : ℂ, Complex.I * (-Complex.I * m) = m := fun m => by
      linear_combination -m * Complex.I_mul_I
    refine ⟨_, Or.inr (Or.inr (Or.inl (mem_image_of_mem _ hσ))), ?_⟩
    rw [(hF _ hz).2.1 h₂, (hF _ (harc _ hσ)).2.1 ((hrot _).symm ▸ hin hσ hTL), hrot, hsc hσ]
  by_cases h₃ : z ∈ outgoingEnd T
  · have hσ := stripCoordinate_mem_Icc_of_mem hz
    refine ⟨_, Or.inr (Or.inr (Or.inr (mem_image_of_mem _ hσ))), ?_⟩
    rw [(hF _ hz).2.2 h₃, (hF _ (hmem hσ _ hL.ne')).2.2 (hout hσ), hsc hσ]
  · exact ⟨z, Or.inl ⟨hz.1, by simp [h₁, h₂, h₃]⟩, rfl⟩

end FurtherTheory.FloerNaturality
