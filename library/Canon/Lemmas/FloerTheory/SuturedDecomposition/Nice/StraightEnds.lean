/-
Collars of a balanced diagram in which the edges of a region in normal position are straight.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.FirstStageData
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.StraightCollars
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.EndFunctionEdges
import Canon.Lemmas.Sutured.Decomposition.FirstStage.EdgeEnds

/-!
# Straight ends of a region in normal position

Near the sutures the edges of a region in normal position are graphs over the depth with
different end points, so there are collars, off the circles of the diagram, in which they are
lines of constant angle.  Between two lines the region is all or nothing, which gives the angles
at which it reaches the ends.

## Main results

* `FarFloer.Sutured.exists_straightEnds`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FarFloer.Sutured

/-- In collars in which the frontier of a closed region consists of lines of constant angle and
the region is the closure of its interior, the region is given by the angles inside. -/
theorem exists_insideAngles {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {ι : Type*} (K : Surface.EndCollars X ι) {R : Set X} (hR : IsClosed R)
    (hcl : closure (interior R) = R) (i : ι) (P : ℝ → Prop)
    (hP : ∀ z ∈ Surface.collarStrip, K.map i z ∈ frontier R ↔ P z.im) :
    ∃ I : Set ℝ, IsOpen I ∧ (∀ θ, θ + 2 * Real.pi ∈ I ↔ θ ∈ I) ∧
      (∀ θ, θ ∈ frontier I ↔ P θ) ∧ interior (closure I) = I ∧
      ∀ z ∈ Surface.collarStrip, K.map i z ∈ R ↔ z.im ∈ closure I := by
  set pt : ℝ → ℝ → ℂ := fun r θ => (r : ℂ) + (θ : ℂ) * Complex.I
  have hre : ∀ r θ, (pt r θ).re = r := fun r θ => by simp [pt]
  have him : ∀ r θ, (pt r θ).im = θ := fun r θ => by simp [pt]
  have hmem : ∀ θ, pt (1 / 2) θ ∈ Surface.collarStrip := fun θ => by
    show (pt (1 / 2) θ).re ∈ Ioo 0 1
    rw [hre]; norm_num
  have hpc : ∀ z : ℂ, pt z.re z.im = z := fun z => Complex.re_add_im z
  have hopen : ∀ U, IsOpen U → U ⊆ Surface.collarStrip → IsOpen (K.map i '' U) := by
    refine fun U hU hUs => isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨e, hze, -, hem, -⟩ := K.exists_chart i (hUs hz)
    refine mem_of_superset ((e.isOpen_image_source_inter hU).mem_nhds ⟨z, ⟨hze, hz⟩, ?_⟩) ?_
    · exact congrFun hem z
    · rw [hem]
      exact image_mono inter_subset_right
  set f : ℝ → X := fun θ => K.map i (pt (1 / 2) θ)
  have hf : Continuous f := (K.contMDiffOn i).continuousOn.comp_continuous (by fun_prop) hmem
  set I := f ⁻¹' interior R
  have hcont : ∀ θ, ContinuousOn (fun r => K.map i (pt r θ)) (Ioo 0 1) := fun θ =>
    (K.contMDiffOn i).continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun r hr => by
      show (pt r θ).re ∈ Ioo 0 1
      rwa [hre]
  -- off the lines membership does not depend on the depth
  have hvert : ∀ z ∈ Surface.collarStrip, ¬ P z.im →
      (K.map i z ∈ interior R ↔ z.im ∈ I) := by
    intro z hz hz'
    have hs : IsPreconnected ((fun r => K.map i (pt r z.im)) '' Ioo 0 1) :=
      isPreconnected_Ioo.image _ (hcont _)
    have hsub : (fun r => K.map i (pt r z.im)) '' Ioo 0 1 ⊆ interior R ∪ Rᶜ := by
      rintro _ ⟨r, hr, rfl⟩
      by_contra h
      simp only [mem_union, mem_compl_iff, not_or, not_not] at h
      refine hz' ?_
      have := (hP (pt r z.im) (by show (pt r z.im).re ∈ Ioo 0 1; rwa [hre])).1
        (by rw [hR.frontier_eq]; exact ⟨h.2, h.1⟩)
      rwa [him] at this
    have hz2 : K.map i z ∈ (fun r => K.map i (pt r z.im)) '' Ioo 0 1 :=
      ⟨z.re, hz, congrArg (K.map i) (hpc z)⟩
    have hh : f z.im ∈ (fun r => K.map i (pt r z.im)) '' Ioo 0 1 :=
      ⟨1 / 2, by norm_num, rfl⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 hs _ _ isOpen_interior hR.isOpen_compl hsub
      (by rw [disjoint_iff_inter_eq_empty.1 ((disjoint_compl_right (a := R)).mono_left
        interior_subset), inter_empty]) with h | h
    · exact iff_of_true (h hz2) (h hh)
    · exact iff_of_false (fun hc => h hz2 (interior_subset hc))
        fun hc => h hh (interior_subset hc)
  have hfr : ∀ θ, f θ ∈ frontier R ↔ P θ := fun θ => by
    rw [hP _ (hmem θ), him]
  -- the closure of the angles inside
  have hclI : closure I = f ⁻¹' R := by
    refine Subset.antisymm (closure_minimal (preimage_mono interior_subset) (hR.preimage hf))
      fun θ hθ => Metric.mem_closure_iff.2 fun ε hε => ?_
    set U := Surface.collarStrip ∩ Complex.im ⁻¹' Ioo (θ - ε) (θ + ε)
    have hθ' : f θ ∈ closure (interior R) := by rwa [hcl]
    obtain ⟨_, ⟨w, hw, rfl⟩, hwR⟩ := mem_closure_iff.1 hθ' _
      (hopen U (Surface.isOpen_collarStrip.inter (isOpen_Ioo.preimage Complex.continuous_im))
        inter_subset_left)
      ⟨pt (1 / 2) θ, ⟨hmem θ, by rw [mem_preimage, him]; constructor <;> linarith⟩,
        rfl⟩
    have hw' : ¬ P w.im := fun h => ((hP w hw.1).2 h).2 hwR
    refine ⟨w.im, (hvert w hw.1 hw').1 hwR, ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hw.2.2], by linarith [hw.2.1]⟩
  have hreg : ∀ z ∈ Surface.collarStrip, K.map i z ∈ R ↔ z.im ∈ closure I := by
    intro z hz
    rw [hclI]
    by_cases h : P z.im
    · exact iff_of_true (hR.frontier_subset ((hP z hz).2 h))
        (hR.frontier_subset ((hfr z.im).2 h))
    · have h1 : K.map i z ∉ frontier R := fun hc => h ((hP z hz).1 hc)
      have h2 : f z.im ∉ frontier R := fun hc => h ((hfr z.im).1 hc)
      rw [hR.frontier_eq] at h1 h2
      exact ⟨fun hc => (interior_subset (s := R)
          ((hvert z hz h).1 (by_contra fun hn => h1 ⟨hc, hn⟩)) : f z.im ∈ R),
        fun hc => interior_subset ((hvert z hz h).2 (by_contra fun hn => h2 ⟨hc, hn⟩))⟩
  refine ⟨I, isOpen_interior.preimage hf, fun θ => ?_, fun θ => ?_, ?_, hreg⟩
  · have : f (θ + 2 * Real.pi) = f θ := (K.eq_iff i i _ (hmem _) _ (hmem _)).2
      ⟨rfl, by rw [hre, hre], by rw [him, him, Circle.exp_add_two_pi]⟩
    show f (θ + 2 * Real.pi) ∈ interior R ↔ f θ ∈ interior R
    rw [this]
  · rw [frontier, hclI, (isOpen_interior.preimage hf).interior_eq, ← hfr θ, hR.frontier_eq]
    rfl
  · refine Subset.antisymm (fun θ hθ => ?_)
      (interior_maximal subset_closure (isOpen_interior.preimage hf))
    refine mem_interior.2 ⟨K.map i '' (Surface.collarStrip ∩ Complex.im ⁻¹' interior (closure I)),
      ?_, hopen _ (Surface.isOpen_collarStrip.inter
        (isOpen_interior.preimage Complex.continuous_im)) inter_subset_left, pt (1 / 2) θ,
      ⟨hmem θ, ?_⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact (hreg w hw.1).2 (interior_subset hw.2)
    · rw [mem_preimage, him]
      exact hθ

open _root_.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **Straight ends.**  A region in normal position has collars, off the circles of the diagram,
in which its edges are lines of constant angle.  At depth zero the collars run into the sutures. -/
theorem exists_straightEnds {D : BalancedDiagram γ} {C : _root_.Sutured.SurfaceCut D.Surface}
    {S : DecomposingSurface γ} (ha : D.IsAdaptedTo C S) :
    ∃ G : StraightEnds C (Fin γ.numAnnuli), Disjoint (G.collars.below 1)
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) ∧
      ∃ σ : Fin γ.numAnnuli → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ ∀ i (θ : ℝ),
        Tendsto (fun z => D.inclusion (G.collars.map i z))
          (𝓝[Surface.collarStrip] (θ * Complex.I))
          (𝓝 (γ.collar i (Circle.exp (σ i * θ), 0))) := by
  classical
  have : Nonempty D.Surface := C.nonempty_outside.to_type
  obtain ⟨G⟩ := D.exists_sutureGraph
  obtain ⟨K, σ, hσ, hK⟩ := G.exists_endCollars
  obtain ⟨eA, gA, εA, hεA, hinjA, hgA, hmemA⟩ :=
    ha.exists_edgeEnds G hσ hK (E := C.edgeA) (.inl rfl)
  obtain ⟨eB, gB, εB, hεB, hinjB, hgB, hmemB⟩ :=
    ha.exists_edgeEnds G hσ hK (E := C.edgeB) (.inr rfl)
  -- the end points of the two kinds differ
  have hAB : ∀ i, ∀ a ∈ eA i, ∀ b ∈ eB i, Circle.exp a ≠ Circle.exp b := by
    intro i a ha' b hb hab
    have hpt : G.point i (0, σ i * a) = G.point i (0, σ i * b) :=
      (G.point_eq_iff ⟨le_rfl, G.depth_pos.le⟩ ⟨le_rfl, G.depth_pos.le⟩).2 ⟨rfl, rfl, by
        rcases hσ i with h | h <;> simp [h, Circle.exp_neg, hab]⟩
    exact disjoint_left.1 ha.disjoint_closure_edgeA_edgeB (hgA i a ha').1 (hpt ▸ (hgB i b hb).1)
  have hdis : ∀ i, Disjoint (eB i) (eA i) := fun i =>
    Finset.disjoint_left.2 fun a hb ha' => hAB i a ha' a hb rfl
  have hinj : ∀ i, InjOn Circle.exp (↑(eB i ∪ eA i) : Set ℝ) := by
    intro i a ha' b hb hab
    rcases Finset.mem_union.1 ha' with h | h <;> rcases Finset.mem_union.1 hb with h' | h'
    · exact hinjB i h h' hab
    · exact absurd hab.symm (hAB i b h' a h)
    · exact absurd hab (hAB i a h b h')
    · exact hinjA i h h' hab
  -- collars in which both kinds are straight
  set g : Fin γ.numAnnuli → ℝ → ℝ → ℝ := fun i a => if a ∈ eA i then gA i a else gB i a
  have hgBe : ∀ i, ∀ a ∈ eB i, g i a = gB i a := fun i a h =>
    if_neg (Finset.disjoint_left.1 (hdis i) h)
  have hgAe : ∀ i, ∀ a ∈ eA i, g i a = gA i a := fun i a h => if_pos h
  have hminA : min εA εB ≤ εA := min_le_left _ _
  have hminB : min εA εB ≤ εB := min_le_right _ _
  have hL : IsCompact (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) :=
    (isCompact_iUnion fun k => isCompact_range
      (D.lower_isSmoothEmbedding k).isEmbedding.continuous).union
      (isCompact_iUnion fun k => isCompact_range
        (D.upper_isSmoothEmbedding k).isEmbedding.continuous)
  obtain ⟨K', T, hK'L, hT, hK'⟩ := exists_straight_endCollars K (ε := min εA εB)
    ⟨lt_min hεA.1 hεB.1, hminA.trans_lt hεA.2⟩ (fun i => eB i ∪ eA i) hinj g (fun i a ha' => by
      rcases Finset.mem_union.1 ha' with h | h
      · rw [hgBe i a h]
        exact ⟨(hgB i a h).2.1, (hgB i a h).2.2.1.mono (Icc_subset_Icc_right hminB),
          fun r hr => (hgB i a h).2.2.2 r ⟨hr.1, hr.2.trans_le hminB⟩⟩
      · rw [hgAe i a h]
        exact ⟨(hgA i a h).2.1, (hgA i a h).2.2.1.mono (Icc_subset_Icc_right hminA),
          fun r hr => (hgA i a h).2.2.2 r ⟨hr.1, hr.2.trans_le hminA⟩⟩) hL
  set line : Bool → Fin γ.numAnnuli → Finset ℝ := fun c i => bif c then eA i else eB i
  have hedge : ∀ c i, ∀ z ∈ Surface.collarStrip,
      K'.map i z ∈ edgeOf C c ↔ ∃ a ∈ line c i, Circle.exp z.im = Circle.exp a := by
    intro c i z hz
    obtain ⟨hw, he, hiff⟩ := hK' i z hz
    set w := T i z
    rw [he]
    cases c
    · refine (hmemB i w ⟨hw.1, hw.2.trans_le hminB⟩).trans (exists_congr fun a =>
        and_congr_right fun h => ?_)
      rw [← hgBe i a h]
      exact hiff a (Finset.mem_union_left _ h)
    · refine (hmemA i w ⟨hw.1, hw.2.trans_le hminA⟩).trans (exists_congr fun a =>
        and_congr_right fun h => ?_)
      rw [← hgAe i a h]
      exact hiff a (Finset.mem_union_right _ h)
  -- the angles inside
  choose I hIo hIp hIf hIr hIm using fun i => exists_insideAngles K' C.isClosed_region
    ha.closure_interior i (fun θ => ∃ c, ∃ a ∈ line c i, Circle.exp θ = Circle.exp a)
    (fun z hz => by
      rw [ha.frontier_eq]
      constructor
      · rintro (h | h)
        exacts [⟨true, (hedge true i z hz).1 h⟩, ⟨false, (hedge false i z hz).1 h⟩]
      · rintro ⟨c, h⟩
        have := (hedge c i z hz).2 h
        cases c
        exacts [Or.inr this, Or.inl this])
  have hE : ∀ c, edgeOf C c = C.edgeA ∨ edgeOf C c = C.edgeB := fun c => by
    cases c
    exacts [Or.inr rfl, Or.inl rfl]
  refine ⟨{
    collars := K'
    line := line
    injOn := fun i => by simpa [line] using hinj i
    disjoint_line := hdis
    inside := I
    isOpen_inside := hIo
    periodic_inside := hIp
    frontier_inside := hIf
    interior_closure_inside := hIr
    mem_edge := hedge
    mem_region := hIm
    regular := fun c p hp => ?_
    meets_below := fun c p hp a ha1 => ?_ }, hK'L, σ, hσ, fun i θ => ?_⟩
  · obtain ⟨O, φ, v, hO, hqO, hφ, hiff, hv, -, hpos⟩ :=
      ha.edge_smooth _ (hE c) _ (subset_closure (mem_image_of_mem _ hp))
    refine ⟨D.inclusion ⁻¹' O, φ ∘ D.inclusion, hO.preimage D.isEmbedding.continuous, hqO,
      hφ.comp D.contMDiff.contMDiffOn fun _ h => h, fun h0 => ?_, fun q hq => hiff q hq⟩
    obtain ⟨b, hb⟩ := D.exists_mfderiv_inclusion_eq hv
    have h := mfderiv_comp_apply p ((hφ.contMDiffAt (hO.mem_nhds hqO)).mdifferentiableAt (by simp))
      ((D.contMDiff p).mdifferentiableAt (by simp)) b
    rw [h0, hb] at h
    exact (ne_of_gt hpos) h.symm
  · by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hQ : connectedComponentIn (edgeOf C c) p ⊆ (K'.below a)ᶜ := fun q hq hqa =>
      (hne.subset ⟨hq, hqa⟩).elim
    obtain ⟨q, hq, hqb⟩ := ha.edge_reaches _ (hE c) p hp
    have hc := ((K'.isCompact_compl a ha1).image D.isEmbedding.continuous).isClosed
    obtain ⟨x, -, rfl⟩ := closure_minimal (image_mono hQ) hc hq
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (D.range_inclusion.subset ⟨x, rfl⟩).1 hqb
  · have hpt : Tendsto (fun z => (G.depth * (T i z).re, σ i * (T i z).im))
        (𝓝[Surface.collarStrip] (θ * Complex.I))
        (𝓝[Icc 0 G.depth ×ˢ univ] ((0 : ℝ), σ i * θ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (Continuous.tendsto (f := fun w : ℂ => (G.depth * w.re, σ i * w.im))
          (by fun_prop) (θ * Complex.I)).comp (hT i θ)
        simpa [comp_def] using h
      · filter_upwards [self_mem_nhdsWithin] with z hz
        obtain ⟨hw, -, -⟩ := hK' i z hz
        have h1 : (T i z).re ≤ 1 := hw.2.le.trans (hminA.trans hεA.2.le)
        exact ⟨⟨mul_nonneg G.depth_pos.le hw.1.le, mul_le_of_le_one_right G.depth_pos.le h1⟩,
          mem_univ _⟩
    rw [← G.point_zero]
    refine ((G.continuousOn_point i (0, σ i * θ) ⟨⟨le_rfl, G.depth_pos.le⟩,
      mem_univ _⟩).tendsto.comp hpt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨hw, he, -⟩ := hK' i z hz
    show G.point i (G.depth * (T i z).re, σ i * (T i z).im) = D.inclusion (K'.map i z)
    rw [he, hK i _ ⟨hw.1, hw.2.trans_le (hminA.trans hεA.2.le)⟩]

end FarFloer.Sutured

end
