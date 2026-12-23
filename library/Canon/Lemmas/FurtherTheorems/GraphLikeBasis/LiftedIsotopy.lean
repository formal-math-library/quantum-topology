/-
Isotopies of relative framed links in the image of an embedding lift to the embedded manifold.
-/
import Canon.Lemmas.Manifold.ImmersionComposite
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.OpenImageInterior
import Canon.Lemmas.Skein.Relative.Directed
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Lifted isotopies of relative framed links

Let `κ` be an embedding of a compact manifold `X` with boundary in a manifold `W` without boundary
of the same dimension.  An isotopy of relative framed links in the region `κ (X)` of `W` is the
image of an isotopy of relative framed links in `X`.

## Main results

* `FurtherTheorems.GraphLikeBasis.mem_interior_range_iff`: the points of `κ (X)` inside the region
  are the images of the interior points of `X`.
* `FurtherTheorems.GraphLikeBasis.relBandIsotopic_preimage`: isotopies of relative framed links lift.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {W : Type*} [TopologicalSpace W] [T2Space W] {E H : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H W] [IsManifold I ∞ W] [BoundarylessManifold I W] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X] [CompactSpace X]
  {κ : X → W}

/-- The interior points of an embedded manifold are those inside its image. -/
theorem mem_interior_range_iff (hκ : ContMDiff (𝓡∂ (2 + 1)) I ∞ κ) (hinj : Injective κ)
    (hbij : ∀ y, Bijective (mfderiv (𝓡∂ (2 + 1)) I κ y)) (y : X) :
    κ y ∈ interior (range κ) ↔ (𝓡∂ (2 + 1)).IsInteriorPoint y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [mem_interior_iff_mem_nhds]
  constructor
  · intro h
    have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I (κ y)) (κ y) := contMDiffAt_extChartAt
    refine Manifold.isInteriorPoint_of_nhds_le_map (J := 𝓘(ℝ, E)) (f := extChartAt I (κ y) ∘ κ)
      ((h1.comp y (hκ y)).of_le (by simp)) ?_ ?_
    · rw [mfderiv_comp y (h1.mdifferentiableAt (by simp)) (hκ.mdifferentiable (by simp) y)]
      exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (κ y))).bijective.comp (hbij y)
    · rw [← Filter.map_map, (hκ.continuous.isClosedEmbedding hinj).isInducing.map_nhds_of_mem y h,
        map_extChartAt_nhds, nhdsWithin_eq_nhds.2
          (range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint), comp_apply]
  · intro h
    rw [← (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) h
      (.of_forall fun z => hκ z) (hbij y)).map_nhds_eq']
    exact Filter.range_mem_map

omit [BoundarylessManifold I W] in
/-- Lifts of smooth families of rectangles through an embedding are smooth. -/
theorem contMDiffOn_lift (hκ : ContMDiff (𝓡∂ (2 + 1)) I ∞ κ) (hinj : Injective κ)
    (hbij : ∀ y, Bijective (mfderiv (𝓡∂ (2 + 1)) I κ y)) {F : ℝ × ℝ × ℝ → W} {G : ℝ × ℝ × ℝ → X}
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ F (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hG : ∀ q ∈ (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), κ (G q) = F q) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ G (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  have : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
  let ι : ℝ × Icc (0 : ℝ) 1 × Icc (-1 : ℝ) 1 → ℝ × ℝ × ℝ := fun p => (p.1, p.2.1, p.2.2)
  let π : ℝ × ℝ × ℝ → ℝ × Icc (0 : ℝ) 1 × Icc (-1 : ℝ) 1 := fun q =>
    (q.1, projIcc 0 1 zero_le_one q.2.1, projIcc (-1) 1 (by norm_num) q.2.2)
  have hι : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι :=
    contMDiff_fst.prodMk_space
      ((contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp contMDiff_snd)).prodMk_space
        (contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_snd)))
  have hιm : ∀ p, ι p ∈ (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun p =>
    ⟨mem_univ _, p.2.1.2, p.2.2.2⟩
  have h1 : κ ∘ (G ∘ ι) = F ∘ ι := funext fun p => hG _ (hιm p)
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡∂ 1))) I ∞ (κ ∘ (G ∘ ι)) :=
    h1 ▸ hF.comp_contMDiff hι hιm
  have h3 := Manifold.contMDiff_of_comp_immersion hκ (fun y => (hbij y).1)
    ((hκ.continuous.isClosedEmbedding hinj).isInducing.continuous_iff.2 h2.continuous) h2
  have hπ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡∂ 1))) ∞ π
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((contMDiffOn_projIcc.comp (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn
        fun q hq => hq.2.1).prodMk
      (contMDiffOn_projIcc.comp (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn
        fun q hq => hq.2.2))
  refine (h3.comp_contMDiffOn hπ).congr fun q hq => ?_
  simp only [comp_apply, ι, π, projIcc_of_mem _ hq.2.1, projIcc_of_mem _ hq.2.2]

variable [T2Space X] {k n m : ℕ} {ξ : Fin k → ℝ → X} {b : Fin n → ℝ × ℝ → W}
  {a : Fin m → ℝ × ℝ → W} {B : Fin n → ℝ × ℝ → X} {A : Fin m → ℝ × ℝ → X}

/-- Smooth lifts of the bands of a relative framed link in the image of an embedding are the bands
of a relative framed link in the embedded manifold. -/
theorem isRelLinkParam_lift (hκ : ContMDiff (𝓡∂ (2 + 1)) I ∞ κ) (hinj : Injective κ)
    (hbij : ∀ y, Bijective (mfderiv (𝓡∂ (2 + 1)) I κ y))
    (h : Skein.IsRelLinkParam I (range κ) (fun i t => κ (ξ i t)) b a)
    (hB : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (B i))
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (A j) (Icc 0 1 ×ˢ Icc (-1) 1))
    (hper : ∀ i s t, B i (s + 1, t) = B i (s, t)) {r : ℝ} (hr : 1 < r)
    (hb : ∀ i s t, |t| < r → κ (B i (s, t)) = b i (s, t))
    (ha : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, κ (A j p) = a j p) :
    Skein.IsRelLinkParam (𝓡∂ (2 + 1)) univ ξ B A := by
  obtain ⟨⟨-, -, hdb, hib, -⟩, hin, -, hda, hia, hab, hbd, hend, hall⟩ := h
  have hb' : ∀ i s t, |t| ≤ 1 → κ (B i (s, t)) = b i (s, t) := fun i s t ht =>
    hb i s t (ht.trans_lt hr)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      (s, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun s hs t ht => ⟨hs, ht⟩
  refine ⟨⟨hB, hper, fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_, fun i s t ht => ?_⟩,
    fun i s t _ => by simp, hA, fun j p hp => ?_, fun j j' p hp p' hp' h => ?_,
    fun i j s t ht p hp h => ?_, fun j p hp => ⟨mem_univ _, ?_⟩, fun j => ?_, fun i => ?_⟩
  · have h1 : κ ∘ B i =ᶠ[𝓝 (s, t)] b i := by
      filter_upwards [(isOpen_lt continuous_snd.abs continuous_const).mem_nhds
        (show |(s, t).2| < r from ht.trans_lt hr)] with p hp using hb i p.1 p.2 hp
    have h2 := hdb i s t ht
    rw [← h1.mfderiv_eq, mfderiv_comp (s, t) (hκ.mdifferentiable (by simp) _)
      ((hB i).mdifferentiable (by simp) _)] at h2
    exact Injective.of_comp h2
  · exact hib i j s t s' t' ht ht' (by rw [← hb' _ _ _ ht, ← hb' _ _ _ ht', h])
  · exact (mem_interior_range_iff hκ hinj hbij _).1 ((hb' i s t ht).symm ▸ hin i s t ht)
  · have h2 := hda j p hp
    rw [← mfderivWithin_congr (f₁ := κ ∘ A j) (fun q hq => ha j q hq) (ha j p hp),
      mfderiv_comp_mfderivWithin p (hκ.mdifferentiable (by simp) _)
        ((hA j).mdifferentiableOn (by simp) p hp) ((uniqueDiffOn_Icc_zero_one.prod
          (uniqueDiffOn_Icc (by norm_num))).uniqueMDiffOn p hp)] at h2
    exact Injective.of_comp h2
  · exact hia j j' p hp p' hp' (by rw [← ha j p hp, ← ha j' p' hp', h])
  · exact hab i j s t ht p hp (by rw [← hb' i s t ht, ← ha j p hp, h])
  · have h1 : κ (A j p) ∈ Skein.regionBoundary I (range κ) ↔ κ (A j p) ∉ interior (range κ) := by
      rw [Skein.regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty,
        union_empty, (hκ.continuous.isClosedEmbedding hinj).isClosed_range.frontier_eq]
      exact and_iff_right (mem_range_self _)
    rw [← (hbd j p hp).2, ← ha j p hp, h1, mem_interior_range_iff hκ hinj hbij,
      Skein.regionBoundary, frontier_univ, empty_union, univ_inter,
      ← ModelWithCorners.compl_interior]
    exact Iff.rfl
  · obtain ⟨i, i', h⟩ := hend j
    refine ⟨i, i', fun t ht => ⟨hinj ?_, hinj ?_⟩⟩
    · rw [ha j _ (hmem 0 (by simp) t ht)]
      exact (h t ht).1
    · rw [ha j _ (hmem 1 (by simp) t ht)]
      exact (h t ht).2
  · obtain ⟨j, h⟩ := hall i
    refine ⟨j, h.imp (fun h => hinj ?_) fun h => hinj ?_⟩
    · rw [ha j _ (hmem 0 (by simp) 0 (by simp))]
      exact h
    · rw [ha j _ (hmem 1 (by simp) 0 (by simp))]
      exact h

omit [TopologicalSpace W] [T2Space W] [TopologicalSpace X] in
/-- The set swept out by lifted bands is the preimage. -/
theorem preimage_bandSet_union_arcSet (hinj : Injective κ)
    (hb : ∀ i s t, |t| ≤ 1 → κ (B i (s, t)) = b i (s, t))
    (ha : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, κ (A j p) = a j p) :
    κ ⁻¹' (Skein.bandSet b ∪ Skein.arcSet a) = Skein.bandSet B ∪ Skein.arcSet A := by
  ext x
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨i, s, t, ht, h⟩
    exact ⟨i, s, t, ht, hinj ((hb i s t ht).trans h)⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, t, ht, (hb i s t ht).symm⟩
  · rintro ⟨j, s, t, hs, hs', ht, h⟩
    exact ⟨j, s, t, hs, hs', ht, hinj ((ha j (s, t) ⟨⟨hs, hs'⟩, abs_le.1 ht⟩).trans h)⟩
  · rintro ⟨j, s, t, hs, hs', ht, rfl⟩
    exact ⟨j, s, t, hs, hs', ht, (ha j (s, t) ⟨⟨hs, hs'⟩, abs_le.1 ht⟩).symm⟩

/-- **Isotopies of relative framed links lift.** -/
theorem relBandIsotopic_preimage (hκ : ContMDiff (𝓡∂ (2 + 1)) I ∞ κ) (hinj : Injective κ)
    (hbij : ∀ y, Bijective (mfderiv (𝓡∂ (2 + 1)) I κ y)) {L L' : Set W}
    (h : Skein.Directed.RelBandIsotopic I (range κ) (fun i t => κ (ξ i t)) L L') :
    Skein.Directed.RelBandIsotopic (𝓡∂ (2 + 1)) univ ξ (κ ⁻¹' L) (κ ⁻¹' L') := by
  obtain ⟨n, m, b, a, hb, ha, hp, rfl, rfl⟩ := h
  obtain ⟨δ, hδ, hδb⟩ : ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 + δ →
      b u i (s, t) ∈ range κ := by
    have hO : IsOpen {q : ℝ × ℝ × ℝ | ∀ i, b q.1 i q.2 ∈ interior (range κ)} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_interior.preimage (hb i).continuous
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.prod (isCompact_Icc.prod
      isCompact_Icc)).exists_cthickening_subset_open hO fun q
        (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) i =>
        (hp q.1 hq.1).2.1 i q.2.1 q.2.2 (abs_le.2 hq.2.2)
    refine ⟨δ, hδ, fun u hu i s t ht => ?_⟩
    obtain ⟨s', hs', h⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun s => b u i (s, t))
      (fun s => (hp u hu).1.2.1 i s t) one_pos s
    have hδ1 : 0 < 1 + δ := by linarith
    refine h ▸ interior_subset (hsub (Metric.mem_cthickening_of_dist_le (u, s', t)
      (u, s', t / (1 + δ)) δ _ ⟨hu, Ico_subset_Icc_self hs', abs_le.1 ?_⟩ ?_) i)
    · rwa [abs_div, abs_of_pos hδ1, div_le_one hδ1]
    · have h1 : t - t / (1 + δ) = t * δ / (1 + δ) := by field_simp; ring
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_le_iff, max_le_iff, Real.dist_eq,
        h1, abs_div, abs_mul, abs_of_pos hδ1, abs_of_pos hδ, div_le_iff₀ hδ1]
      exact ⟨hδ.le, hδ.le, by nlinarith⟩
  -- the time and the width run through smooth steps
  let f : ContDiffBump (0 : ℝ) := ⟨1 + δ / 2, 1 + δ, by linarith, by linarith⟩
  have hf1 : ∀ t, |t| < 1 + δ / 2 → f t * t = t := fun t ht => by
    rw [f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ht.le), one_mul]
  have hf2 : ∀ t, |f t * t| ≤ 1 + δ := fun t => by
    rw [abs_mul, abs_of_nonneg f.nonneg]
    rcases le_total |t| (1 + δ) with ht | ht
    · exact (mul_le_of_le_one_left (abs_nonneg t) f.le_one).trans ht
    · rw [f.zero_of_le_dist (by rwa [Real.dist_0_eq_abs]), zero_mul]
      linarith
  have hT : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  choose B hB using fun u i (p : ℝ × ℝ) =>
    hδb (Real.smoothTransition u) (hT u) i p.1 (f p.2 * p.2) (hf2 p.2)
  have hA : ∀ u j (p : ℝ × ℝ), ∃ x, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
      κ x = a (Real.smoothTransition u) j p := fun u j p => by
    by_cases hp' : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
    · obtain ⟨x, hx⟩ := ((hp _ (hT u)).2.2.2.2.2.2.1 j p hp').1
      exact ⟨x, fun _ => hx⟩
    · obtain ⟨x, hx⟩ := ((hp _ (hT u)).2.2.2.2.2.2.1 j (0, 0) (by simp)).1
      exact ⟨x, fun h => absurd h hp'⟩
  choose A hA using hA
  have hB' : ∀ u i s t, |t| < 1 + δ / 2 →
      κ (B u i (s, t)) = b (Real.smoothTransition u) i (s, t) := fun u i s t ht => by
    rw [hB, hf1 t ht]
  have hsB : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ fun q : ℝ × ℝ × ℝ => B q.1 i q.2 := by
    intro i
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (κ ∘ fun q : ℝ × ℝ × ℝ => B q.1 i q.2) := by
      rw [show (κ ∘ fun q : ℝ × ℝ × ℝ => B q.1 i q.2) = (fun q : ℝ × ℝ × ℝ => b q.1 i q.2) ∘
        fun q => (Real.smoothTransition q.1, q.2.1, f q.2.2 * q.2.2) from
          funext fun q => hB q.1 i q.2]
      exact (hb i).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        ((contDiff_fst.comp contDiff_snd).prodMk ((f.contDiff.mul contDiff_id).comp
          (contDiff_snd.comp contDiff_snd)))).contMDiff
    exact Manifold.contMDiff_of_comp_immersion hκ (fun y => (hbij y).1)
      ((hκ.continuous.isClosedEmbedding hinj).isInducing.continuous_iff.2 h1.continuous) h1
  have hsA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (fun q : ℝ × ℝ × ℝ => A q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) := fun j =>
    contMDiffOn_lift hκ hinj hbij ((ha j).comp ((Real.smoothTransition.contDiff.comp
      contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn fun q hq => ⟨mem_univ _, hq.2⟩)
      fun q hq => hA q.1 j q.2 hq.2
  refine ⟨n, m, B, A, hsB, hsA, fun u _ => isRelLinkParam_lift hκ hinj hbij (hp _ (hT u))
    (fun i => (hsB i).comp (contDiff_const.prodMk contDiff_id).contMDiff)
    (fun j => (hsA j).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      fun p hp => ⟨mem_univ _, hp⟩) (fun i s t => hinj ?_) (by linarith) (hB' u) (hA u), ?_, ?_⟩
  · rw [hB, hB]
    exact (hp _ (hT u)).1.2.1 i s _
  · refine preimage_bandSet_union_arcSet hinj (fun i s t ht => ?_) fun j p hp => ?_
    · rw [hB' 0 i s t (by linarith), Real.smoothTransition.zero]
    · rw [hA 0 j p hp, Real.smoothTransition.zero]
  · refine preimage_bandSet_union_arcSet hinj (fun i s t ht => ?_) fun j p hp => ?_
    · rw [hB' 1 i s t (by linarith), Real.smoothTransition.one]
    · rw [hA 1 j p hp, Real.smoothTransition.one]

end FurtherTheorems.GraphLikeBasis
