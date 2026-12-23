/-
The strands of the lower circles across a thin strip about the longitude of a frame.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.SURG.TriangleFrame
import Canon.Lemmas.FloerAnalysis.SURG.TriangleStrands

/-!
# Strands across the longitude

The lower circles of a surgery frame cross the longitude `v = 0` transversally, so a period of it
has finitely many crossings, and in a thin enough strip about it the circles consist of one strand
through each crossing, translated by the integers.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.finite_longitude_crossings`: the crossings are finite.
* `FloerAnalysis.Surgery.TriangleFrame.exists_longitude_strands`: the strands.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  (F : TriangleFrame S t)

/-- Next to each crossing with the longitude the lower circles are one strand. -/
theorem exists_isStrand_longitude {u : ℝ} (hu : F.torus (u, 0) ∈ circleSet F.lower) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ k, ∃ σ : ℝ → ℝ, ∃ η r Ls : ℝ, η ≤ δ ∧ r ≤ δ ∧ IsStrand F.torus F.lower k u η r Ls σ := by
  obtain ⟨k, z, hz⟩ := mem_iUnion.1 hu
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  have hR := F.radius_pos
  have hR2 := F.radius_lt
  have hcross : ∀ x : ℝ × ℝ, |x.2| ≤ F.radius / 2 → x ∈ cross F.radius := fun x hx =>
    mem_cross.2 (Or.inr ⟨0, by simpa using hx.trans_lt (half_lt_self hR)⟩)
  refine ⟨k, exists_isStrand_periodic (half_pos hR)
    (fun x m => by simpa using F.torus_periodic x m 0)
    (fun x hx => F.torus_isLocalDiffeomorphAt x (hcross x hx)) (fun x y hx hy he => ?_)
    (Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint) hz
    (F.lower_transverse_longitude k θ u hz) hδ⟩
  obtain ⟨hm, n, hn⟩ := F.torus_injective x (hcross x hx) y (hcross y hy) he
  have h1 := abs_le.1 hx
  have h2 := abs_le.1 hy
  have h3 : |(n : ℝ)| < 1 := by
    rw [← hn, abs_lt]
    constructor <;> linarith
  rw [Int.abs_lt_one_iff.1 (by exact_mod_cast h3 : |n| < 1), Int.cast_zero, sub_eq_zero] at hn
  exact ⟨hn, hm⟩

omit [RiemannSurface S] in
/-- The first coordinate of the torus may be reduced to a period. -/
theorem torus_fract (a b : ℝ) : F.torus (Int.fract a, b) = F.torus (a, b) := by
  have h := F.torus_periodic (Int.fract a, b) ⌊a⌋ 0
  simp only [Int.fract_add_floor, Int.cast_zero, add_zero] at h
  exact h.symm

/-- A period of the longitude crosses the lower circles in finitely many points. -/
theorem finite_longitude_crossings :
    {u ∈ Icc (0 : ℝ) 1 | F.torus (u, 0) ∈ circleSet F.lower}.Finite := by
  have h : ∀ a ∈ Icc (0 : ℝ) 1, ∃ U ∈ 𝓝 a,
      ∀ v ∈ U, F.torus (v, 0) ∈ circleSet F.lower → v = a := by
    intro a _
    by_cases ha : F.torus (a, 0) ∈ circleSet F.lower
    · obtain ⟨k, σ, η, r, Ls, -, -, hσ⟩ := F.exists_isStrand_longitude ha one_pos
      refine ⟨_, Metric.ball_mem_nhds a hσ.width_pos, fun v hv hv' => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at hv
      exact (hσ.only (v, 0) hv (by simpa using hσ.height_pos) hv').trans hσ.zero
    · have hcl : IsClosed (circleSet F.lower) :=
        isClosed_iUnion_of_finite fun k =>
          (isCompact_range (F.lower_isSmoothEmbedding k).isEmbedding.continuous).isClosed
      have hc : ContinuousAt (fun v : ℝ => F.torus (v, 0)) a :=
        ContinuousAt.comp (g := F.torus) (f := fun v : ℝ => (v, (0 : ℝ)))
          (F.torus_isLocalDiffeomorphAt (a, 0) (F.longitude_mem_cross a)).contMDiffAt.continuousAt
          (continuousAt_id.prodMk continuousAt_const)
      exact ⟨_, hc.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds ha),
        fun v hv hv' => absurd hv' hv⟩
  choose! U hU hone using h
  obtain ⟨s, hs, hcover⟩ := isCompact_Icc.elim_nhds_subcover U hU
  refine s.finite_toSet.subset fun v hv => ?_
  obtain ⟨a, ha, hva⟩ := mem_iUnion₂.1 (hcover hv.1)
  rw [hone a (hs a ha) v hva hv.2]
  exact ha

/-- **The strands across the longitude.**  In every thin enough strip about the longitude the
lower circles consist of finitely many strands over the heights and their translates by integers,
and the slopes are bounded independently of the strip. -/
theorem exists_longitude_strands :
    ∃ W₀, 0 < W₀ ∧ W₀ < F.radius / 4 ∧ ∃ (L : ℝ) (m : ℕ) (circ : Fin m → Fin (t + 1))
      (gam : Fin m → ℝ → ℝ), 0 ≤ L ∧ ∀ W, 0 < W → W ≤ W₀ →
        (∀ p, ∃ η, IsStrand F.torus F.lower (circ p) (gam p 0) η W L (gam p)) ∧
        ∀ x : ℝ × ℝ, |x.2| < W → F.torus x ∈ circleSet F.lower →
          ∃! p, ∃ j : ℤ, x.1 = gam p x.2 + j := by
  have hR := F.radius_pos
  set C : Set ℝ := {u ∈ Ico (0 : ℝ) 1 | F.torus (u, 0) ∈ circleSet F.lower} with hC
  have hCfin : C.Finite :=
    F.finite_longitude_crossings.subset fun u hu => ⟨Ico_subset_Icc_self hu.1, hu.2⟩
  -- a width below half the distance between crossings modulo the period
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      2 * δ < |u - v - round (u - v)| := by
    refine hCfin.eventually_all.2 fun u hu => hCfin.eventually_all.2 fun v hv =>
      eventually_imp_distrib_left.2 fun hne => ?_
    have hpos : 0 < |u - v - round (u - v)| := abs_pos.2 fun h => hne <| by
      have h1 : |((round (u - v) : ℤ) : ℝ)| < 1 := by
        rw [← sub_eq_zero.1 h, abs_lt]
        constructor <;> linarith [hu.1.1, hu.1.2, hv.1.1, hv.1.2]
      rw [Int.abs_lt_one_iff.1 (by exact_mod_cast h1 : |round (u - v)| < 1), Int.cast_zero,
        sub_zero, sub_eq_zero] at h
      exact h
    filter_upwards [Ioo_mem_nhdsGT (half_pos hpos)] with δ hδ
    linarith [hδ.2]
  obtain ⟨δ, hsep, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  choose k σ η r Ls hη _ hσ using fun u : C => F.exists_isStrand_longitude u.2.2 hδ
  -- in a thin strip the circles are next to the crossings
  have hnear : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ a ∈ Icc (0 : ℝ) 1,
      F.torus (a, w) ∈ circleSet F.lower → ∃ (u : C) (j : ℤ), |a - j - u| < η u := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun a _ => ?_
    have hc : ContinuousAt (fun z : ℝ × ℝ => F.torus (z.2, z.1)) (0, a) :=
      ContinuousAt.comp (x := ((0 : ℝ), a)) (g := F.torus)
        (F.torus_isLocalDiffeomorphAt (a, 0) (F.longitude_mem_cross a)).contMDiffAt.continuousAt
        continuous_swap.continuousAt
    by_cases ha : F.torus (a, 0) ∈ circleSet F.lower
    · have hu : Int.fract a ∈ C := ⟨⟨Int.fract_nonneg a, Int.fract_lt_one a⟩, by
        rw [F.torus_fract a 0]
        exact ha⟩
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds a (hσ ⟨_, hu⟩).width_pos)] with z hz _
      refine ⟨⟨_, hu⟩, ⌊a⌋, ?_⟩
      rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at hz
      rwa [show z.2 - ⌊a⌋ - Int.fract a = z.2 - a by rw [Int.fract]; ring]
    · have hcl : IsClosed (circleSet F.lower) :=
        isClosed_iUnion_of_finite fun k =>
          (isCompact_range (F.lower_isSmoothEmbedding k).isEmbedding.continuous).isClosed
      filter_upwards [hc.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds ha)] with z hz hz'
      exact absurd hz' hz
  have := hCfin.fintype
  obtain ⟨w₀, hw₀, hball⟩ := Metric.eventually_nhds_iff.1
    (hnear.and ((eventually_all (p := fun (u : C) (w : ℝ) => |w| < r u)).2 fun u =>
      continuous_abs.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simpa using (hσ u).height_pos))))
  have hLs : ∀ u, Ls u ≤ ∑ v, |Ls v| := fun u =>
    (le_abs_self _).trans (Finset.single_le_sum (fun v _ => abs_nonneg (Ls v)) (Finset.mem_univ u))
  set e := Fintype.equivFin C
  refine ⟨min (w₀ / 2) (F.radius / 8), lt_min (half_pos hw₀) (by linarith),
    (min_le_right _ _).trans_lt (by linarith), ∑ v, |Ls v|, Fintype.card C, k ∘ e.symm,
    σ ∘ e.symm, Finset.sum_nonneg fun v _ => abs_nonneg _, fun W hW hW₀ => ?_⟩
  have hWw : W ≤ w₀ / 2 := hW₀.trans (min_le_left _ _)
  have hWr : ∀ u, W ≤ r u := fun u => le_of_lt <| (le_abs_self W).trans_lt <|
    (hball (y := W) (by rw [Real.dist_eq, sub_zero, abs_of_pos hW]; linarith)).2 u
  refine ⟨fun p => ⟨η (e.symm p), ?_⟩, fun x hx hmem => ?_⟩
  · have h := (hσ (e.symm p)).mono hW (hWr _)
    exact { h with
      zero := rfl
      near := fun s hs => by rw [comp_apply, h.zero]; exact h.near s hs
      deriv_le := fun s hs => (h.deriv_le s hs).trans (hLs _)
      only := fun q hq hq' => h.only q (by simpa [h.zero] using hq) hq' }
  have hfr : F.torus (Int.fract x.1, x.2) = F.torus x := F.torus_fract x.1 x.2
  obtain ⟨u, j, hj⟩ := (hball (y := x.2) (by rw [Real.dist_eq, sub_zero]; linarith)).1
    (Int.fract x.1) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ (hfr ▸ hmem)
  have hon : Int.fract x.1 - j = σ u x.2 := (hσ u).only (Int.fract x.1 - j, x.2) hj
    (hx.trans_le (hWr u)) (by
      have hj' := F.torus_periodic (Int.fract x.1 - j, x.2) j 0
      simp only [sub_add_cancel, Int.cast_zero, add_zero] at hj'
      rw [← hj', hfr]
      exact hmem)
  have hxu : x.1 = σ u x.2 + ((⌊x.1⌋ + j : ℤ) : ℝ) := by
    rw [← hon, Int.fract]
    push_cast
    ring
  refine ⟨e u, ⟨⌊x.1⌋ + j, by simpa using hxu⟩, fun p ⟨i, hi⟩ => ?_⟩
  rw [← e.symm_apply_eq]
  by_contra hne
  set v := e.symm p with hv
  have hxv : x.1 = σ v x.2 + i := hi
  have h1 := abs_lt.1 ((hσ u).near x.2 (abs_lt.1 (hx.trans_le (hWr u))))
  have h2 := abs_lt.1 ((hσ v).near x.2 (abs_lt.1 (hx.trans_le (hWr v))))
  have h3 := hsep v v.2 u u.2 fun h => hne (Subtype.ext h)
  have h4 := round_le ((v : ℝ) - u) (⌊x.1⌋ + j - i)
  have h5 : |(v : ℝ) - u - ((⌊x.1⌋ + j - i : ℤ) : ℝ)| < 2 * δ := by
    push_cast
    push_cast at hxu
    have := hη u
    have := hη v
    rw [abs_lt]
    constructor <;> linarith
  linarith

end FloerAnalysis.Surgery.TriangleFrame
