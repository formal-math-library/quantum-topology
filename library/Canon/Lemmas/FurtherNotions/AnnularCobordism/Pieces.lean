/-
The pieces of a subset above the level of one of its points.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Implant
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Peaks
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Pieces above a point

For a subset of a space with a height, the number of pieces above a point counts the connected parts
of the subset just above the level of the point.  This is a local notion, and does not depend on the
surrounding space.  A surface of revolution has one piece above each point off the axis; so the two
caps into which a neck is cut have one piece above all points but the lower tip, which is a peak.

## Main definitions

* `FurtherNotions.HasPieces m h T x`: near `x` there are at most `m` pieces above.

## Main results

* `FurtherNotions.hasPieces_comp_iff`: pieces in subspaces.
* `FurtherNotions.AnnularCobordism.hasPieces_caps`, `isPeak_caps`: the two caps.
-/

open Set Filter Topology

noncomputable section

namespace FurtherNotions

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {m : ℕ} {h : Y → ℝ} {T T' : Set Y}

/-- Near `x` the points of `T` above the level of `x` lie in `m` preconnected sets of such
points. -/
def HasPieces (m : ℕ) (h : Y → ℝ) (T : Set Y) (x : Y) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ P : Fin m → Set Y, (∀ i, IsPreconnected (P i) ∧ P i ⊆ U ∩ {y ∈ T | h x < h y}) ∧
    ∀ᶠ y in 𝓝 x, y ∈ T → h x < h y → ∃ i, y ∈ P i

/-- The pieces depend only on the subset near the point. -/
theorem HasPieces.congr {x : Y} (hx : HasPieces m h T x) (hT : ∀ᶠ y in 𝓝 x, y ∈ T' ↔ y ∈ T) :
    HasPieces m h T' x := fun U hU => by
  obtain ⟨P, hP, hP'⟩ := hx (U ∩ {y | y ∈ T' ↔ y ∈ T}) (inter_mem hU hT)
  refine ⟨P, fun i => ⟨(hP i).1, fun y hy => ?_⟩, ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (hP i).2 hy
    exact ⟨h1, h2.2 h3, h4⟩
  · filter_upwards [hP', hT] with y h1 h2 h3 using h1 (h2.1 h3)

/-- The pieces depend only on which points are above. -/
theorem HasPieces.of_lt_iff {x : Y} {h' : Y → ℝ} (hx : HasPieces m h T x)
    (hh : ∀ y, h' x < h' y ↔ h x < h y) : HasPieces m h' T x := by
  simpa only [HasPieces, hh] using hx

/-- Pieces in a subspace are pieces in the space. -/
theorem hasPieces_comp_iff {g : X → Y} (hg : IsInducing g) {x : X}
    (hr : ∀ᶠ y in 𝓝 (g x), y ∈ T → y ∈ range g) :
    HasPieces m (h ∘ g) (g ⁻¹' T) x ↔ HasPieces m h T (g x) := by
  constructor
  · intro hx U hU
    obtain ⟨P, hP, hP'⟩ := hx (g ⁻¹' U) (hg.continuous.continuousAt hU)
    refine ⟨fun i => g '' P i, fun i => ⟨(hP i).1.image g hg.continuous.continuousOn, ?_⟩, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact (hP i).2 hy
    · rw [hg.nhds_eq_comap, eventually_comap] at hP'
      filter_upwards [hP', hr] with y h1 h2 h3 h4
      obtain ⟨z, rfl⟩ := h2 h3
      exact (h1 z rfl h3 h4).imp fun i hi => mem_image_of_mem g hi
  · intro hx U hU
    rw [hg.nhds_eq_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨P, hP, hP'⟩ := hx (V ∩ {y | y ∈ T → y ∈ range g}) (inter_mem hV hr)
    refine ⟨fun i => g ⁻¹' P i, fun i => ⟨?_, fun y hy => ?_⟩, ?_⟩
    · rw [← hg.isPreconnected_image, image_preimage_eq_of_subset]
      · exact (hP i).1
      · exact fun y hy => ((hP i).2 hy).1.2 ((hP i).2 hy).2.1
    · exact ⟨hVU ((hP i).2 hy).1.1, ((hP i).2 hy).2⟩
    · exact hg.continuous.continuousAt.eventually hP'

/-- One piece above a point, in the whole space. -/
theorem hasOnePiece_iff {f : X → ℝ} {x : X} :
    Manifold3.Sweep.HasOnePiece f x ↔ HasPieces 1 f univ x := by
  constructor
  · intro hx U hU
    obtain ⟨N, P, hN, hxN, -, hP, hPU, hNP⟩ := hx U hU
    refine ⟨fun _ => P, fun _ => ⟨hP, fun y hy => ⟨(hPU hy).1, mem_univ y, (hPU hy).2⟩⟩, ?_⟩
    filter_upwards [hN.mem_nhds hxN] with y hy _ h1 using ⟨0, hNP ⟨hy, h1⟩⟩
  · intro hx U hU
    obtain ⟨P, hP, hP'⟩ := hx U hU
    obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 (hP'.and hU)
    refine ⟨N, P 0, hNo, hxN, fun y hy => (hN y hy).2, (hP 0).1,
      fun y hy => ⟨((hP 0).2 hy).1, ((hP 0).2 hy).2.2⟩, fun y hy => ?_⟩
    obtain ⟨i, hi⟩ := (hN y hy.1).1 (mem_univ y) hy.2
    rwa [Subsingleton.elim 0 i]

/-- Two pieces above a point, in the whole space. -/
theorem hasTwoPieces_iff {f : X → ℝ} {x : X} :
    Manifold3.Sweep.HasTwoPieces f x ↔ HasPieces 2 f univ x := by
  constructor
  · intro hx U hU
    obtain ⟨N, P, Q, hN, hxN, -, hP, hQ, hPU, hQU, hNP⟩ := hx U hU
    refine ⟨![P, Q], fun i => ?_, ?_⟩
    · fin_cases i
      exacts [⟨hP, fun y hy => ⟨(hPU hy).1, mem_univ y, (hPU hy).2⟩⟩,
        ⟨hQ, fun y hy => ⟨(hQU hy).1, mem_univ y, (hQU hy).2⟩⟩]
    filter_upwards [hN.mem_nhds hxN] with y hy _ h1
    exact (hNP ⟨hy, h1⟩).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  · intro hx U hU
    obtain ⟨P, hP, hP'⟩ := hx U hU
    obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 (hP'.and hU)
    refine ⟨N, P 0, P 1, hNo, hxN, fun y hy => (hN y hy).2, (hP 0).1, (hP 1).1,
      fun y hy => ⟨((hP 0).2 hy).1, ((hP 0).2 hy).2.2⟩,
      fun y hy => ⟨((hP 1).2 hy).1, ((hP 1).2 hy).2.2⟩, fun y hy => ?_⟩
    obtain ⟨i, hi⟩ := (hN y hy.1).1 (mem_univ y) hy.2
    fin_cases i
    exacts [Or.inl hi, Or.inr hi]

/-- A surface of revolution has one piece above each point just above whose level the squared radius
is positive. -/
theorem hasPieces_revolution {f : ℝ → ℝ} (hf : Continuous f) {p : ℂ × ℝ} (hp : ‖p.1‖ ^ 2 = f p.2)
    (hpos : ∀ᶠ s in 𝓝[>] p.2, 0 < f s) :
    HasPieces 1 Prod.snd {q : ℂ × ℝ | ‖q.1‖ ^ 2 = f q.2} p ∧
      ∃ᶠ q in 𝓝 p, q ∈ {q : ℂ × ℝ | ‖q.1‖ ^ 2 = f q.2} ∧ p.2 < q.2 := by
  set c : ℂ × ℝ → ℂ × ℝ := fun q => ((√(f q.2) : ℂ) * (q.1 / ‖q.1‖), q.2) with hc
  have hsqrt : Continuous fun q : ℂ × ℝ => ((√(f q.2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (hf.comp continuous_snd))
  have hcc : ∀ q : ℂ × ℝ, q.1 ≠ 0 → ContinuousAt c q := fun q hq =>
    (hsqrt.continuousAt.mul (continuousAt_fst.div
      (Complex.continuous_ofReal.comp continuous_fst.norm).continuousAt
      (by simpa using hq))).prodMk continuousAt_snd
  have hnorm : ∀ q : ℂ × ℝ, q.1 ≠ 0 → ‖(c q).1‖ = √(f q.2) := fun q hq => by
    rw [hc]
    simp [hq, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hcT : ∀ q : ℂ × ℝ, q.1 ≠ 0 → 0 < f q.2 → c q ∈ {q : ℂ × ℝ | ‖q.1‖ ^ 2 = f q.2} :=
    fun q hq hfq => by
      show ‖(c q).1‖ ^ 2 = f q.2
      rw [hnorm q hq, Real.sq_sqrt hfq.le]
  have hfix : ∀ q : ℂ × ℝ, q.1 ≠ 0 → ‖q.1‖ ^ 2 = f q.2 → c q = q := fun q hq hqf => by
    have h1 : (‖q.1‖ : ℂ) ≠ 0 := by simpa using hq
    refine Prod.ext ?_ rfl
    show (√(f q.2) : ℂ) * (q.1 / ‖q.1‖) = q.1
    rw [← hqf, Real.sqrt_sq (norm_nonneg _), mul_div_cancel₀ _ h1]
  -- a connected set of directions
  have key : ∀ U ∈ 𝓝 p, ∃ Z : Set ℂ, Z ⊆ {0}ᶜ ∧ Z.Nonempty ∧ IsPreconnected Z ∧
      (∀ᶠ q in 𝓝 p, q.1 ≠ 0 → q.1 ∈ Z) ∧ ∀ᶠ s in 𝓝[>] p.2, ∀ z ∈ Z, c (z, s) ∈ U := by
    intro U hU
    by_cases h0 : p.1 = 0
    · refine ⟨{0}ᶜ, subset_rfl, ⟨1, one_ne_zero⟩,
        (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 0).2,
        Eventually.of_forall fun q hq => hq, ?_⟩
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hU
      obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.1 hA
      have h1 : Tendsto (fun s => √(f s)) (𝓝 p.2) (𝓝 0) := by
        have h2 : √(f p.2) = 0 := by rw [← hp, h0]; simp
        rw [← h2]
        exact (Real.continuous_sqrt.comp hf).continuousAt
      filter_upwards [nhdsWithin_le_nhds (h1.eventually_lt_const hr), nhdsWithin_le_nhds hB]
        with s hs hsB z hz
      refine hAB ⟨hrA ?_, hsB⟩
      rw [Metric.mem_ball, h0, dist_zero_right, hnorm (z, s) hz]
      exact hs
    · have h1 : c ⁻¹' U ∈ 𝓝 p := (hcc p h0) (by rwa [hfix p h0 hp])
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 h1
      obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.1
        (inter_mem hA (isOpen_compl_singleton.mem_nhds h0))
      refine ⟨Metric.ball p.1 r, fun z hz => (hrA hz).2, ⟨_, Metric.mem_ball_self hr⟩,
        (convex_ball _ _).isPreconnected, ?_, ?_⟩
      · filter_upwards [continuousAt_fst (Metric.ball_mem_nhds p.1 hr)] with q hq _ using hq
      · filter_upwards [nhdsWithin_le_nhds hB] with s hs z hz using hAB ⟨(hrA hz).1, hs⟩
  constructor
  · intro U hU
    obtain ⟨Z, hZ0, -, hZ, hZp, hZU⟩ := key U hU
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hZU.and hpos)
    refine ⟨fun _ => c '' (Z ×ˢ Ioo p.2 u), fun _ => ⟨(hZ.prod isPreconnected_Ioo).image c
      fun q hq => (hcc q (hZ0 hq.1)).continuousWithinAt, ?_⟩, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨(hsub hq.2).1 _ hq.1, hcT q (hZ0 hq.1) (hsub hq.2).2, hq.2.1⟩
    · filter_upwards [hZp, continuousAt_snd (Iio_mem_nhds hu)] with q h1 h2 h3 h4
      have h5 : q.1 ≠ 0 := fun h => by
        have h6 : 0 < f q.2 := (hsub ⟨h4, h2⟩).2
        have h7 : ‖q.1‖ ^ 2 = f q.2 := h3
        rw [h] at h7
        simp at h7
        exact h6.ne h7
      exact ⟨0, q, ⟨h1 h5, h4, h2⟩, hfix q h5 h3⟩
  · rw [frequently_iff]
    intro U hU
    obtain ⟨Z, hZ0, ⟨z, hz⟩, -, -, hZU⟩ := key U hU
    obtain ⟨s, h1, h2, h3⟩ := (hZU.and (hpos.and self_mem_nhdsWithin)).exists
    exact ⟨c (z, s), h1 z hz, hcT (z, s) (hZ0 hz) h2, h3⟩

namespace AnnularCobordism

/-- The lower tip of the two caps is a peak. -/
theorem isPeak_caps : IsPeak Prod.snd caps (0, -1 / 4) := by
  filter_upwards [continuousAt_snd (Ioo_mem_nhds (show -3 / 8 < (-1 / 4 : ℝ) by norm_num)
    (show (-1 / 4 : ℝ) < 0 by norm_num))] with q hq h1 h2
  have h3 : ‖q.1‖ ^ 2 = capProfile q.2 := h1
  have h4 : -3 / 8 < q.2 ∧ q.2 < 0 := hq
  rw [capProfile_of_le (by nlinarith)] at h3
  show q.2 < -1 / 4
  by_contra h5
  have h6 : 16 * q.2 ^ 2 - 1 ≤ 0 := by nlinarith [not_lt.1 h5]
  have h7 : q.1 = 0 := by
    have := sq_nonneg ‖q.1‖
    have h8 : ‖q.1‖ ^ 2 = 0 := by linarith
    simpa using h8
  rw [h7] at h3
  refine h2 (Prod.ext h7 ?_)
  show q.2 = -1 / 4
  have h9 : (q.2 - 1 / 4) * (q.2 + 1 / 4) = 0 := by
    simp at h3
    linarith
  rcases mul_eq_zero.1 h9 with h | h
  · linarith
  · linarith

/-- Above the other points of the two caps there is one piece. -/
theorem hasPieces_caps {p : ℂ × ℝ} (hp : p ∈ caps) (h : p ≠ (0, -1 / 4)) :
    HasPieces 1 Prod.snd caps p ∧ ∃ᶠ q in 𝓝 p, q ∈ caps ∧ p.2 < q.2 := by
  refine hasPieces_revolution contDiff_capProfile.continuous hp ?_
  have h1 : ‖p.1‖ ^ 2 = capProfile p.2 := hp
  rcases (sq_nonneg ‖p.1‖).lt_or_eq with h2 | h2
  · exact nhdsWithin_le_nhds (contDiff_capProfile.continuous.continuousAt
      (lt_mem_nhds (h1 ▸ h2)))
  · have h3 : p.1 = 0 := by simpa using h2.symm
    have h4 := sq_eq_of_capProfile_eq_zero (h1.symm.trans h2.symm)
    have h5 : (p.2 - 1 / 4) * (p.2 + 1 / 4) = 0 := by linarith
    rcases mul_eq_zero.1 h5 with h6 | h6
    · have h7 : p.2 = 1 / 4 := by linarith
      rw [h7]
      filter_upwards [Ioo_mem_nhdsGT (show (1 / 4 : ℝ) < 3 / 8 by norm_num)] with s hs
      rw [capProfile_of_le (by nlinarith [hs.1, hs.2])]
      nlinarith [hs.1]
    · exact absurd (Prod.ext h3 (by linarith)) h

end AnnularCobordism

end FurtherNotions
