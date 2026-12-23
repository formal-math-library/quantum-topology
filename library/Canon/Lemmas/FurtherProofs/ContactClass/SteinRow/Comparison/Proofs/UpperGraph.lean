/-
The lower circles of a book frame near the upper halves of the belts of the tunnels.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.AxesPosition
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FrameReflection
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.SideBand

/-!
# Lower circles near the upper belts

The last lower circle of a frame of a binding surgery consists of the points of the page of angle
`π`.  Near the upper half of the belt of a tunnel, from one side of the page to the other, the other
lower circles are one graph over the height.

## Main results

* `FurtherProofs.ContactClass.BookFrame.IsFrame.mem_last_iff`: the last lower circle.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.exists_upperGraph`: the graph.
-/

open Set Filter Function Topology Manifold3 FloerAnalysis FloerAnalysis.Surgery HeegaardFloer Metric
open FarFloer.LensSpace Diag
open Isotopy (IsBand)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}

/-- The angle in a tunnel. -/
theorem angle_tunnel (B : BookFrame S) (j : Fin B.number) (q : EuclideanSpace ℝ (Fin 3)) :
    ρ (B.tunnel j q) = -(Circle.exp (Real.arctan (q 0)) : ℂ) := by
  have h := B.isPageTunnels
  have hp := h.mem_page j (q 1, q 2)
  rw [tunnel, pageTunnel, h.isPageTurn.2.2.2 _ _ hp.2, hp.1, mul_neg_one]

/-- The angle is `-1` on the sides of the tunnels at the edges of the halves. -/
theorem angle_sidePoint_eq_neg_one_iff (B : BookFrame S) (j : Fin B.number) {z : ℝ}
    (hz : |z| ≤ 1) (u : Circle) : ρ (B.tunnel j (sidePoint z u)) = -1 ↔ (u : ℂ).re = 0 := by
  have hr : √(sideSq z) ≠ 0 := Real.sqrt_ne_zero'.2 (sideSq_pos hz)
  have e : (Surgery.sidePoint z u) 0 = √(sideSq z) * (u : ℂ).re := by simp [Surgery.sidePoint]
  rw [B.angle_tunnel, neg_inj, e, Circle.coe_eq_one]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have h1 := congrArg (fun w : Circle => (w : ℂ).im) h
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Circle.coe_one, Complex.one_im,
    Real.sin_arctan, div_eq_zero_iff] at h1
  refine (mul_eq_zero.1 (h1.resolve_right ?_)).resolve_left hr
  positivity

/-- The lower circles of a frame where the isotopy is at rest. -/
theorem IsFrame.mem_range_lower_iff (hF : B.IsFrame F) {x : B.Surface}
    (hx : ρ (B.inclusion x) = -1 ∨ x ∈ upperArcs ρ B.inclusion B.band) (i : Fin (B.number + 1)) :
    x ∈ range (F.lower i) ↔ x ∈ range (B.lower i) := by
  obtain ⟨D, hlow, -⟩ := hF.exists_isotopy
  have hp : x ∈ range (B.lower (Fin.last B.number)) ∪ upperArcs ρ B.inclusion B.band ∪
      B.band (Fin.last B.number) '' (Icc B.angle (2 * π) ×ˢ {0}) :=
    Or.inl (hx.imp_left (B.isUpperBands.mem_last_iff x).2)
  rw [hlow]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, (D.map 1).injective (hw.trans (D.map_eq_self 1 x hp).symm)⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, D.map_eq_self 1 _ hp⟩

/-- The last lower circle lies over the page of angle `π`. -/
theorem IsFrame.mem_last_iff (hF : B.IsFrame F) (x : B.Surface) :
    x ∈ range (F.lower (Fin.last B.number)) ↔ ρ (B.inclusion x) = -1 := by
  by_cases hx : ρ (B.inclusion x) = -1
  · rw [hF.mem_range_lower_iff (Or.inl hx), B.isUpperBands.mem_last_iff]
  · refine iff_of_false (fun h => hx ?_) hx
    obtain ⟨D, hlow, -⟩ := hF.exists_isotopy
    rw [hlow] at h
    obtain ⟨w, hw⟩ := h
    rw [show x = B.lower (Fin.last B.number) w from
      hw.symm.trans (D.map_eq_self 1 _ (Or.inl (Or.inl (mem_range_self w))))]
    exact (B.isUpperBands.mem_last_iff _).1 (mem_range_self w)

/-- The belts of the tunnels are the cores of the frame. -/
theorem IsFrame.range_core (hF : B.IsFrame F) (j : Fin B.number) :
    B.inclusion '' range (F.core j.castSucc) = range fun u => B.tunnel j (sidePoint 0 u) := by
  rw [WindingFrame.core, graphCircle_zero_congr (hF.band_zero j.castSucc),
    B.isUpperBands.isRadialBands.level_core, upperCircle, Fin.snoc_castSucc]

/-- On the upper half of the belt of a tunnel the lower circles are at the top and at the ends. -/
theorem IsFrame.mem_lower_belt_iff (hF : B.IsFrame F) {i j : Fin B.number} {x : B.Surface}
    {u : Circle} (hu : 0 ≤ (u : ℂ).re) (hx : B.inclusion x = B.tunnel j (sidePoint 0 u)) :
    x ∈ range (F.lower i.castSucc) ↔ i = j ∧ u = 1 := by
  have hr : 0 < √(sideSq 0) := Real.sqrt_pos.2 (sideSq_pos (by simp))
  rcases hu.lt_or_eq with hu | hu
  · rw [hF.mem_range_lower_iff (Or.inr ⟨?_, ?_⟩), B.isUpperBands.mem_top_iff i j x u hu hx]
    · show (ρ (B.inclusion x)).im ≤ 0
      rw [hx, B.angle_tunnel, Complex.neg_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
        neg_nonpos, Real.sin_arctan_nonneg]
      simpa [Surgery.sidePoint] using mul_nonneg hr.le hu.le
    · obtain ⟨y, hy, hyx⟩ := (hF.range_core j).symm.subset (mem_range_self u)
      obtain rfl := B.injective_inclusion (hyx.trans hx.symm)
      refine mem_iUnion.2 ⟨j, ?_⟩
      rwa [WindingFrame.core, graphCircle_zero_congr (hF.band_zero j.castSucc)] at hy
  · have h1 : ρ (B.inclusion x) = -1 := by
      rw [hx]
      exact (B.angle_sidePoint_eq_neg_one_iff j (by simp) u).2 hu.symm
    refine iff_of_false (fun h => ?_) fun h => ?_
    · exact disjoint_left.1 (F.lower_disjoint (Fin.castSucc_ne_last i)) h ((hF.mem_last_iff x).2 h1)
    · simp [h.2] at hu

/-- **The lower circles near the upper half of a belt** are the edges and one graph. -/
theorem IsFrame.exists_upperGraph (hF : B.IsFrame F) (j : Fin B.number) {N : ℝ × ℝ → B.Surface}
    (hN : IsBand N) (hNι : ∀ p : ℝ × ℝ, |p.2| < 1 →
      B.inclusion (N p) = B.tunnel j (sidePoint (p.2 / 2) (Circle.exp p.1))) :
    ∃ (f : ℝ → ℝ) (r : ℝ), 0 < r ∧ r ≤ 1 ∧ f 0 = 0 ∧ ContDiffOn ℝ ∞ f (ball 0 r) ∧
      (∀ z ∈ ball (0 : ℝ) r, |f z| < 1 / 2) ∧
      ∀ (i : Fin B.number), ∀ s ∈ Icc (-(π / 2)) (π / 2), ∀ z ∈ ball (0 : ℝ) r,
        N (s, z) ∈ range (F.lower i.castSucc) ↔ i = j ∧ s = f z := by
  have hN0 : ∀ s : ℝ, B.inclusion (N (s, 0)) = B.tunnel j (sidePoint 0 (Circle.exp s)) :=
    fun s => by simpa using hNι (s, 0) (by simp)
  have hre : ∀ s ∈ Icc (-(π / 2)) (π / 2), 0 ≤ (Circle.exp s : ℂ).re := fun s hs => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonneg_of_mem_Icc hs
  have hone : ∀ s ∈ Icc (-(π / 2)) (π / 2), Circle.exp s = 1 ↔ s = 0 := fun s hs => by
    refine ⟨fun h => ?_, fun h => by simp [h]⟩
    rw [← Circle.arg_exp (x := s) (by linarith [hs.1, Real.pi_pos])
      (by linarith [hs.2, Real.pi_pos]), h, Circle.coe_one, Complex.arg_one]
  -- the crossing at the top
  obtain ⟨u, hu⟩ := (hF.mem_lower_belt_iff (i := j) (by simp) (by simpa using hN0 0)).2 ⟨rfl, rfl⟩
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := (hF.range_core j).symm.subset (mem_range_self 1)
  replace hv := B.injective_inclusion (hv.trans (by simpa using (hN0 0).symm))
  obtain ⟨f, r, hr, hf0, hf, hfr⟩ := exists_graph_of_crossing hN
    (F.lower_isSmoothEmbedding j.castSucc) (F.isSmoothEmbedding_core j.castSucc) (s₀ := 0)
    (by
      filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.eventually_lt
        continuousAt_const (by simp : |((0 : ℝ), (0 : ℝ)).2| < 1)] with q hq hqc
      obtain ⟨w, hw⟩ := (hF.range_core j).subset (mem_image_of_mem _ hqc)
      rw [hNι q hq] at hw
      have h := (sidePoint_injective (by simp) ((B.isPageTunnels.isTunnelCharts.1 j).2 hw)).1
      linarith) hu hv (F.crosses_lower_core _ _ _ _ (hu.trans hv.symm))
  have hfc : ContinuousAt f 0 := (hf.contDiffAt (ball_mem_nhds _ hr)).continuousAt
  have hNc := hN.contMDiff.continuous
  -- near each point of the half
  have hloc : ∀ s ∈ Icc (-(π / 2)) (π / 2), ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), s), ∀ i : Fin B.number,
      N (p.2, p.1) ∈ range (F.lower i.castSucc) ↔ i = j ∧ p.2 = f p.1 := fun s hs => by
    have hswap : Tendsto (fun p : ℝ × ℝ => (p.2, p.1)) (𝓝 ((0 : ℝ), s)) (𝓝 (s, 0)) :=
      (continuous_swap.tendsto ((0 : ℝ), s))
    refine eventually_all.2 fun i => ?_
    have hoff : N (s, 0) ∉ range (F.lower i.castSucc) →
        ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), s), N (p.2, p.1) ∉ range (F.lower i.castSucc) := fun h =>
      hswap.eventually (hNc.continuousAt.eventually ((isCompact_range (F.lower_isSmoothEmbedding
        i.castSucc).contMDiff.continuous).isClosed.isOpen_compl.mem_nhds h))
    by_cases hs0 : s = 0
    · subst hs0
      by_cases hij : i = j
      · subst hij
        filter_upwards [hswap.eventually hfr] with p hp
        simpa using hp
      · filter_upwards [hoff fun h => hij ((hF.mem_lower_belt_iff (hre 0 hs) (hN0 0)).1 h).1]
          with p hp
        exact iff_of_false hp fun h => hij h.1
    · have h1 : N (s, 0) ∉ range (F.lower i.castSucc) := fun h =>
        hs0 ((hone s hs).1 ((hF.mem_lower_belt_iff (hre s hs) (hN0 s)).1 h).2)
      have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), s), p.2 - f p.1 ≠ 0 := by
        have h3 : ContinuousAt (fun p : ℝ × ℝ => p.2 - f p.1) ((0 : ℝ), s) :=
          continuousAt_snd.sub (ContinuousAt.comp (g := f) hfc continuousAt_fst)
        exact h3.eventually_ne (by simpa [hf0] using hs0)
      filter_upwards [hoff h1, h2] with p hp hp'
      exact iff_of_false hp fun h => hp' (sub_eq_zero.2 h.2)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun z s => ∀ i : Fin B.number, N (s, z) ∈ range (F.lower i.castSucc) ↔ i = j ∧ s = f z)
      hloc).and ((continuous_abs.continuousAt.comp hfc).eventually_lt
        (continuousAt_const (y := 1 / 2)) (by simp [hf0])))
  refine ⟨f, min (min r δ) 1, by positivity, min_le_right _ _, hf0,
    hf.mono (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))), fun z hz => ?_,
    fun i s hs z hz => ?_⟩
  · exact (hball z (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz)).2
  · exact (hball z (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz)).1 s hs i

end FurtherProofs.ContactClass.BookFrame

end
