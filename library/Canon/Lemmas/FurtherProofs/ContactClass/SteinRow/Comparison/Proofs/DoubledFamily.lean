/-
Circles on the surface of a book that bound discs of the tunnels.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.GraphStrip
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.DoubledCircles
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.FrameTunnels

/-!
# Circles that cross the lower ones over the tunnels

On the surface of a book every tunnel has a circle that bounds a disc.  A circle parallel to the
upper half of the belt of the tunnel crosses it and the lower circle of the tunnel in one common
point and meets no others.

## Main definitions

* `FurtherProofs.ContactClass.BookFrame.IsDoubledFamily F V T h x`: the circles `V` with strips
  `T` at the common points, which lie at the heights `h` and at the angles `x`.

## Main results

* `FurtherProofs.ContactClass.BookFrame.isDoubledFamily_of_graph`: circles that cross the lower
  ones in graphs.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.exists_isDoubledFamily`: the circles exist.
-/

open Set Filter Function Topology Manifold3 FloerAnalysis FloerAnalysis.Surgery HeegaardFloer Metric
open FarFloer.LensSpace Diag
open Isotopy (IsBand bandDeriv)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}

/-- The circles `V` bound discs of the tube with tunnels.  They miss the longitude and the band of
the meridian but for a gap in which they cross the last lower circle.  On the parallel of the height
`h j` over the upper half of the belt of the tunnel `j` they and the lower circles have one point,
at the angle `x j`, near which they and the parallel are lines in the strip `T j`. -/
structure IsDoubledFamily (F : WindingFrame B.Surface (B.number + 1))
    (V : Fin B.number → Circle → B.Surface) (T : Fin B.number → ℝ × ℝ → B.Surface)
    (h x : Fin B.number → ℝ) : Prop where
  pairwise_disjoint : Pairwise fun i j => Disjoint (range (V i)) (range (V j))
  disc : ∀ j, Bridge.BoundsSingularDisc (tunnelBody (backTube B.tube) B.tunnel)
    (B.inclusion '' range (V j))
  disjoint_long : ∀ j, Disjoint (range (V j)) (range F.long)
  band_notMem : ∀ (j : Fin B.number) (s : ℝ), ∀ t ∈ Icc (-(1 / 32) : ℝ) (7 / 8),
    F.band F.μ (s, t) ∉ range (V j)
  inter_last_subset : ∀ j, range (V j) ∩ range (F.lower (Fin.last B.number)) ⊆
    (fun t => F.band F.μ (0, t)) '' Ioo (-(1 / 2)) (-(1 / 32))
  height_mem : ∀ j, h j ∈ Ioo (0 : ℝ) (1 / 2)
  angle_mem : ∀ j, x j ∈ Ioo (-(π / 2)) (π / 2)
  mem_iff : ∀ i j (p : B.Surface), ∀ s ∈ Icc (-(π / 2)) (π / 2),
    B.inclusion p = B.tunnel j (sidePoint (h j) (Circle.exp s)) →
      (p ∈ range (V i) ↔ i = j ∧ s = x j)
  mem_lower_iff : ∀ (i j : Fin B.number) (p : B.Surface), ∀ s ∈ Icc (-(π / 2)) (π / 2),
    B.inclusion p = B.tunnel j (sidePoint (h j) (Circle.exp s)) →
      (p ∈ range (F.lower i.castSucc) ↔ i = j ∧ s = x j)
  isLocalDiffeomorphAt : ∀ j,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (T j) (1 / 2, 0)
  signedArea_pos : ∀ j, 0 < signedArea (bandDeriv (T j) (1 / 2, 0) ((1 : ℝ), (0 : ℝ)))
    (bandDeriv (T j) (1 / 2, 0) ((0 : ℝ), (1 : ℝ)))
  strip_middle : ∀ j (u : ℝ),
    B.inclusion (T j (1 / 2, u)) = B.tunnel j (sidePoint (h j) (Circle.exp (x j + u)))
  strip_iff : ∀ j, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), T j p ∈ range (V j) ↔ p.2 = 0
  strip_lower_iff : ∀ j, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)),
    T j p ∈ range (F.lower j.castSucc) ↔ p.2 = 2 * p.1 - 1

/-- The sign of the coordinates of a tunnel at a height. -/
theorem exists_sign_of_isBand {N : ℝ × ℝ → B.Surface} (hN : IsBand N) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    ∃ κ : ℝ, κ ^ 2 = 1 ∧ 0 < κ * signedArea (bandDeriv N p ((1 : ℝ), (0 : ℝ)))
      (bandDeriv N p ((0 : ℝ), (1 : ℝ))) := by
  rcases (Isotopy.signedArea_unit_ne_zero (hN.bandDeriv_injective hp)).lt_or_gt with h | h
  · exact ⟨-1, by norm_num, mul_pos_of_neg_of_neg (by norm_num) h⟩
  · exact ⟨1, by norm_num, mul_pos zero_lt_one h⟩

/-- **Circles with one point on a parallel of each upper half of a belt**: near the height `c j` the
lower circle and the circle of the tunnel `j` are crossing graphs. -/
theorem isDoubledFamily_of_graph (B : BookFrame S)
    {F : WindingFrame B.Surface (B.number + 1)} {a : Fin B.number → Circle → B.Surface}
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hdisc : ∀ j, Bridge.BoundsSingularDisc (tunnelBody (backTube B.tube) B.tunnel)
      (B.inclusion '' range (a j)))
    (hlong : ∀ j, Disjoint (range (a j)) (range F.long))
    (hband : ∀ j s, ∀ t ∈ Icc (-(1 / 32) : ℝ) (7 / 8), F.band F.μ (s, t) ∉ range (a j))
    (hlast : ∀ j, range (a j) ∩ range (F.lower (Fin.last B.number)) ⊆
      (fun t => F.band F.μ (0, t)) '' Ioo (-(1 / 2)) (-(1 / 32)))
    {N : Fin B.number → ℝ × ℝ → B.Surface} (hN : ∀ j, IsBand (N j))
    (hNι : ∀ j (p : ℝ × ℝ), |p.2| < 1 →
      B.inclusion (N j p) = B.tunnel j (sidePoint (p.2 / 2) (Circle.exp p.1)))
    {f : Fin B.number → ℝ → ℝ} {κ c r : Fin B.number → ℝ} (hκ2 : ∀ j, κ j ^ 2 = 1)
    (hκ : ∀ j, 0 < κ j * signedArea (bandDeriv (N j) (f j (c j), c j) ((1 : ℝ), (0 : ℝ)))
      (bandDeriv (N j) (f j (c j), c j) ((0 : ℝ), (1 : ℝ))))
    (hr : ∀ j, 0 < r j) (hc0 : ∀ j, 0 < c j) (hc1 : ∀ j, c j < 1)
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (ball (c j) (r j)))
    (hf2 : ∀ j, ∀ z ∈ ball (c j) (r j), |f j z| < 1 / 2)
    (hfL : ∀ i j, ∀ s ∈ Icc (-(π / 2)) (π / 2), ∀ z ∈ ball (c j) (r j),
      N j (s, z) ∈ range (F.lower i.castSucc) ↔ i = j ∧ s = f j z)
    (hap : ∀ i j, ∀ s ∈ Icc (-(π / 2)) (π / 2), ∀ z ∈ ball (c j) (r j),
      N j (s, z) ∈ range (a i) ↔ i = j ∧ s = f j z + κ j * (z - c j)) :
    IsDoubledFamily F a (fun j => N j ∘ graphStrip (f j) (κ j) (c j)) (fun j => c j / 2)
      fun j => f j (c j) := by
  have hp := Real.pi_gt_three
  have hcr : ∀ j, c j ∈ ball (c j) (r j) := fun j => mem_ball_self (hr j)
  have hca : ∀ j, |c j| < 1 := fun j => by rw [abs_of_pos (hc0 j)]; exact hc1 j
  have hfs : ∀ j, ∀ᶠ z in 𝓝 (c j), ContDiffAt ℝ ∞ (f j) z := fun j => by
    filter_upwards [isOpen_ball.mem_nhds (hcr j)] with z hz
    exact (hf j).contDiffAt (isOpen_ball.mem_nhds hz)
  have heq : ∀ {j s p}, B.inclusion p = B.tunnel j (sidePoint (c j / 2) (Circle.exp s)) →
      p = N j (s, c j) := fun {j s p} e =>
    B.injective_inclusion (e.trans (hNι j (s, c j) (hca j)).symm)
  have hstrip : ∀ j, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)),
      (graphStrip (f j) (κ j) (c j) p).1 ∈ Icc (-(π / 2)) (π / 2) ∧
        (graphStrip (f j) (κ j) (c j) p).2 ∈ ball (c j) (r j) := fun j => by
    have h1 := (hasFDerivAt_graphStrip (κ := κ j)
      ((hfs j).self_of_nhds.differentiableAt (by simp))).continuousAt
    have h2 : graphStrip (f j) (κ j) (c j) (1 / 2, 0) = (f j (c j), c j) := by
      rw [graphStrip_middle, add_zero]
    have h3 := abs_lt.1 (hf2 j _ (hcr j))
    rw [ContinuousAt, h2] at h1
    exact h1 (prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
      (isOpen_ball.mem_nhds (hcr j)))
  refine ⟨had, hdisc, hlong, hband, hlast, fun j => ⟨half_pos (hc0 j), by linarith [hc1 j]⟩,
    fun j => ?_, fun i j p s hs e => ?_, fun i j p s hs e => ?_, fun j => ?_, fun j => ?_,
    fun j u => ?_, fun j => ?_, fun j => ?_⟩
  · have h3 := abs_lt.1 (hf2 j _ (hcr j))
    exact ⟨by linarith, by linarith⟩
  · rw [heq e, hap i j s hs _ (hcr j), sub_self, mul_zero, add_zero]
  · rw [heq e, hfL i j s hs _ (hcr j)]
  · refine IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) B.Surface
      (isLocalDiffeomorphAt_graphStrip (hfs j) fun h => ?_) ?_
    · have := hκ2 j
      simp [h] at this
    · rw [graphStrip_middle, add_zero]
      exact (hN j).isLocalDiffeomorphAt (f j (c j), c j) (hca j)
  · rw [signedArea_comp_graphStrip ((hfs j).self_of_nhds.differentiableAt (by simp))
      ((hN j).contMDiff.mdifferentiableAt (by simp)), mul_assoc]
    exact mul_pos two_pos (hκ j)
  · rw [comp_apply, graphStrip_middle]
    exact hNι j (f j (c j) + u, c j) (hca j)
  · filter_upwards [hstrip j] with p hp
    rw [comp_apply, ← Prod.mk.eta (p := graphStrip _ _ _ p), hap j j _ hp.1 _ hp.2, graphStrip]
    have h1 : κ j * (c j - 2 * κ j * (p.1 - 1 / 2) - c j) = -2 * (p.1 - 1 / 2) := by
      linear_combination (-2 * (p.1 - 1 / 2)) * hκ2 j
    rw [h1]
    exact ⟨fun h => by linarith [h.2], fun h => ⟨rfl, by linarith⟩⟩
  · filter_upwards [hstrip j] with p hp
    rw [comp_apply, ← Prod.mk.eta (p := graphStrip _ _ _ p), hfL j j _ hp.1 _ hp.2, graphStrip]
    exact ⟨fun h => by linarith [h.2], fun h => ⟨rfl, by linarith⟩⟩

/-- **The circles exist.** -/
theorem IsFrame.exists_isDoubledFamily (hF : B.IsFrame F) :
    ∃ V T h x, (∀ j, IsEmbedding (V j)) ∧ IsDoubledFamily F V T h x := by
  have hp := Real.pi_gt_three
  choose N hN hNι using fun j => exists_sideBand B.isCollar B.isTunnelCharts B.toLevel j
  replace hNι : ∀ j (p : ℝ × ℝ), |p.2| < 1 →
    B.inclusion (N j p) = B.tunnel j (sidePoint (p.2 / 2) (Circle.exp p.1)) := hNι
  choose f r hr hr1 hf0 hf hf2 hfL using fun j => hF.exists_upperGraph j (hN j) (hNι j)
  have hball : ∀ j, ∀ z ∈ ball (r j / 4) (r j / 4), |z| ≤ r j / 2 ∧ z ∈ ball (0 : ℝ) (r j) :=
    fun j z hz => by
      rw [Real.ball_eq_Ioo] at hz
      have h1 : |z| ≤ r j / 2 := abs_le.2 ⟨by linarith [hz.1, hr j], by linarith [hz.2]⟩
      exact ⟨h1, by rw [mem_ball_zero_iff]; exact h1.trans_lt (half_lt_self (hr j))⟩
  choose κ hκ2 hκ using fun j => exists_sign_of_isBand (hN j) (p := (f j (r j / 4), r j / 4)) (by
    rw [abs_of_pos (div_pos (hr j) zero_lt_four)]
    linarith [hr1 j])
  have hκa : ∀ j, |κ j| = 1 := fun j => by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hκ2, one_pow]
  choose g hgc hg0 hg1 hgz using fun j => exists_doubledGraph (hr j) (hr1 j) (hf j).continuousOn
    (hf2 j) (hκa j)
  obtain ⟨a, ha, had, hdisc, hlong, hband, hlast, hmem⟩ := hF.exists_doubledCircles hgc hg0 hg1
  refine ⟨a, _, _, _, ha, isDoubledFamily_of_graph B had hdisc hlong hband hlast hN hNι hκ2 hκ
    (fun j => div_pos (hr j) zero_lt_four) (fun j => div_pos (hr j) zero_lt_four)
    (fun j => by linarith [hr1 j]) (fun j => (hf j).mono fun z hz => (hball j z hz).2)
    (fun j z hz => hf2 j z (hball j z hz).2) (fun i j s hs z hz => hfL j i s hs z (hball j z hz).2)
    fun i j s hs z hz => ?_⟩
  obtain ⟨hz, -⟩ := hball j z hz
  have h1 : |z / 2| < 1 := by
    rw [abs_div, abs_two]
    linarith [hr1 j]
  have h2 := abs_le.1 (hg1 j _ h1.le).le
  rw [hmem j i (z / 2) (Circle.exp s) _ h1 (by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonneg_of_mem_Icc hs) (hNι j (s, z) (by linarith [hr1 j])), eq_comm (a := j)]
  refine and_congr_right fun hij => ?_
  subst hij
  rw [← hgz i z hz]
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  rw [← Circle.arg_exp (x := s) (by linarith [hs.1]) (by linarith [hs.2]), e,
    Circle.arg_exp (by linarith [h2.1]) (by linarith [h2.2])]

end FurtherProofs.ContactClass.BookFrame

end
