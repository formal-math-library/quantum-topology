/-
Slowly climbing circles near circles at a transverse height.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleFrame
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.BookDiagramExists
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.SlowStrip
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.Transverse

/-!
# Circles near a transverse height

At almost every height the circles of two families of bands are transverse to given circles.  Then
so are the circles that climb slowly near this height, and they meet the given circles near the
same points.

## Main results

* `FurtherProofs.ContactClass.exists_transverse_height`
* `FurtherProofs.ContactClass.exists_forall_slowHeight`
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy
open FloerAnalysis.Surgery (graphCircle)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {l : Fin d → Circle → S} {G G' : Fin d → ℝ × ℝ → S}

/-- The lower circles are smooth. -/
theorem contMDiff_lower {G : ℝ × ℝ → S} (hG : IsBand G) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle G fun t => -Real.cos t / 2) :=
  (isSmoothEmbedding_graph hG (Real.contDiff_cos.neg.div_const 2) (fun t => by simp) fun t => by
    rw [abs_div, abs_neg, abs_two]
    linarith [Real.abs_cos_le_one t]).1.contMDiff

/-- The circles `l` are *transverse to the graphs* of `g` in the bands `G`. -/
def IsTransverseTo (l : Fin d → Circle → S) (G : Fin d → ℝ × ℝ → S) (g : ℝ → ℝ) : Prop :=
  ∀ i j σ θ, l i (Circle.exp σ) = G j (θ, g θ) →
    signedArea (curveVelocity (fun u => l i (Circle.exp u)) σ)
      (curveVelocity (fun u => G j (u, g u)) θ) ≠ 0

omit [RiemannSurface S] in
/-- Almost every height is transverse. -/
theorem exists_transverse_height (hl : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (l i))
    (hG : ∀ i, IsBand (G i)) (hG' : ∀ i, IsBand (G' i)) :
    ∃ c ∈ Ioo (1 / 8 : ℝ) (1 / 4), IsTransverseTo l G (fun _ => c) ∧
      IsTransverseTo l G' fun _ => c := by
  have key : ∀ {G : Fin d → ℝ × ℝ → S}, (∀ i, IsBand (G i)) →
      ∀ᵐ c : ℝ, |c| < 1 → IsTransverseTo l G fun _ => c := fun {G} hG => by
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j =>
      (hG j).ae_transverse_graph_add (g := fun _ => 0) contDiff_const (fun _ => rfl)
        ((hl i).comp contMDiff_circleExp)] with c hc hc1 i j σ θ he
    simp only [zero_add] at hc
    exact hc i j σ θ hc1 he
  obtain ⟨c, hc, h1, h2⟩ := (MeasureTheory.Measure.dense_of_ae
    ((key hG).and (key hG'))).inter_open_nonempty (Ioo (1 / 8) (1 / 4)) isOpen_Ioo
      ⟨3 / 16, by norm_num, by norm_num⟩
  have hc1 : |c| < 1 := abs_lt.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
  exact ⟨c, hc, h1 hc1, h2 hc1⟩

/-- Circles transverse to graphs cross them. -/
theorem IsTransverseTo.crosses (hl : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (l i))
    (hG : ∀ i, IsBand (G i)) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgp : Periodic g (2 * π))
    (hg1 : ∀ t, |g t| < 1) (h : IsTransverseTo l G g) :
    CurveFamily.Crosses l fun i => graphCircle (G i) g := by
  have hup : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle (G i) g) ∧
      ∀ t, graphCircle (G i) g (Circle.exp t) = G i (t, g t) := fun i =>
    isSmoothEmbedding_graph (hG i) hg hgp hg1
  intro i j s t hst
  obtain ⟨s, rfl⟩ := Circle.exp_surjective s
  obtain ⟨t, rfl⟩ := Circle.exp_surjective t
  refine im_velocity_ne_zero (hl i) (hup j).1.contMDiff fun h0 => ?_
  refine h i j s t (hst.trans ((hup j).2 t)) ?_
  rw [show (fun r => G j (r, g r)) = fun r => graphCircle (G j) g (Circle.exp r) from
    funext fun r => ((hup j).2 r).symm]
  simp only [signedArea] at h0 ⊢
  show (curveVelocity (fun r => l i (Circle.exp r)) s).re * _ -
    (curveVelocity (fun r => l i (Circle.exp r)) s).im * _ = 0
  linarith

/-- **Circles that climb slowly near a transverse height** are transverse, and they meet the given
circles near the crossings at this height. -/
theorem exists_forall_slowHeight (hl : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (l i))
    (hG : ∀ i, IsBand (G i)) {c : ℝ} (hc : |c| < 1 / 4) (h : IsTransverseTo l G fun _ => c)
    {U : Set S} (hU : IsOpen U)
    (hmem : ∀ i j σ θ, l i (Circle.exp σ) = G j (θ, c) → l i (Circle.exp σ) ∈ U) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ k ∈ Ioo (-ε₀) ε₀, IsSlowHeight c ε k ∧
      CurveFamily.Crosses l (fun i => graphCircle (G i) (slowHeight c ε k)) ∧
      ∀ i j, range (l i) ∩ range (graphCircle (G j) (slowHeight c ε k)) ⊆ U := by
  set g : ℝ × ℝ → ℝ → ℝ := fun u => slowHeight c u.1 u.2 with hg
  have hg0 : g (0, 0) = fun _ => c := funext fun t => by simp [hg, slowHeight]
  have hgc : Continuous fun p : (ℝ × ℝ) × ℝ => g p.1 p.2 := by
    simp only [hg, slowHeight]
    fun_prop
  have hgs : ∀ u, ContDiff ℝ ∞ (g u) := fun u =>
    contDiff_const.add (contDiff_const.mul (contDiff_const.sub Real.contDiff_cos))
  have hgp : ∀ u, Periodic (g u) (2 * π) := fun u t => by simp [hg, slowHeight]
  have hgd : Continuous fun p : (ℝ × ℝ) × ℝ => deriv (g p.1) p.2 := by
    have h1 : ∀ u t, deriv (g u) t = u.1 * Real.sin t := fun u t => by
      have := (((Real.hasDerivAt_cos t).const_sub u.2).const_mul u.1).const_add c
      exact Eq.trans this.deriv (by ring)
    simp only [h1]
    fun_prop
  have hls : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun σ => l i (Circle.exp σ) := fun i =>
    (hl i).comp contMDiff_circleExp
  have hlp : ∀ i, Periodic (fun σ => l i (Circle.exp σ)) (2 * π) := fun i σ => by
    simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]
  have key : ∀ᶠ u : ℝ × ℝ in 𝓝 (0, 0), ∀ i j, (∀ σ θ, l i (Circle.exp σ) = G j (θ, g u θ) →
      signedArea (curveVelocity (fun σ => l i (Circle.exp σ)) σ)
        (curveVelocity (fun t => G j (t, g u t)) θ) ≠ 0) ∧
      ∀ σ θ, l i (Circle.exp σ) = G j (θ, g u θ) → l i (Circle.exp σ) ∈ U := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => Eventually.and ?_ ?_
    · refine eventually_transverse_graph (hG j) (hls i) (hlp i) hgc hgd hgs hgp (fun t => ?_) ?_
      · rw [hg0]
        exact hc.trans (by norm_num)
      · rw [hg0]
        exact h i j
    · refine eventually_graph_mem (hG j) (hls i).continuous (hlp i) hgc hgp hU ?_
      rw [hg0]
      exact hmem i j
  obtain ⟨ε₁, hε₁, hnear⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨min ε₁ (min 1 ((1 / 4 - |c|) / 2)), lt_min hε₁ (lt_min one_pos (by linarith)),
    fun ε hε k hk => ?_⟩
  have hk' := abs_lt.2 hk
  have hs : IsSlowHeight c ε k := ⟨hε.1.le, by
    linarith [hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))],
    (hk'.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le⟩
  have hd : dist (ε, k) ((0, 0) : ℝ × ℝ) < ε₁ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos hε.1]
    exact max_lt (hε.2.trans_le (min_le_left _ _)) (hk'.trans_le (min_le_left _ _))
  have h1 := hnear hd
  have hlt : ∀ t, |slowHeight c ε k t| < 1 := fun t => hs.abs_height_lt (Real.abs_cos_le_one t)
  refine ⟨hs, IsTransverseTo.crosses hl hG (hgs (ε, k)) (hgp (ε, k)) hlt fun i j => (h1 i j).1,
    fun i j x => ?_⟩
  rintro ⟨⟨s, rfl⟩, t, ht⟩
  obtain ⟨σ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
  exact (h1 i j).2 σ θ (ht.symm.trans
    ((isSmoothEmbedding_graph (hG j) (hgs (ε, k)) (hgp (ε, k)) hlt).2 θ))

end FurtherProofs.ContactClass
