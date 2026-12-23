/-
The homeomorphism of a cell that solves the equation of the structures.
-/
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.ApproximateFixedPoint
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.CellCoefficient
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.DiscSolutions
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.ImageCorners
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.LimitEquation

/-!
# The fixed point

A function on the disc of a cell with values in the unit interval gives a complex structure there,
which a homeomorphism onto the unit disc makes standard.  The real part of the edge cover for the
images of the corners is again such a function.  This operator has approximate fixed points, and
their homeomorphisms have a limit, which solves the equation of the structures.

## Main results

* `FurtherProofs.BorderedCells.exists_approximation`: the approximate fixed points.
* `FurtherProofs.BorderedCells.exists_limit`: their limit.
* `FurtherProofs.BorderedCells.exists_solution`: it solves the equation of the structures.
-/

open Set Filter Metric HeegaardFloer BorderedFloer FloerTheory.BorderedNice
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherProofs.BorderedCells

/-- Functions whose values are averages of the values nearby of a sequence converging uniformly near
a point converge there too. -/
theorem tendsto_of_average {w F : ℕ → ℂ → ℝ} {K : ℕ → Set ℂ} {ε : ℕ → ℝ} {U : Set ℂ} {z : ℂ}
    {L : ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hK : ∀ᶠ a : ℕ × ℂ in atTop ×ˢ 𝓝 z, a.2 ∈ K a.1)
    (hw : ∀ n, ∀ x ∈ K n, ∀ δ, (∀ y ∈ U, dist y x < ε n → |F n y - F n x| ≤ δ) →
      |w n x - F n x| ≤ δ)
    (hF : Tendsto (fun a : ℕ × ℂ => F a.1 a.2) (atTop ×ˢ 𝓝 z) (𝓝 L)) :
    Tendsto (fun a : ℕ × ℂ => w a.1 a.2) (atTop ×ˢ 𝓝 z) (𝓝 L) := by
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  have h4 : 0 < δ / 4 := by positivity
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (Metric.tendsto_nhds.1 hF _ h4)
  obtain ⟨r, hr, hrq⟩ := Metric.eventually_nhds_iff_ball.1 hq
  have hε' : ∀ᶠ n in atTop, ε n < r / 2 := hε.eventually_lt_const (by positivity)
  filter_upwards [hK, (hp.and hε').prod_mk (ball_mem_nhds z (half_pos hr))] with a haK ha
  obtain ⟨⟨hpa, hεa⟩, haz⟩ := ha
  have haz' : dist a.2 z < r / 2 := haz
  have hx := hpq hpa (hrq a.2 (mem_ball.2 (by linarith)))
  have h1 := hw a.1 a.2 haK (δ / 2) fun y _ hy => by
    have hy' := hpq hpa (hrq y (mem_ball.2 (by linarith [dist_triangle y a.2 z])))
    rw [Real.dist_eq] at hx hy'
    have := abs_sub_le (F a.1 y) L (F a.1 a.2)
    rw [abs_sub_comm L] at this
    linarith
  rw [Real.dist_eq] at hx ⊢
  linarith [abs_sub_le (w a.1 a.2) (F a.1 a.2) L]

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} {C : Cell H x y ρs n}
  {J : H.StructureFamily} {V : Set H.Surface}

/-- **The approximate fixed points.** -/
theorem exists_approximation (hΦ : C.IsDiscParam C.param) (h0 : C.corner 0 = 0)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {K : Set ℂ}
    (hK : IsCompact K) (hKb : K ⊆ ball 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : ℂ → ℝ) (h : ℂ ≃ₜ ℂ), (∀ z, w z ∈ Icc (0 : ℝ) 1) ∧
      IsDiscSolution (cellCoefficient C.param J w) h ∧ ∀ x ∈ K, ∀ δ,
        (∀ y ∈ ball (0 : ℂ) 1, dist y x < ε →
          |(imageCover C (discMap h) (discMap h y)).re -
            (imageCover C (discMap h) (discMap h x)).re| ≤ δ) →
        |w x - (imageCover C (discMap h) (discMap h x)).re| ≤ δ := by
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := exists_norm_cellCoefficient_le hΦ hJ
  have hex : ∀ w : ℂ → ℝ, ContDiff ℝ ∞ w ∧ (∀ z, w z ∈ Icc (0 : ℝ) 1) →
      ∃ h : ℂ ≃ₜ ℂ, IsDiscSolution (cellCoefficient C.param J w) h := fun w hw =>
    exists_isDiscSolution hκ1 (contDiffOn_cellCoefficient hΦ hJ hw.1.contDiffOn fun z _ => hw.2 z)
      fun z hz => hκ w z hz (hw.2 z)
  have : Nonempty (ℂ ≃ₜ ℂ) := ⟨.refl ℂ⟩
  choose! sol hsol using hex
  have hhom : ∀ {w : ℂ → ℝ}, ContDiff ℝ ∞ w ∧ (∀ z, w z ∈ Icc (0 : ℝ) 1) → ∀ z ∈ ball (0 : ℂ) 1,
      discMap (sol w) z ∈ ball (0 : ℂ) 1 := fun hw z hz =>
    ((hsol _ hw).isDiscHomeo.mem_ball_iff z (ball_subset_closedBall hz)).2 hz
  obtain ⟨w, hws, hwm, hw⟩ := exists_approximate_fixedPoint hK hKb hε
    (T := fun w z => (imageCover C (discMap (sol w)) (discMap (sol w) z)).re)
    (fun w hw hw' z hz => by
      have hh := hsol w ⟨hw, hw'⟩
      obtain ⟨C', -, -, -, hc⟩ := exists_cell_imageCover h0 hh.isDiscHomeo (discMap_one hh.map_zero)
        (discMap_I hh.map_one) (discMap_neg_one _)
      exact Ioo_subset_Icc_self (hc.re_mem _ (hhom ⟨hw, hw'⟩ z hz)))
    fun w w₀ hw hw₀ hlim z hz => by
      have hh := hsol w₀ hw₀
      have hu := (tendstoUniformlyOn_isDiscSolution hκ0 hκ1 (fun n => hsol (w n) (hw n))
        (fun n z hz => hκ (w n) z hz ((hw n).2 z)) hh fun z hz =>
          tendsto_cellCoefficient hΦ hJ hz (fun n => (hw n).2 z) (hw₀.2 z) (hlim z)).1
      exact (Complex.continuous_re.tendsto _).comp (tendsto_imageCover h0 hh.isDiscHomeo
        (discMap_one hh.map_zero) (discMap_I hh.map_one) (discMap_neg_one _)
        (fun v hv => hu.tendsto_at hv) (hhom hw₀ z hz)
        (hu.tendsto_at (ball_subset_closedBall hz)))
  exact ⟨w, sol w, hwm, hsol w ⟨hws, hwm⟩, hw⟩

/-- **The limit of the approximate fixed points.**  The functions converge to the real part of the
edge cover, and the homeomorphisms with their inverses uniformly. -/
theorem exists_limit (hΦ : C.IsDiscParam C.param) (h0 : C.corner 0 = 0)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ∃ (w : ℕ → ℂ → ℝ) (h : ℕ → ℂ ≃ₜ ℂ) (g : ℂ ≃ₜ ℂ), (∀ n z, w n z ∈ Icc (0 : ℝ) 1) ∧
      (∀ n, IsDiscSolution (cellCoefficient C.param J (w n)) (h n)) ∧
      IsUpperMap g ∧ g 0 = 0 ∧ g 1 = 1 ∧
      TendstoUniformlyOn (fun n => discMap (h n).symm) (discMap g.symm) atTop (closedBall 0 1) ∧
      TendstoLocallyUniformlyOn w (fun z => (imageCover C (discMap g) (discMap g z)).re) atTop
        (ball 0 1) := by
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := exists_norm_cellCoefficient_le hΦ hJ
  have hr : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => Nat.one_div_pos_of_nat
  have hex := fun n : ℕ => exists_approximation hΦ h0 hJ (isCompact_closedBall 0 (1 - 1 / (n + 1)))
    (closedBall_subset_ball (by linarith [hr n])) (hr n)
  choose w h hw hh happ using hex
  obtain ⟨σ, g, hσ, hu, hg0, hg1, hθ, hη⟩ := exists_subseq_isDiscSolution hκ0 hκ1 hh
    fun n z hz => hκ (w n) z hz (hw n z)
  refine ⟨fun n => w (σ n), fun n => h (σ n), g, fun n => hw _, fun n => hh _, hu, hg0, hg1, hη, ?_⟩
  have hball : ∀ z ∈ ball (0 : ℂ) 1, discMap g z ∈ ball (0 : ℂ) 1 := fun z hz =>
    (hu.isDiscHomeo.mem_ball_iff z (ball_subset_closedBall hz)).2 hz
  rw [isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have hcont : ContinuousAt (fun z => (imageCover C (discMap g) (discMap g z)).re) z :=
    (Complex.continuous_re.tendsto _).comp (tendsto_imageCover h0 hu.isDiscHomeo (discMap_one hg0)
      (discMap_I hg1) (discMap_neg_one _) (fun v _ => tendsto_const_nhds) (hball z hz)
      (hu.isDiscHomeo.continuousOn.continuousAt
        (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)))
  refine ((hcont.tendsto.comp tendsto_snd).prodMk_nhds ?_).mono_right (nhds_le_uniformity _)
  have hz1 : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have hε : Tendsto (fun n => 1 / ((σ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
  refine tendsto_of_average (F := fun n z => (imageCover C (discMap (h (σ n)))
    (discMap (h (σ n)) z)).re) hε ?_ (fun n => happ (σ n)) ?_
  · obtain ⟨r, hr0, hr1⟩ := exists_between (mem_ball_zero_iff.1 hz)
    filter_upwards [(hε.eventually_lt_const (sub_pos.2 hr1)).prod_mk
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hr0))] with a ha
    have h2 : ‖a.2‖ < r := mem_ball_zero_iff.1 ha.2
    exact mem_closedBall_zero_iff.2 (by linarith [ha.1])
  · have hζ : Tendsto (fun a : ℕ × ℂ => discMap (h (σ a.1)) a.2) (atTop ×ˢ 𝓝 z)
        (𝓝 (discMap g z)) := by
      refine tendsto_comp_of_locally_uniform_limit_within (hu.isDiscHomeo.continuousOn z hz1)
        (tendsto_nhdsWithin_iff.2 ⟨tendsto_snd, ?_⟩) fun u hu => ⟨closedBall 0 1,
          self_mem_nhdsWithin, tendsto_fst.eventually (hθ u hu)⟩
      exact tendsto_snd.eventually
        (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
    exact (Complex.continuous_re.tendsto _).comp (tendsto_imageCover h0 hu.isDiscHomeo
      (discMap_one hg0) (discMap_I hg1) (discMap_neg_one _)
      (fun v hv => (hθ.tendsto_at hv).comp tendsto_fst) (hball z hz) hζ)

/-- **The fixed point**: a homeomorphism of the disc whose inverse is smooth inside and solves the
equation of the structures at the real part of the edge cover for the images of the corners. -/
theorem exists_solution (hΦ : C.IsDiscParam C.param) (h0 : C.corner 0 = 0)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ∃ g : ℂ ≃ₜ ℂ, IsUpperMap g ∧ g 0 = 0 ∧ g 1 = 1 ∧
      ContDiffOn ℝ ∞ (discMap g.symm) (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1,
        fderiv ℝ (discMap g.symm) z Complex.I =
          discStructure C.param J (imageCover C (discMap g) z).re (discMap g.symm z)
            (fderiv ℝ (discMap g.symm) z 1) := by
  obtain ⟨w, h, g, hw, hh, hu, hg0, hg1, hη, hlim⟩ := exists_limit hΦ h0 hJ
  obtain ⟨C', -, -, -, hcov⟩ := exists_cell_imageCover h0 hu.isDiscHomeo (discMap_one hg0)
    (discMap_I hg1) (discMap_neg_one _)
  exact ⟨g, hu, hg0, hg1, contDiffOn_discMap_symm_of_tendsto hΦ hJ hh (fun n z _ => hw n z) hu hη
    (Complex.reCLM.contDiff.comp_contDiffOn
      ((hcov.differentiableOn.contDiffOn isOpen_ball).restrict_scalars ℝ))
    (fun z hz => Ioo_subset_Icc_self (hcov.re_mem z hz)) hlim⟩

end FurtherProofs.BorderedCells
