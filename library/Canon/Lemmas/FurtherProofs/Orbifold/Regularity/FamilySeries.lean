/-
Series of smooth families of sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Continuity
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.DiagonalBound
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Series
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SeriesGradient

/-!
# Series of smooth families

A smooth family of sections along a line in the space of parameters is a section on the cylinder.
A series of smooth families is smooth if the derivatives of these sections have summable bounds.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsSmoothFamily.continuous_orderSize`: the derivatives
  of a family are continuous.
* `FurtherProofs.Orbifold.MetricBundle.IsSmoothFamily.exists_orderSize_line_le`: bounds along
  lines.
* `FurtherProofs.Orbifold.MetricBundle.isSmoothFamily_tsum`: series.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold Filter

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {V : Type*} [NormedAddCommGroup V]

/-- The derivatives of a function of a parameter and a point on the diagonal are derivatives along
a line in the space of parameters. -/
private theorem norm_iteratedFDeriv_diagonal_le [NormedSpace ℝ V] {g : P × E → V}
    (hg : ContDiff ℝ ∞ g) (p v : P) (y η : E) (m : ℕ) (hη : ‖η‖ ≤ 1) :
    ‖iteratedFDeriv ℝ m g (p, y) fun _ => (v, η)‖ ≤
      ‖iteratedFDeriv ℝ m (fun z : ℝ × E => g (p + z.1 • v, z.2)) (0, y)‖ := by
  let L : ℝ × E →L[ℝ] P × E :=
    (ContinuousLinearMap.toSpanSingleton ℝ v).prodMap (ContinuousLinearMap.id ℝ E)
  have h1 : (fun z : ℝ × E => g (p + z.1 • v, z.2)) = (fun w => g ((p, 0) + w)) ∘ L :=
    funext fun z => congrArg g (Prod.ext rfl (zero_add z.2).symm)
  have h2 : ContDiff ℝ ∞ fun w => g ((p, 0) + w) := hg.comp (contDiff_const.add contDiff_id)
  have h3 : iteratedFDeriv ℝ m g (p, y) (fun _ => (v, η)) =
      iteratedFDeriv ℝ m (fun z : ℝ × E => g (p + z.1 • v, z.2)) (0, y) fun _ => (1, η) := by
    rw [h1, L.iteratedFDeriv_comp_right h2 _ (by exact_mod_cast le_top),
      iteratedFDeriv_comp_add_left]
    simp [L]
  rw [h3]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ?_
  simp [Prod.norm_def, hη]

variable [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}

/-- **Series of smooth families** over a manifold. -/
theorem InstantonKnot.MetricBundle.isSmoothFamily_tsum [FiniteDimensional ℝ P] {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : InstantonKnot.MetricFrame I M n}
    {F : InstantonKnot.MetricBundle T V} {u : ℕ → P → M → V}
    (hu : ∀ i, F.IsSmoothFamily univ (u i))
    (h : ∀ (m : ℕ) (K : Set M) (r : ℝ), IsCompact K → ∃ c : ℕ → ℝ≥0∞, ∑' i, c i ≠ ⊤ ∧
      ∀ i, ∀ p v : P, ‖p‖ ≤ r → ‖v‖ ≤ 1 → ∀ x ∈ K,
        F.cylinder.orderSize m (fun q : ℝ × M => u i (p + q.1 • v) q.2) (0, x) ≤ c i) :
    F.IsSmoothFamily univ fun p x => ∑' i, u i p x := by
  rintro k ⟨p₀, x₀⟩ ⟨-, hx₀⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  obtain ⟨θ, hθ, hθk, hθx⟩ := exists_contMDiff_mem I (T.isOpen_source k) hx₀
  set φ := extChartAt I x₀
  set G : ℕ → P × E → V := fun i z => F.read k (u i z.1) (θ z.2)
  have hG (i : ℕ) : ContDiff ℝ ∞ (G i) := contMDiff_iff_contDiff.1 fun z =>
    (((hu i k).contMDiffAt ((isOpen_univ.prod (T.isOpen_source k)).mem_nhds
      ⟨mem_univ z.1, hθk z.2⟩)).comp z (f := fun z : P × E => (z.1, θ z.2))
        (contDiff_fst.contMDiff.prodMk (hθ.comp contDiff_snd.contMDiff)).contMDiffAt)
  have h1 : ContDiffAt ℝ ∞ (fun z => ∑' i, G i z) (p₀, φ x₀) := by
    refine contDiffAt_tsum hG one_pos fun m => ?_
    have hΘ : ContMDiff 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) ∞ fun z : ℝ × E => (z.1, θ z.2) :=
      contDiff_fst.contMDiff.prodMk (hθ.comp contDiff_snd.contMDiff)
    obtain ⟨C, hC⟩ := exists_enorm_iteratedFDeriv_read_comp_le (T := T.cylinder) (k := k)
      F.cylinder hΘ (K := {0} ×ˢ Metric.closedBall (φ x₀) 1)
        (isCompact_singleton.prod (isCompact_closedBall _ _)) (fun z _ => hθk z.2) m
    obtain ⟨c, hc, hle⟩ := h m (θ '' Metric.closedBall (φ x₀) 1) (‖p₀‖ + 1)
      ((isCompact_closedBall _ _).image hθ.continuous)
    refine ⟨fun i => (2 * m) ^ m * (C * (c i).toReal),
      ((ENNReal.summable_toReal hc).mul_left _).mul_left _, fun i z hz => ?_⟩
    rw [← ball_prod_same, mem_prod, Metric.mem_ball, Metric.mem_ball] at hz
    refine norm_iteratedFDeriv_le_of_diagonal ((hG i).contDiffAt.of_le (by exact_mod_cast le_top))
      fun w hw => ?_
    refine (norm_iteratedFDeriv_diagonal_le (hG i) z.1 w.1 z.2 w.2 m
      ((norm_snd_le w).trans hw)).trans ?_
    have h2 : F.cylinder.IsSmooth fun q : ℝ × M => u i (z.1 + q.1 • w.1) q.2 :=
      isSmoothFamily_univ_iff.1 ((hu i).comp_param (φ := fun t : ℝ => z.1 + t • w.1)
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn (mapsTo_univ _ _))
    have h3 := (hC _ h2 (0, z.2) ⟨rfl, hz.2.le⟩ m le_rfl).trans (mul_le_mul' le_rfl
      (hle i z.1 w.1 (by
        have := norm_le_norm_add_norm_sub' z.1 p₀
        rw [dist_eq_norm] at hz
        linarith [hz.1]) ((norm_fst_le w).trans hw) _ (mem_image_of_mem _ hz.2.le)))
    rw [← ENNReal.coe_toNNReal (ENNReal.ne_top_of_tsum_ne_top hc i), ← ENNReal.coe_mul,
      enorm_le_coe] at h3
    exact h3
  refine ((contMDiffAt_iff_contDiffAt.2 h1).comp (p₀, x₀) (f := fun z : P × M => (z.1, φ z.2))
    (contMDiffAt_fst.prodMk_space ((contMDiffAt_extChartAt (I := I) (x := x₀) (n := ∞)).comp _
      contMDiffAt_snd))).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually hθx] with z hz
  simp only [Function.comp_apply, G, hz]
  exact (F.turn k z.2).toContinuousLinearEquiv.map_tsum

namespace Orbifold.MetricBundle

open OrbifoldSpace

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X n}
  {F : MetricBundle T V} {f : P → X → V}

/-- The derivatives of a smooth family are continuous in the parameter and the point. -/
theorem IsSmoothFamily.continuous_orderSize (hf : F.IsSmoothFamily univ f) (m : ℕ) :
    Continuous fun z : P × X => F.orderSize m (f z.1) z.2 := by
  have h : IsOpenQuotientMap (Prod.map id proj : P × Cover I X → P × X) :=
    IsOpenQuotientMap.id.prodMap ⟨fun x => ⟨lift x, proj_lift x⟩, continuous_proj, isOpenMap_proj⟩
  have h1 := InstantonKnot.MetricBundle.IsSmoothFamily.continuousOn_orderSize isOpen_univ hf m
  rw [univ_prod_univ, continuousOn_univ] at h1
  rw [h.isQuotientMap.continuous_iff]
  exact h1.congr fun z => ((hf.isSmooth (mem_univ z.1)).orderSize_proj m z.2).symm

omit [I.Boundaryless] [FiniteDimensional ℝ V] in
/-- A smooth family along a line in the space of parameters. -/
theorem IsSmoothFamily.isSmooth_line (hf : F.IsSmoothFamily univ f) (p v : P) :
    F.cylinder.IsSmooth fun q : ℝ × X => f (p + q.1 • v) q.2 :=
  InstantonKnot.MetricBundle.isSmoothFamily_univ_iff.1 (hf.comp_param (φ := fun t : ℝ => p + t • v)
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn (mapsTo_univ _ _))

variable [FiniteDimensional ℝ P]

/-- **Bounds of the derivatives along lines** in the space of parameters. -/
theorem IsSmoothFamily.exists_orderSize_line_le [CompactSpace X] (hf : F.IsSmoothFamily univ f)
    (m : ℕ) (r : ℝ) : ∃ S : ℝ≥0, ∀ p v : P, ‖p‖ ≤ r → ‖v‖ ≤ 1 → ∀ x,
      F.cylinder.orderSize m (fun q : ℝ × X => f (p + q.1 • v) q.2) (0, x) ≤ S := by
  have h0 : ContMDiff (𝓘(ℝ, P × P).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, P).prod I) ∞
      fun w : (P × P) × (ℝ × Cover I X) => (w.1.1 + w.2.1 • w.1.2, w.2.2) :=
    ((contDiff_fst.contMDiff.comp contMDiff_fst).add ((contMDiff_fst.comp contMDiff_snd).smul
      (contDiff_snd.contMDiff.comp contMDiff_fst))).prodMk (contMDiff_snd.comp contMDiff_snd)
  have h1 : F.cylinder.IsSmoothFamily univ fun (z : P × P) (q : ℝ × X) => f (z.1 + q.1 • z.2) q.2 :=
    fun k => (hf k).comp h0.contMDiffOn fun w hw => ⟨mem_univ _, hw.2⟩
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  set K : Set ((P × P) × (ℝ × X)) :=
    (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 1) ×ˢ ({0} ×ˢ univ)
  have hK : IsCompact K := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod
    (isCompact_singleton.prod isCompact_univ)
  have h2 {p v : P} {x : X} (hp : ‖p‖ ≤ r) (hv : ‖v‖ ≤ 1) : ((p, v), ((0 : ℝ), x)) ∈ K :=
    ⟨⟨mem_closedBall_zero_iff.2 hp, mem_closedBall_zero_iff.2 hv⟩, rfl, mem_univ x⟩
  rcases K.eq_empty_or_nonempty with h3 | h3
  · exact ⟨0, fun p v hp hv x => absurd (h2 (x := x) hp hv) (h3 ▸ notMem_empty _)⟩
  · obtain ⟨z, -, hz⟩ := hK.exists_isMaxOn h3 (h1.continuous_orderSize m).continuousOn
    exact ⟨(F.cylinder.orderSize m (fun q : ℝ × X => f (z.1.1 + q.1 • z.1.2) q.2) z.2).toNNReal,
      fun p v hp hv x => (hz (h2 hp hv)).trans_eq
        (ENNReal.coe_toNNReal (F.cylinder.orderSize_ne_top _ m z.2)).symm⟩

/-- **Series of smooth families**, whose derivatives along lines in the space of parameters have
summable bounds. -/
theorem isSmoothFamily_tsum {u : ℕ → P → X → V} (hu : ∀ i, F.IsSmoothFamily univ (u i))
    (h : ∀ (m : ℕ) (K : Set X) (r : ℝ), IsCompact K → ∃ c : ℕ → ℝ≥0∞, ∑' i, c i ≠ ⊤ ∧
      ∀ i, ∀ p v : P, ‖p‖ ≤ r → ‖v‖ ≤ 1 → ∀ x ∈ K,
        F.cylinder.orderSize m (fun q : ℝ × X => u i (p + q.1 • v) q.2) (0, x) ≤ c i) :
    F.IsSmoothFamily univ fun p x => ∑' i, u i p x :=
  InstantonKnot.MetricBundle.isSmoothFamily_tsum hu fun m K r hK => by
    obtain ⟨c, hc, hle⟩ := h m _ r (hK.image continuous_proj)
    refine ⟨c, hc, fun i p v hp hv y hy => ?_⟩
    have h1 := ((hu i).isSmooth_line p v).orderSize_proj m ((0, y) : ℝ × Cover I X)
    exact h1.symm.trans_le (hle i p v hp hv _ (mem_image_of_mem _ hy))

end Orbifold.MetricBundle

end FurtherProofs
