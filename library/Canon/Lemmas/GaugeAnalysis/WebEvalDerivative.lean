/-
The derivative of a cylinder function in the connection, as integrals over the solid tori.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Prod
import Canon.Lemmas.GaugeAnalysis.WebCarriedWeight
import Canon.Lemmas.GaugeAnalysis.WebTimeCut

/-!
# The derivative of a cylinder function

Near a parameter of a smooth family of connections the derivative of a cylinder function in the
direction of a one-form is a finite sum of integrals over the solid tori of pairings of the form
with smooth weights, each with compact support in a time band around a period and the open disc.

## Main results

* `GaugeAnalysis.hasDerivAt_eval`: differentiation under the integral.
* `GaugeAnalysis.exists_eval_derivative`: the derivative as integrals over the tori.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S U w : Set M} {A : BifoldAtlas n I M S}
  {P : BifoldBundle A}

/-- A product that is continuous on an open set and vanishes off a compact subset of it is
continuous. -/
theorem continuous_of_eq_zero_off {X : Type*} [TopologicalSpace X] [T2Space X] {f : X → ℝ}
    {O C : Set X} (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O) (hf : ContinuousOn f O)
    (h0 : ∀ x ∉ C, f x = 0) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ O
  · exact hf.continuousAt (hO.mem_nhds hx)
  · exact continuousAt_const.congr (eventually_of_mem
      (hC.isClosed.isOpen_compl.mem_nhds fun h => hx (hCO h)) fun y hy => (h0 y hy).symm)

variable {D : CylinderDatum A U w} {L : SpinLift P (U \ (S ∪ w))}

/-- **Differentiation under the integral of a cylinder function.** -/
theorem hasDerivAt_eval {B b : FrameOneForm A} (hB : P.IsConnection B) (hb : P.IsOneForm b) :
    HasDerivAt (fun s : ℝ => D.eval L (B + s • b))
      (∫ y, deriv (fun s : ℝ => D.value L (B + s • b) y) 0 * D.μ y) 0 := by
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  set G : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun x => D.value L (B + x.1 • b) x.2 * D.μ x.2
    with hGdef
  have hG0 : ∀ x : ℝ × EuclideanSpace ℝ (Fin 2), r ≤ ‖x.2‖ → G x = 0 := fun x hx => by
    simp [G, hμ x.2 hx]
  have hG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : ‖x.2‖ < 1
    · exact (contDiffAt_value (isConnection_line hB hb) (isSmoothFormFamily_line hB hb) x.1
        hx).mul (D.contDiff_μ.contDiffAt.comp x contDiffAt_snd)
    · refine contDiffAt_const.congr_of_eventuallyEq (f₁ := G) (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [(continuous_norm.comp continuous_snd).continuousAt.eventually
        (eventually_ge_nhds (show r < ‖x.2‖ from hr.trans_le (le_of_not_gt hx)))] with x' hx'
      exact hG0 x' hx'
  set G' : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun x => fderiv ℝ G x (1, 0)
  have hG'c : Continuous G' := (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have hline : ∀ s y, HasDerivAt (fun s' : ℝ => G (s', y)) (G' (s, y)) s := fun s y =>
    HasFDerivAt.comp_hasDerivAt (f := fun s' : ℝ => (s', y)) s
      ((hG.differentiable (by simp)) (s, y)).hasFDerivAt
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))
  have hG'0 : ∀ s y, r ≤ ‖y‖ → G' (s, y) = 0 := fun s y hy =>
    (hline s y).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s' => hG0 (s', y) hy))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    r)).exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1 ×ˢ _) hG'c.continuousOn
  have hcs : ∀ s : ℝ, Integrable (fun y => G (s, y)) := fun s =>
    (hG.continuous.comp (Continuous.prodMk_right s)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall 0 r) fun y hy =>
        hG0 (s, y) (le_of_lt (by simpa [Metric.mem_closedBall] using hy)))
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s y => G (s, y)) (F' := fun s y => G' (s, y)) (x₀ := (0 : ℝ))
    (bound := (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r).indicator fun _ => C)
    (Metric.ball_mem_nhds 0 one_pos) (Eventually.of_forall fun s => (hcs s).1) (hcs 0)
    (hG'c.comp (Continuous.prodMk_right 0)).aestronglyMeasurable
    (Eventually.of_forall fun y s hs => by
      by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r
      · rw [indicator_of_mem hy]
        refine hC (s, y) ⟨?_, hy⟩
        have := abs_lt.1 (by simpa [Real.dist_eq] using hs : |s| < 1)
        exact ⟨this.1.le, this.2.le⟩
      · rw [indicator_of_notMem hy,
          hG'0 s y (le_of_lt (by simpa [Metric.mem_closedBall] using hy)), norm_zero])
    ((integrable_indicator_iff measurableSet_closedBall).2
      (continuousOn_const.integrableOn_compact (isCompact_closedBall 0 r)))
    (Eventually.of_forall fun y s _ => hline s y)
  refine hd.2.congr_deriv (integral_congr_ae (Eventually.of_forall fun y => ?_))
  simp only
  rw [← deriv_mul_const_field]
  exact (hline 0 y).deriv.symm

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Bf : Z → FrameOneForm A}

namespace HolonomyFamily

variable {z₀ : Z} {y₀ : EuclideanSpace ℝ (Fin 2)} (h : HolonomyFamily D L Bf z₀ y₀) {z : Z}
  {b : FrameOneForm A} (hb : P.IsOneForm b)

include hb in
/-- The pairings with the carried weights are continuous. -/
theorem continuousOn_loopPairing (k : Fin D.l) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
        loopPairing (fun r => D.q k r p.2) (h.weight k z p) b p.1)
      {p | p.1 ∈ Ioo h.a h.b ∧ (z, p.2) ∈ h.dom} := by
  rintro p₀ ⟨hp₁, hp₂⟩
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨i, x, hx, hix⟩ :=
    exists_isRegularPoint A (D.regular_q k p₀.1 p₀.2 (h.norm_lt _ hp₂).le)
  obtain ⟨V, τ, hVo, hxV, hVreg, himo, hτ, hτs⟩ := exists_chartInverse A hx
  set q : ℝ × EuclideanSpace ℝ (Fin 2) → M := fun p => D.q k p.1 p.2
  have hqx : q p₀ ∈ A.chart i '' V := ⟨x, hxV, hix⟩
  set γ : ℝ × EuclideanSpace ℝ (Fin 2) → Coord n := fun p => τ (q p)
  set O := q ⁻¹' (A.chart i '' V)
  have hO : IsOpen O := himo.preimage (D.contMDiff_q k).continuous
  have hγ : ∀ p ∈ O, ContDiffAt ℝ ∞ γ p ∧ A.IsRegularPoint i (γ p) ∧ A.chart i (γ p) = q p :=
    fun p hp => by
      refine ⟨contMDiffAt_iff_contDiffAt.1 ((hτs.contMDiffAt (himo.mem_nhds hp)).comp p
        (D.contMDiff_q k p)), ?_⟩
      obtain ⟨r, hr, hrp⟩ := hp
      simp only [γ, ← hrp, hτ r hr]
      exact ⟨hVreg hr, trivial⟩
  set O' := O ∩ {p : ℝ × EuclideanSpace ℝ (Fin 2) | p.1 ∈ Ioo h.a h.b ∧ (z, p.2) ∈ h.dom}
  have hO' : IsOpen O' := hO.inter ((isOpen_Ioo.preimage continuous_fst).inter
    (h.isOpen_dom.preimage (continuous_const.prodMk continuous_snd)))
  have hev : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      loopPairing (fun r => D.q k r p.2) (h.weight k z p) b p.1) =ᶠ[𝓝 p₀]
        fun p => innerEnd (h.weight k z p i (γ p))
          (formPotential b i (γ p) (fderiv ℝ γ p (1, 0))) := by
    filter_upwards [hO'.mem_nhds ⟨hqx, hp₁, hp₂⟩] with p hp
    have hs : HasDerivAt (fun r => γ (r, p.2)) (fderiv ℝ γ p (1, 0)) p.1 :=
      HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, p.2)) p.1
        (((hγ p hp.1).1.differentiableAt (by simp)).hasFDerivAt)
        ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
    rw [← hs.deriv, loopPairing_eq hb (fun i' j x' y' hx' hy' hix' hjy =>
        h.weight_change k hp.2.2 (Ioo_subset_Icc_self hp.2.1) hx' hy' hix' hjy)
      (δ := fun r => γ (r, p.2))
      (((hγ p hp.1).1.comp p.1 (f := fun r => (r, p.2))
        (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp))]
    filter_upwards [(hO.preimage (continuous_id.prodMk continuous_const)).mem_nhds
      (show (p.1, p.2) ∈ O from hp.1)] with r hr
    exact (hγ _ hr).2
  refine ContinuousAt.congr ?_ hev.symm
  have hw : ContinuousAt (fun p => h.weight k z p i (γ p)) p₀ :=
    (h.contDiffAt_weight k (δ := fun r => γ r.2) (r₀ := (z, p₀)) hp₁ hp₂
      (ContDiffAt.comp (f := Prod.snd) (z, p₀) (hγ p₀ hqx).1 contDiffAt_snd)
      ((continuous_snd.tendsto' (z, p₀) p₀ rfl).eventually
        (eventually_of_mem (hO.mem_nhds hqx) fun p hp => (hγ p hp).2))).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
  have hf : ContinuousAt (fun p => formPotential b i (γ p)) p₀ :=
    (((contDiffOn_formPotential (B := fun _ => b) (f := id) (hb.1 i)).continuousOn.continuousAt
      ((A.isOpen_domain i).mem_nhds (hγ p₀ hqx).2.1.1))).comp
        (x := p₀) (f := γ) (hγ p₀ hqx).1.continuousAt
  have hd : ContinuousAt (fun p => fderiv ℝ γ p (1, 0)) p₀ :=
    (((hγ p₀ hqx).1.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply continuousAt_const
  exact ContinuousAt.comp (g := fun q : End3 × End3 => innerEnd q.1 q.2)
    (f := fun p => (h.weight k z p i (γ p), formPotential b i (γ p) (fderiv ℝ γ p (1, 0))))
    continuous_innerEnd.continuousAt (hw.prodMk (hf.clm_apply hd))

variable (hBc : ∀ z, P.IsConnection (Bf z))

include hb hBc in
/-- The derivative of the value as an integral of the cut pairings. -/
theorem deriv_value {y : EuclideanSpace ℝ (Fin 2)} (hz : (z, y) ∈ h.dom) {η η₀ : ℝ}
    (hη₀ : ∀ k k' t, |t| ≤ η₀ → D.q k t y = D.q k' t y) (hη : 0 < η) (hηπ : η ≤ Real.pi)
    (hηη₀ : η < η₀) (ha : h.a < -η) (hb' : 2 * Real.pi + η < h.b) :
    deriv (fun s : ℝ => D.value L (Bf z + s • b) y) 0 = ∫ t, timeCut η t *
      ∑ k, loopPairing (fun r => D.q k r y) (h.weight k z (t, y)) b t := by
  have h2π := Real.two_pi_pos
  have hc : ∀ k, ContinuousOn (fun t => loopPairing (fun r => D.q k r y) (h.weight k z (t, y)) b t)
      (Icc (-η) (2 * Real.pi + η)) := fun k =>
    (h.continuousOn_loopPairing hb k (z := z)).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun t ht => ⟨⟨by simpa using lt_of_lt_of_le ha ht.1, by simpa using lt_of_le_of_lt ht.2 hb'⟩,
        hz⟩
  rw [integral_timeCut_mul hη hηπ (continuousOn_finsetSum _ fun k _ => hc k) fun t ht =>
      h.sum_loopPairing_add_two_pi hBc hz hb hη₀ ((abs_le.2 ⟨ht.1, ht.2⟩).trans_lt hηη₀)
        (by linarith [ht.1]) (by linarith [ht.2]),
    intervalIntegral.integral_finsetSum fun k _ => ((hc k).mono
      (Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc h2π.le]
  exact (hasDerivAt_value D L (hBc z) hb (h.norm_lt _ hz).le (h.regular_base _ hz)
    (h.piece_mem _ hz) (fun k => h.chart_base _ hz k)
    (fun k => ((h.isFamily k).1 _ hz).1.mono h.a_neg.le h.lt_b.le)
    (fun k => h.transport_base k _ hz) fun k => h.isSpin k _ hz).deriv

include hb hBc in
/-- **The derivative of the value against a density**, as integrals over the tori. -/
theorem integral_deriv_value_mul {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hUd : ∀ y ∈ U, (z, y) ∈ h.dom) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : Continuous ψ)
    (hψc : IsCompact (tsupport ψ)) (hψU : tsupport ψ ⊆ U) {η η₀ : ℝ}
    (hη₀ : ∀ k k' t y, |t| ≤ η₀ → ‖y‖ ≤ 1 → D.q k t y = D.q k' t y) (hη : 0 < η)
    (hηπ : η ≤ Real.pi) (hηη₀ : η < η₀) (ha : h.a < -η) (hb' : 2 * Real.pi + η < h.b) :
    Integrable (fun y => deriv (fun s : ℝ => D.value L (Bf z + s • b) y) 0 * ψ y) ∧
      ∫ y, deriv (fun s : ℝ => D.value L (Bf z + s • b) y) 0 * ψ y =
        ∑ k, ∫ p : ℝ × EuclideanSpace ℝ (Fin 2), timeCut η p.1 * ψ p.2 *
          loopPairing (fun r => D.q k r p.2) (h.weight k z p) b p.1 := by
  set F : Fin D.l → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun k p =>
    timeCut η p.1 * ψ p.2 * loopPairing (fun r => D.q k r p.2) (h.weight k z p) b p.1 with hFdef
  set C : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := Icc (-η) (2 * Real.pi + η) ×ˢ tsupport ψ
  have hC : IsCompact C := isCompact_Icc.prod hψc
  have hF0 : ∀ k, ∀ p ∉ C, F k p = 0 := fun k p hp => by
    by_cases h1 : p.1 ∈ Icc (-η) (2 * Real.pi + η)
    · simp [F, image_eq_zero_of_notMem_tsupport fun h2 => hp ⟨h1, h2⟩]
    · simp [F, timeCut_eq_zero hη fun h' => h1 (Ioo_subset_Icc_self h')]
  have hFc : ∀ k, Continuous (F k) := fun k =>
    continuous_of_eq_zero_off (isOpen_Ioo.prod hU) hC
      (fun p hp => ⟨⟨ha.trans_le hp.1.1, hp.1.2.trans_lt hb'⟩, hψU hp.2⟩)
      ((((contDiff_timeCut η).continuous.comp continuous_fst).mul
          (hψ.comp continuous_snd)).continuousOn.mul
        ((h.continuousOn_loopPairing hb k).mono fun p hp => ⟨hp.1, hUd _ hp.2⟩))
      (hF0 k)
  have hFi : ∀ k, Integrable (F k)
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := fun k =>
    (hFc k).integrable_of_hasCompactSupport (HasCompactSupport.intro hC (hF0 k))
  have hpi : ∀ k, Integrable fun y => ∫ t, F k (t, y) := fun k => (hFi k).integral_prod_right
  have hy' : (fun y => deriv (fun s : ℝ => D.value L (Bf z + s • b) y) 0 * ψ y) =
      fun y => ∑ k, ∫ t, F k (t, y) := funext fun y => by
    rw [← integral_finsetSum _ fun k _ => ?_]
    swap
    · exact ((hFc k).comp (Continuous.prodMk_left y)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (K := Icc (-η) (2 * Real.pi + η)) isCompact_Icc fun t ht =>
          hF0 k (t, y) fun hc => ht hc.1)
    by_cases hy : y ∈ tsupport ψ
    · have hyd := hUd _ (hψU hy)
      rw [h.deriv_value hb hBc hyd (fun k k' t ht => hη₀ k k' t y ht (h.norm_lt _ hyd).le) hη hηπ
        hηη₀ ha hb', mul_comm, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [F, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
      refine (integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)).symm
      exact Finset.sum_eq_zero fun k _ => hF0 k (t, y) fun hc => hy hc.2
  rw [hy']
  refine ⟨integrable_finsetSum _ fun k _ => hpi k, ?_⟩
  rw [integral_finsetSum _ fun k _ => hpi k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.volume_eq_prod]
  exact (integral_prod_symm _ (hFi k)).symm

end HolonomyFamily

variable [FiniteDimensional ℝ Z] (hBc : ∀ z, P.IsConnection (Bf z))
  (hBs : IsSmoothFormFamily Bf)

/-- A density on the disc split along finitely many open sets that cover its support. -/
theorem exists_pieces {ι : Type*} [Fintype ι] {μ : EuclideanSpace ℝ (Fin 2) → ℝ} {r : ℝ}
    (hμs : ContDiff ℝ ∞ μ) (hμ : ∀ y, r ≤ ‖y‖ → μ y = 0)
    {U : ι → Set (EuclideanSpace ℝ (Fin 2))} (hU : ∀ a, IsOpen (U a))
    (hcov : Metric.closedBall 0 r ⊆ ⋃ a, U a) :
    ∃ ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ, (∀ a, ContDiff ℝ ∞ (ψ a) ∧
      IsCompact (tsupport (ψ a)) ∧ tsupport (ψ a) ⊆ U a) ∧ ∀ y, ∑ a, ψ a y = μ y := by
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Metric.isClosed_closedBall U hU hcov
  refine ⟨fun a y => f a y * μ y, fun a => ⟨(f a).contMDiff.contDiff.mul hμs, ?_,
    (tsupport_mul_subset_left (f := fun y => f a y) (g := μ)).trans (hf a)⟩, fun y => ?_⟩
  · refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r).of_isClosed_subset
      (isClosed_tsupport _) ((tsupport_mul_subset_right (f := fun y => f a y) (g := μ)).trans
        (closure_minimal (fun y hy => mem_closedBall_zero_iff.2 (not_lt.1 fun hlt =>
          Function.mem_support.1 hy (hμ y hlt.le))) Metric.isClosed_closedBall))
  · rw [← Finset.sum_mul]
    by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r
    · rw [← finsum_eq_sum_of_fintype, f.sum_eq_one hy, one_mul]
    · rw [hμ y (le_of_lt (by simpa [Metric.mem_closedBall] using hy)), mul_zero]

include hBc hBs in
/-- **The derivative of a cylinder function as integrals over the tori**, near a parameter of a
smooth family of connections. -/
theorem exists_eval_derivative (D : CylinderDatum A U w) (L : SpinLift P (U \ (S ∪ w))) (z₀ : Z) :
    ∃ (N : ℕ) (Z₀ : Set Z) (O : Fin N → Set (ℝ × EuclideanSpace ℝ (Fin 2)))
      (ρ : Fin N → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
      (Φ : Fin N → Fin D.l → Z → ℝ × EuclideanSpace ℝ (Fin 2) → A.Index → Coord n → End3),
      IsOpen Z₀ ∧ z₀ ∈ Z₀ ∧
      (∀ a, IsOpen (O a) ∧ (∀ p ∈ O a, ‖p.2‖ < 1) ∧ ContDiff ℝ ∞ (ρ a) ∧
        HasCompactSupport (ρ a) ∧ tsupport (ρ a) ⊆ O a) ∧
      (∀ a k z p i x, star (Φ a k z p i x) = -Φ a k z p i x) ∧
      (∀ a k, ∀ z ∈ Z₀, ∀ p ∈ O a, ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y →
        A.chart i x = D.q k p.1 p.2 → A.chart j y = D.q k p.1 p.2 →
          Φ a k z p j y = P.transition i j x y * Φ a k z p i x * star (P.transition i j x y)) ∧
      (∀ a k i (δ : Z × (ℝ × EuclideanSpace ℝ (Fin 2)) → Coord n) r₀, r₀.1 ∈ Z₀ → r₀.2 ∈ O a →
        ContDiffAt ℝ ∞ δ r₀ →
        (∀ᶠ r in 𝓝 r₀, A.IsRegularPoint i (δ r) ∧ A.chart i (δ r) = D.q k r.2.1 r.2.2) →
          ContDiffAt ℝ ∞ (fun r => Φ a k r.1 r.2 i (δ r)) r₀) ∧
      ∀ z ∈ Z₀, ∀ b, P.IsOneForm b → HasDerivAt (fun s : ℝ => D.eval L (Bf z + s • b))
        (∑ a, ∑ k, ∫ p, ρ a p * loopPairing (fun r => D.q k r p.2) (Φ a k z p) b p.1) 0 := by
  classical
  rcases Nat.eq_zero_or_pos D.l with hl | hl
  · have : IsEmpty (Fin D.l) := by rw [hl]; infer_instance
    refine ⟨0, univ, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, isOpen_univ, trivial,
      fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun z _ b hb => ?_⟩
    have he : ∀ (s : ℝ) y, D.value L (Bf z + s • b) y = D.value L (Bf z) y := fun s y => by
      have he : D.IsValue L (Bf z + s • b) y = D.IsValue L (Bf z) y := by
        ext v
        simp only [CylinderDatum.IsValue, IsEmpty.forall_iff]
      unfold CylinderDatum.value
      generalize D.IsValue L (Bf z + s • b) y = ok at he ⊢
      subst he
      rfl
    simp only [CylinderDatum.eval, he, Finset.univ_eq_empty, Finset.sum_empty]
    exact hasDerivAt_const _ _
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  obtain ⟨η₀, hη₀, hq₀⟩ := exists_near_base D
  set K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r
  set h : ∀ y : K, HolonomyFamily D L Bf z₀ y.1 := fun y => Classical.choice
    (exists_holonomyFamily hBc hBs z₀ ((mem_closedBall_zero_iff.1 y.2).trans_lt hr) hl)
  have hbox : ∀ y : K, ∃ Zy : Set Z, ∃ Uy : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen Zy ∧ IsOpen Uy ∧ z₀ ∈ Zy ∧ y.1 ∈ Uy ∧ Zy ×ˢ Uy ⊆ (h y).dom := fun y =>
    isOpen_prod_iff.1 (h y).isOpen_dom z₀ y.1 (h y).mem_dom
  choose Zy Uy hZy hUy hzy hyy hsub using hbox
  obtain ⟨T, hT⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r).elim_finite_subcover
    Uy hUy fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hyy ⟨y, hy⟩⟩
  obtain ⟨N, ⟨e⟩⟩ : ∃ N, Nonempty (Fin N ≃ T) := ⟨_, ⟨(Fintype.equivFin T).symm⟩⟩
  obtain ⟨ψ, hψ, hψsum⟩ := exists_pieces (ι := Fin N) D.contDiff_μ hμ
    (U := fun a => Uy (e a).1) (fun a => hUy _) fun y hy => by
      obtain ⟨y', hy', hyU⟩ := mem_iUnion₂.1 (hT hy)
      exact mem_iUnion.2 ⟨e.symm ⟨y', hy'⟩, by simpa using hyU⟩
  obtain ⟨η, hη, hηη₀, hηπ, hab⟩ : ∃ η, 0 < η ∧ η < η₀ ∧ η ≤ Real.pi ∧
      ∀ a, (h (e a).1).a < -η ∧ 2 * Real.pi + η < (h (e a).1).b := by
    have hev : ∀ᶠ η : ℝ in 𝓝[>] 0, η < η₀ ∧ η ≤ Real.pi ∧
        ∀ a, (h (e a).1).a < -η ∧ 2 * Real.pi + η < (h (e a).1).b := by
      have h' : ∀ {c : ℝ}, 0 < c → ∀ᶠ η : ℝ in 𝓝[>] 0, η < c := fun hc =>
        nhdsWithin_le_nhds (eventually_lt_nhds hc)
      filter_upwards [h' hη₀, h' Real.pi_pos, eventually_all.2 fun a =>
        (h' (neg_pos.2 (h (e a).1).a_neg)).and (h' (sub_pos.2 (h (e a).1).lt_b))] with η h1 h2 h3
      exact ⟨h1, h2.le, fun a => ⟨by linarith [(h3 a).1], by linarith [(h3 a).2]⟩⟩
    obtain ⟨η, hη, h'⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨η, h', hη⟩
  set C : Fin N → Set (ℝ × EuclideanSpace ℝ (Fin 2)) := fun a =>
    Icc (-η) (2 * Real.pi + η) ×ˢ tsupport (ψ a)
  have hC : ∀ a, IsCompact (C a) := fun a => isCompact_Icc.prod (hψ a).2.1
  have hρ0 : ∀ a, ∀ p ∉ C a, timeCut η p.1 * ψ a p.2 = 0 := fun a p hp => by
    by_cases h1 : p.1 ∈ Icc (-η) (2 * Real.pi + η)
    · rw [image_eq_zero_of_notMem_tsupport fun h2 => hp ⟨h1, h2⟩, mul_zero]
    · rw [timeCut_eq_zero hη fun h' => h1 (Ioo_subset_Icc_self h'), zero_mul]
  have hdom : ∀ a, ∀ z ∈ ⋂ a, Zy (e a).1, ∀ y ∈ Uy (e a).1, (z, y) ∈ (h (e a).1).dom :=
    fun a z hz y hy => hsub _ ⟨mem_iInter.1 hz a, hy⟩
  refine ⟨N, ⋂ a, Zy (e a).1, fun a => Ioo (h (e a).1).a (h (e a).1).b ×ˢ Uy (e a).1,
    fun a p => timeCut η p.1 * ψ a p.2, fun a k => (h (e a).1).weight k,
    isOpen_iInter_of_finite fun a => hZy _, mem_iInter.2 fun a => hzy _,
    fun a => ⟨isOpen_Ioo.prod (hUy _), fun p hp =>
      (h (e a).1).norm_lt (z₀, p.2) (hsub _ ⟨hzy _, hp.2⟩),
      ((contDiff_timeCut η).comp contDiff_fst).mul ((hψ a).1.comp contDiff_snd),
      HasCompactSupport.intro (hC a) (hρ0 a),
      (closure_minimal (fun p hp => by_contra fun h' => Function.mem_support.1 hp (hρ0 a p h'))
        (hC a).isClosed).trans fun p hp =>
          ⟨⟨(hab a).1.trans_le hp.1.1, hp.1.2.trans_lt (hab a).2⟩, (hψ a).2.2 hp.2⟩⟩,
    fun a k z p i x => (h (e a).1).star_weight k z p i x,
    fun a k z hz p hp i j x y hx hy hix hjy => (h (e a).1).weight_change k (hdom a z hz _ hp.2)
      (Ioo_subset_Icc_self hp.1) hx hy hix hjy,
    fun a k i δ r₀ hz hp hδ hl =>
      (h (e a).1).contDiffAt_weight k hp.1 (hdom a _ hz _ hp.2) hδ hl,
    fun z hz b hb => ?_⟩
  refine (hasDerivAt_eval (hBc z) hb).congr_deriv ?_
  have hi := fun a => (h (e a).1).integral_deriv_value_mul hb hBc (hUy _) (hdom a z hz)
    (hψ a).1.continuous (hψ a).2.1 (hψ a).2.2 hq₀ hη hηπ hηη₀ (hab a).1 (hab a).2
  simp only [← hψsum, Finset.mul_sum]
  rw [integral_finsetSum _ fun a _ => (hi a).1]
  exact Finset.sum_congr rfl fun a _ => (hi a).2

end GaugeAnalysis

end
