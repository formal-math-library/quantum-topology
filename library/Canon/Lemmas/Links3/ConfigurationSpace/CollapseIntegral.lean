import Canon.Lemmas.FurtherTheory.KKT.ThetaFace
import Canon.Lemmas.Gauge.AxelrodSinger.ChernSimons.LocalTransgression
import Canon.Lemmas.Jacobi.PointClusters.WedgeForm
import Canon.Lemmas.Manifold.SolidAngle
import Canon.Lemmas.Manifold3.KKT.Anomaly.AnomalySeries
import Canon.Lemmas.Manifold3.KKT.Anomaly.WindowIntegrable
import Canon.Published3.ConfigurationSpace.GlobalAngularForm

/-!
# The fibre integral over the face of total collapse

For a trivalent graph without loops the integral, over a fibre of the face of total collapse, of the
product over the edges of the global angular forms is a multiple of the Pontryagin form, and the
factor is the coefficient of the graph in the series of the framing anomaly.  The fibre is the
sphere of the configurations with the first vertex at the origin.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Published3.CollapseLemmas

open Jacobi MeasureTheory Manifold3
open Jacobi.PointClusters (slotPair_involutive mem_tailSlots_iff)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}

/-- A component of the curvature as a bilinear form. -/
def curvatureComponent (F : W [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v v' => F ![v, v'] i)
    (fun v v' w => by rw [F.vecCons_add]; rfl)
    (fun c v w => by rw [F.vecCons_smul]; rfl)
    (fun v w w' => by
      have h := F.map_update_add ![v, w] 1 w w'
      have e : ∀ z, Function.update ![v, w] 1 z = ![v, z] := fun z => by
        ext i; fin_cases i <;> simp
      rw [e, e, e] at h
      rw [h]
      rfl)
    (fun c v w => by
      have h := F.map_update_smul ![v, w] 1 c w
      have e : ∀ z, Function.update ![v, w] 1 z = ![v, z] := fun z => by
        ext i; fin_cases i <;> simp
      rw [e, e] at h
      rw [h]
      rfl)

theorem curvatureComponent_apply (F : W [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3)) (i : Fin 3)
    (v v' : W) : curvatureComponent F i v v' = F ![v, v'] i := rfl

theorem curvatureComponent_swap (F : W [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3)) (i : Fin 3)
    (v v' : W) : curvatureComponent F i v v' = -curvatureComponent F i v' v := by
  have h := F.toAlternatingMap.map_swap ![v, v'] (i := 0) (j := 1) (by decide)
  have e : ![v, v'] ∘ Equiv.swap (0 : Fin 2) 1 = ![v', v] := by
    ext j : 1
    fin_cases j <;> simp
  rw [e] at h
  rw [curvatureComponent_apply, curvatureComponent_apply,
    show F ![v', v] = -F ![v, v'] from h]
  simp

/-- The value of the global angular form. -/
theorem globalAngularForm_apply (F : W [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3))
    (u ξ ξ' : EuclideanSpace ℝ (Fin 3)) (v v' : W) : globalAngularForm F u ![(v, ξ), (v', ξ')] =
      Manifold.solidAngleForm u ![ξ, ξ'] - (4 * Real.pi * ‖u‖)⁻¹ * inner ℝ u (F ![v, v']) := by
  have e1 : ![ξ, ξ'] = fun i => (![(v, ξ), (v', ξ')] i).2 := by
    ext i : 1
    fin_cases i <;> rfl
  have e2 : ![v, v'] = fun i => (![(v, ξ), (v', ξ')] i).1 := by
    ext i : 1
    fin_cases i <;> rfl
  rw [e1, e2]
  rfl

/-- The pull-back of the global angular form by the difference of the ends of an edge. -/
theorem globalAngularForm_edge (D : Diagram (Fin m) Empty)
    (F : W [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3)) (x : Fin m → EuclideanSpace ℝ (Fin 3))
    (h : Fin m × Fin 3) (X Z : W × (Fin m → EuclideanSpace ℝ (Fin 3))) :
    globalAngularForm F (x (D.slotPair h).1 - x h.1)
      ![(X.1, X.2 (D.slotPair h).1 - X.2 h.1), (Z.1, Z.2 (D.slotPair h).1 - Z.2 h.1)] =
      KKT.flatEdgeForm KKT.anomalyConstant D.slotPair x (curvatureComponent F) h X Z := by
  rw [KKT.flatEdgeForm_apply, globalAngularForm_apply, sub_eq_add_neg]
  congr 1
  rw [KKT.anomalyConstant, PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [curvatureComponent_apply, KKT.edgeDifference]
  ring

/-- In the other direction the global angular form has the other sign. -/
theorem neg_globalAngularForm_edge (D : Diagram (Fin m) Empty)
    (F : W [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3)) (x : Fin m → EuclideanSpace ℝ (Fin 3))
    (h : Fin m × Fin 3) (X Z : W × (Fin m → EuclideanSpace ℝ (Fin 3))) :
    -globalAngularForm F (x h.1 - x (D.slotPair h).1)
      ![(X.1, X.2 h.1 - X.2 (D.slotPair h).1), (Z.1, Z.2 h.1 - Z.2 (D.slotPair h).1)] =
      KKT.flatEdgeForm KKT.anomalyConstant D.slotPair x (curvatureComponent F) h X Z := by
  rw [← globalAngularForm_edge, globalAngularForm_apply, globalAngularForm_apply,
    ← neg_sub (x (D.slotPair h).1), ← neg_sub (X.2 _), ← neg_sub (Z.2 _),
    Manifold.SolidAngle.apply_neg, norm_neg, inner_neg_left]
  ring

/-- The density of the product of the forms of the edges, which has the direction of the dilation
first, is homogeneous. -/
theorem screenValue_smul {D : Diagram (Fin (m + 1)) Empty} (α : Fin 3 → W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (Y : Fin 4 → W) {r : ℝ} (hr : 0 < r) (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) :
    KKT.screenValue 0 (slotPair_involutive D) (mem_tailSlots_iff D)
      (KKT.flatEdgeForm KKT.anomalyConstant D.slotPair (r • x) α) (KKT.gaugeSlope (r • x)) Y =
    (r ^ (m * 3))⁻¹ * KKT.screenValue 0 (slotPair_involutive D) (mem_tailSlots_iff D)
      (KKT.flatEdgeForm KKT.anomalyConstant D.slotPair x α) (KKT.gaugeSlope x) Y := by
  let s : Fin (m + 1) × Fin 3 → ℝ := fun a => if a.1 = 0 then 1 else r⁻¹
  have h1 : ∀ a, (KKT.frameVector 0 (KKT.gaugeSlope (r • x)) Y a).1 =
      (s a • KKT.frameVector 0 (KKT.gaugeSlope x) Y a).1 := by
    intro a
    by_cases h : a.1 = 0
    · simp [s, KKT.frameVector, h]
    · have e : KKT.gaugeSlope (r • x) (KKT.screenVector a) =
          r⁻¹ * KKT.gaugeSlope x (KKT.screenVector a) := by
        simp only [KKT.gaugeSlope_apply, Pi.smul_apply, norm_smul, inner_smul_left, mul_pow,
          ← Finset.mul_sum, Real.norm_eq_abs, sq_abs, mul_inv]
        simp
        field_simp
      simp only [s, KKT.frameVector, h, if_false, e, Prod.smul_fst, mul_smul]
  have h2 : ∀ a, (KKT.frameVector 0 (KKT.gaugeSlope (r • x)) Y a).2 =
      r • (s a • KKT.frameVector 0 (KKT.gaugeSlope x) Y a).2 := by
    intro a
    by_cases h : a.1 = 0
    · simp [s, KKT.frameVector, h]
    · simp [s, KKT.frameVector, h, smul_smul, hr.ne']
  have h3 : ∏ a, s a = (r ^ (m * 3))⁻¹ := by
    rw [Fintype.prod_prod_type, Fin.prod_univ_succ]
    simp [s, ← pow_mul, mul_comm]
  rw [← h3, ← smul_eq_mul, KKT.screenValue, KKT.screenValue]
  refine Eq.trans (KKT.edgeForm_congr _ _ fun h _ a b => ?_)
    ((KKT.edgeForm _ _ _).toMultilinearMap.map_smul_univ s _)
  rw [KKT.flatEdgeForm_apply, KKT.flatEdgeForm_apply, h1, h1, h2, h2, map_smul, map_smul, map_smul,
    Manifold.SolidAngle.apply_smul _ _ _ hr, norm_smul, Real.norm_of_nonneg hr.le]
  congr 2
  refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
  exact mul_div_mul_left _ _ hr.ne'

/-- A list of vectors of three-space and its coordinates. -/
def vectorsEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin m × Fin 3) ≃ᵐ (Fin m → EuclideanSpace ℝ (Fin 3)) :=
  (MeasurableEquiv.toLp 2 (Fin m × Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.curry (Fin m) (Fin 3) ℝ).trans
      (MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

theorem vectorsEquiv_apply (u : EuclideanSpace ℝ (Fin m × Fin 3)) :
    vectorsEquiv m u = fun v => WithLp.toLp 2 fun i => u (v, i) := rfl

/-- The coordinates preserve the measure. -/
theorem measurePreserving_vectorsEquiv (m : ℕ) : MeasurePreserving (vectorsEquiv m) := by
  have h1 : MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin 3) ℝ).symm := by
    refine ⟨(MeasurableEquiv.curry (Fin m) (Fin 3) ℝ).symm.measurable, ?_⟩
    refine (Measure.pi_eq (μ := fun _ : Fin m × Fin 3 => (volume : Measure ℝ)) fun s hs => ?_).symm
    rw [Measure.map_apply (MeasurableEquiv.measurable _) (MeasurableSet.univ_pi hs)]
    have e : (MeasurableEquiv.curry (Fin m) (Fin 3) ℝ).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun v => Set.univ.pi fun i => s (v, i) := by
      ext g
      simp [MeasurableEquiv.curry]
    rw [e, volume_pi_pi]
    simp only [volume_pi_pi]
    exact (Fintype.prod_prod_type fun c => volume (s c)).symm
  exact (volume_preserving_pi fun _ => PiLp.volume_preserving_toLp (Fin 3)).comp
    ((h1.symm _).comp (PiLp.volume_preserving_ofLp (Fin m × Fin 3)))

/-- A function that is homogeneous of degree minus the dimension has the same integral over the unit
sphere as over the shell between the radii `1` and `e`. -/
theorem setIntegral_shell {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = (r ^ Module.finrank ℝ E)⁻¹ * f x) :
    ∫ x in {x : E | ‖x‖ ∈ Set.Ioo 1 (Real.exp 1)}, f x =
      ∫ x : Metric.sphere (0 : E) 1, f x ∂(volume : Measure E).toSphere := by
  set n := Module.finrank ℝ E with hn
  have hpos : 0 < n := Module.finrank_pos
  let φ : ℝ → ℝ := (Set.Ioo 1 (Real.exp 1)).indicator fun r => (r ^ n)⁻¹
  have hm : MeasurableSet {x : E | ‖x‖ ∈ Set.Ioo 1 (Real.exp 1)} :=
    measurable_norm measurableSet_Ioo
  have h1 : ∫ r : Set.Ioi (0 : ℝ), φ r ∂Measure.volumeIoiPow (n - 1) = 1 := by
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal,
      integral_subtype_comap measurableSet_Ioi fun a => Real.toNNReal (a ^ (n - 1)) • φ a]
    have e : ∀ r ∈ Set.Ioi (0 : ℝ), Real.toNNReal (r ^ (n - 1)) • φ r =
        (Set.Ioo 1 (Real.exp 1)).indicator (fun r => r⁻¹) r := by
      intro r hr
      have hr : 0 < r := hr
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.le _), smul_eq_mul]
      by_cases h : r ∈ Set.Ioo 1 (Real.exp 1)
      · simp only [φ, Set.indicator_of_mem h]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hk, Nat.succ_sub_one, pow_succ]
        field_simp
      · simp only [φ, Set.indicator_of_notMem h, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi e, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 fun r hr => Set.mem_Ioi.2 (one_pos.trans hr.1),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (Real.one_le_exp zero_le_one),
      integral_inv_of_pos one_pos (Real.exp_pos 1), div_one, Real.log_exp]
  calc ∫ x in {x : E | ‖x‖ ∈ Set.Ioo 1 (Real.exp 1)}, f x
      = ∫ x : ({0}ᶜ : Set E), f (‖x.1‖⁻¹ • x.1) * φ ‖x.1‖
          ∂((volume : Measure E).comap Subtype.val) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl fun x : E =>
          f (‖x‖⁻¹ • x) * φ ‖x‖, restrict_compl_singleton, ← integral_indicator hm]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        by_cases h : ‖x‖ ∈ Set.Ioo 1 (Real.exp 1)
        · have h0 : 0 < ‖x‖ := one_pos.trans h.1
          simp only [φ, Set.indicator_of_mem h, hf _ (inv_pos.2 h0)]
          rw [Set.indicator_of_mem (by exact h), inv_pow, inv_inv, mul_right_comm,
            mul_inv_cancel₀ (pow_ne_zero _ h0.ne'), one_mul]
        · simp only [φ, Set.indicator_of_notMem h, mul_zero]
          rw [Set.indicator_of_notMem (by exact h)]
    _ = ∫ p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ), f p.1 * φ p.2
          ∂(volume : Measure E).toSphere.prod (Measure.volumeIoiPow (n - 1)) := by
        simpa using (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _) fun p => f p.1 * φ p.2
    _ = _ := by
        rw [integral_prod_mul (fun x : Metric.sphere (0 : E) 1 => f x)
          fun r : Set.Ioi (0 : ℝ) => φ r, h1, mul_one]

private theorem slotPair_fst_ne {D : Diagram (Fin m) Empty} (hD : D.HasNoLoop) (h : Fin m × Fin 3) :
    (D.slotPair h).1 ≠ h.1 := by
  have h' := hD (Sum.inl h)
  rcases e : D.pair (Sum.inl h) with q | q
  · simpa [Diagram.slotPair, e, Diagram.vertexOf] using h'
  · exact q.elim

/-- The coordinates of the configurations with the first vertex at the origin. -/
def anchoredVectors (u : EuclideanSpace ℝ (Fin m × Fin 3)) :
    Fin (m + 1) → EuclideanSpace ℝ (Fin 3) :=
  Fin.cons 0 (vectorsEquiv m u)

private theorem anchoredVectors_smul (r : ℝ) (u : EuclideanSpace ℝ (Fin m × Fin 3)) :
    anchoredVectors (r • u) = r • anchoredVectors u := by
  funext v
  cases v using Fin.cases with
  | zero => simp [anchoredVectors]
  | succ v => rfl

private theorem sum_norm_anchoredVectors (u : EuclideanSpace ℝ (Fin m × Fin 3)) :
    ∑ v, ‖anchoredVectors u v‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq u, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp [anchoredVectors, vectorsEquiv_apply, EuclideanSpace.real_norm_sq_eq]

private theorem mem_window_iff {s : ℝ} (hs : 0 ≤ s) :
    Real.log (s ^ 2) / 2 ∈ Set.Ioo 0 1 ↔ s ∈ Set.Ioo 1 (Real.exp 1) := by
  rw [Real.log_pow]
  push_cast
  rw [mul_div_cancel_left₀ _ two_ne_zero]
  rcases hs.eq_or_lt with rfl | hs
  · simp
  · rw [Set.mem_Ioo, Set.mem_Ioo, ← Real.log_pos_iff hs.le, ← Real.log_lt_iff_lt_exp hs]

private theorem measurableSet_injective :
    MeasurableSet {u : EuclideanSpace ℝ (Fin m × Fin 3) |
      Function.Injective (anchoredVectors u)} := by
  have h : ∀ v, Measurable fun u : EuclideanSpace ℝ (Fin m × Fin 3) => anchoredVectors u v := by
    intro v
    cases v using Fin.cases with
    | zero => exact measurable_const
    | succ v => exact (measurable_pi_apply v).comp (vectorsEquiv m).measurable
  have e : {u : EuclideanSpace ℝ (Fin m × Fin 3) | Function.Injective (anchoredVectors u)} =
      ⋂ v, ⋂ w, {u | anchoredVectors u v = anchoredVectors u w → v = w} := by
    ext u
    simp [Function.Injective]
  rw [e]
  refine MeasurableSet.iInter fun v => MeasurableSet.iInter fun w => ?_
  by_cases hvw : v = w
  · simp [hvw]
  · simp only [hvw, imp_false]
    exact (measurableSet_eq_fun (h v) (h w)).compl

/-- The integral of the density over a shell of configurations. -/
theorem setIntegral_screenValue_shell {D : Diagram (Fin (m + 1)) Empty} (hD : D.HasNoLoop)
    (α : Fin 3 → W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (Y : Fin 4 → W) :
    ∫ u in {u | ‖u‖ ∈ Set.Ioo 1 (Real.exp 1)},
      {u | Function.Injective (anchoredVectors u)}.indicator (fun u =>
        KKT.screenValue 0 (slotPair_involutive D) (mem_tailSlots_iff D)
          (KKT.flatEdgeForm KKT.anomalyConstant D.slotPair (anchoredVectors u) α)
          (KKT.gaugeSlope (anchoredVectors u)) Y) u =
    KKT.anomalyCoefficient 0 (slotPair_involutive D) (mem_tailSlots_iff D) KKT.anomalyConstant *
      ∑ i, KKT.fourValue (α i) (α i) Y := by
  let φ := (vectorsEquiv m).trans (MeasurableEquiv.piCongrLeft (fun _ => EuclideanSpace ℝ (Fin 3))
    (finSuccAboveEquiv (0 : Fin (m + 1))))
  have hφm : MeasurePreserving φ := (volume_measurePreserving_piCongrLeft
    (fun _ => EuclideanSpace ℝ (Fin 3)) (finSuccAboveEquiv (0 : Fin (m + 1)))).comp
      (measurePreserving_vectorsEquiv m)
  have hφ : ∀ u, KKT.screenOf 0 (φ u) = anchoredVectors u := by
    intro u
    funext v
    cases v using Fin.cases with
    | zero => simp [anchoredVectors]
    | succ v =>
      rw [KKT.screenOf, dif_neg (Fin.succ_ne_zero v), anchoredVectors, Fin.cons_succ]
      exact (congrArg (φ u) (Subtype.ext (Fin.succAbove_zero_apply v).symm)).trans
        (Equiv.piCongrLeft_apply_apply (fun _ => EuclideanSpace ℝ (Fin 3)) _ (vectorsEquiv m u) v)
  have hset : φ ⁻¹' KKT.screenWindow (0 : Fin (m + 1)) =
      {u | ‖u‖ ∈ Set.Ioo 1 (Real.exp 1)} ∩ {u | Function.Injective (anchoredVectors u)} := by
    ext u
    simp only [Set.mem_preimage, KKT.screenWindow, Set.mem_ofPred_eq, hφ, KKT.screenGauge,
      sum_norm_anchoredVectors, mem_window_iff (norm_nonneg u), Set.mem_inter_iff, and_comm]
  rw [← KKT.setIntegral_screenValue (slotPair_involutive D) (mem_tailSlots_iff D)
    KKT.anomalyConstant α Y fun i j => 
      KKT.integrableOn_curvatureCoefficient _ _ (fun h _ => slotPair_fst_ne hD h) _ i j,
    ← hφm.setIntegral_preimage_emb φ.measurableEmbedding, hset, setIntegral_indicator]
  · simp only [hφ]
  · exact measurableSet_injective

private theorem frame_eq (w : Fin 4 → W) {x : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    (hx : ∑ v, ‖x v‖ ^ 2 = 1) (a : Fin (m + 1) × Fin 3) :
    (if a.1 = 0 then (w a.2.castSucc, 0)
      else (x a.1 a.2 • w 3, Pi.single a.1 (EuclideanSpace.single a.2 (1 : ℝ)))) =
      KKT.frameVector 0 (KKT.gaugeSlope x) (Fin.cons (w 3) fun i : Fin 3 => w i.castSucc) a := by
  by_cases h : a.1 = 0
  · simp [KKT.frameVector, h]
  · have hs : ∑ v, inner ℝ (x v) (KKT.screenVector a v) = x a.1 a.2 := by
      rw [Finset.sum_eq_single a.1]
      · simp [KKT.screenVector, EuclideanSpace.inner_single_right]
      · intro v _ hv
        simp [KKT.screenVector, Pi.single_eq_of_ne hv]
      · exact fun h => absurd (Finset.mem_univ _) h
    simp only [KKT.frameVector, h, if_false, KKT.gaugeSlope_apply, hs, hx, inv_one, one_mul]
    rfl

/-- The integral over the sphere of configurations of the product of the pulled-back forms `form` on
the vectors `frame`. -/
theorem integral_sphere {D : Diagram (Fin (m + 1)) Empty} (hD : D.HasNoLoop)
    (F : W [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3)) (w : Fin 4 → W)
    {form : (Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) → Fin (m + 1) × Fin 3 →
      W × (Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) →
        W × (Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) → ℝ}
    (hform : ∀ x h X Z, form x h X Z = -globalAngularForm F (x h.1 - x (D.slotPair h).1)
      ![(X.1, X.2 h.1 - X.2 (D.slotPair h).1), (Z.1, Z.2 h.1 - Z.2 (D.slotPair h).1)])
    {frame : (Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) → Fin (m + 1) × Fin 3 →
      W × (Fin (m + 1) → EuclideanSpace ℝ (Fin 3))}
    (hframe : ∀ x a, frame x a = if a.1 = 0 then (w a.2.castSucc, 0)
      else (x a.1 a.2 • w 3, Pi.single a.1 (EuclideanSpace.single a.2 1))) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m × Fin 3)) 1 in
        {u | Function.Injective (anchoredVectors u.1)},
      ((2 : ℝ) ^ D.tailSlots.card)⁻¹ * ∑ σ : Equiv.Perm (Fin (m + 1) × Fin 3),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ h ∈ D.tailSlots,
          form (anchoredVectors u.1) h (frame (anchoredVectors u.1) (σ h))
            (frame (anchoredVectors u.1) (σ (D.slotPair h))) ∂Measure.toSphere volume =
    -(8 * KKT.graphCoefficient D) * (inner ℝ (F ![w 0, w 1]) (F ![w 2, w 3]) -
      inner ℝ (F ![w 0, w 2]) (F ![w 1, w 3]) + inner ℝ (F ![w 0, w 3]) (F ![w 1, w 2])) := by
  let Y : Fin 4 → W := Fin.cons (w 3) fun i : Fin 3 => w i.castSucc
  let f : EuclideanSpace ℝ (Fin m × Fin 3) → ℝ :=
    {u | Function.Injective (anchoredVectors u)}.indicator fun u =>
      KKT.screenValue 0 (slotPair_involutive D) (mem_tailSlots_iff D)
        (KKT.flatEdgeForm KKT.anomalyConstant D.slotPair (anchoredVectors u) (curvatureComponent F))
        (KKT.gaugeSlope (anchoredVectors u)) Y
  have h := setIntegral_screenValue_shell hD (curvatureComponent F) Y
  change ∫ u in {u | ‖u‖ ∈ Set.Ioo 1 (Real.exp 1)}, f u = _ at h
  have hm : Nontrivial (EuclideanSpace ℝ (Fin m × Fin 3)) := by
    cases m with
    | zero => exact absurd (Subsingleton.elim (α := Fin 1) _ _) (slotPair_fst_ne hD (0, 0))
    | succ m => infer_instance
  have hg : KKT.graphCoefficient D = ((2 : ℝ) ^ D.tailSlots.card)⁻¹ *
      KKT.anomalyCoefficient (0 : Fin (m + 1)) (slotPair_involutive D) (mem_tailSlots_iff D)
        KKT.anomalyConstant := rfl
  have h3 : ∑ i, KKT.fourValue (curvatureComponent F i) (curvatureComponent F i) Y =
      -8 * (inner ℝ (F ![w 0, w 1]) (F ![w 2, w 3]) - inner ℝ (F ![w 0, w 2]) (F ![w 1, w 3]) +
        inner ℝ (F ![w 0, w 3]) (F ![w 1, w 2])) := by
    simp only [Gauge.AxelrodSinger.fourValue_self (curvatureComponent_swap F _), PiLp.inner_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : Y 0 = w 3 ∧ Y 1 = w 0 ∧ Y 2 = w 1 ∧ Y 3 = w 2 := ⟨rfl, rfl, rfl, rfl⟩
    rw [e.1, e.2.1, e.2.2.1, e.2.2.2, curvatureComponent_swap F i (w 3) (w 0),
      curvatureComponent_swap F i (w 3) (w 1), curvatureComponent_swap F i (w 3) (w 2)]
    simp only [curvatureComponent_apply, RCLike.inner_apply, conj_trivial]
    ring
  have hmeas : MeasurableSet {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m × Fin 3)) 1 |
      Function.Injective (anchoredVectors u.1)} := measurable_subtype_coe measurableSet_injective
  rw [setIntegral_shell] at h
  · have h4 : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m × Fin 3)) 1 in
          {u | Function.Injective (anchoredVectors u.1)}, KKT.screenValue 0 (slotPair_involutive D)
            (mem_tailSlots_iff D) (KKT.flatEdgeForm KKT.anomalyConstant D.slotPair
              (anchoredVectors u.1) (curvatureComponent F)) (KKT.gaugeSlope (anchoredVectors u.1)) Y
                ∂Measure.toSphere volume = _ := (integral_indicator hmeas).symm.trans h
    rw [integral_const_mul, hg]
    refine (congrArg (_ * ·) ((setIntegral_congr_fun hmeas fun u _ => ?_).trans h4)).trans ?_
    · have hu : ∑ v, ‖anchoredVectors u.1 v‖ ^ 2 = 1 := by
        rw [sum_norm_anchoredVectors, norm_eq_of_mem_sphere, one_pow]
      rw [KKT.screenValue, KKT.edgeForm_apply]
      simp only [hform, hframe, frame_eq w hu, neg_globalAngularForm_edge]
      rfl
    · rw [h3]
      ring
  · intro r hr u
    by_cases hu : Function.Injective (anchoredVectors u)
    · have hu' : Function.Injective (anchoredVectors (r • u)) := by
        rw [anchoredVectors_smul]
        exact fun v w e => hu (smul_right_injective _ hr.ne' e)
      simp only [f]
      rw [Set.indicator_of_mem (by exact hu'), Set.indicator_of_mem (by exact hu),
        anchoredVectors_smul, screenValue_smul _ _ hr]
      simp
    · have hu' : ¬ Function.Injective (anchoredVectors (r • u)) := by
        rw [anchoredVectors_smul]
        exact fun h => hu fun v w e => h (congrArg (r • ·) e)
      simp only [f]
      rw [Set.indicator_of_notMem (by exact hu'), Set.indicator_of_notMem (by exact hu), mul_zero]

/-- The theta graph has no loop. -/
theorem hasNoLoop_theta : Diagram.theta.HasNoLoop := by
  unfold Diagram.HasNoLoop Diagram.IsLoopFree
  decide +kernel

/-- The coefficient of the theta graph. -/
theorem graphCoefficient_theta :
    KKT.graphCoefficient Diagram.theta = -(1 / (64 * Real.pi ^ 2)) := by
  rw [FurtherTheory.ThetaFace.graphCoefficient_eq (D := Diagram.theta) (π := Equiv.swap 1 2)
    (by decide +kernel), Equiv.Perm.sign_swap (by decide)]
  simp [neg_div]

/-- The curvature `(dx₀ ∧ dx₁ + dx₂ ∧ dx₃) e₀`. -/
def testCurvature : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let d : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1)).compContinuousAlternatingMap
    (ContinuousMultilinearMap.alternatization
      ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap ![d 0, d 1] +
        (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap ![d 2, d 3]))

theorem testCurvature_apply (v w : EuclideanSpace ℝ (Fin 4)) :
    testCurvature ![v, w] =
      EuclideanSpace.single 0 (v 0 * w 1 - v 1 * w 0 + (v 2 * w 3 - v 3 * w 2)) := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  ext i
  simp [testCurvature, ContinuousMultilinearMap.alternatization_apply_apply, Fin.prod_univ_two, h,
    Finset.sum_pair (show (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 by decide), mul_comm,
    sub_eq_add_neg]

end Published3.CollapseLemmas

end
