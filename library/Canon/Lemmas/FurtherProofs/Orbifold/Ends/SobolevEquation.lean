/-
The linearised equation over a four-orbifold with ends in Sobolev spaces of all orders.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CutForms
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevGain
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.TameTerms
import Canon.Lemmas.FurtherProofs.SingularSigns.Limits

/-!
# The linearised equation in Sobolev spaces

Over a four-orbifold with cylindrical ends the linearised equation of anti-self-duality gains one
derivative in the Sobolev norms of all orders.  The forms with compact support are dense in these
norms, and the values of a form at a point are bounded by the norm of class `L²_1` up to small
multiples of the norm of order five.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isGaining`: **the gain.**
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_valueSize_le`: the bound of the equation.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_orderSize_deformation_le`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.deformation_mem_decayingValues`: the deformation
  operator and its values at forms which decay.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_tendsto_forms`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_tendsto_values`: compact support.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_norm_apply_le`: values at a point.
-/

open scoped Quaternion Topology NNReal
open Filter Set MeasureTheory
open FurtherProofs.InstantonKnot (imaginaryPart_toForm norm_imaginaryPart_le re_toForm symbolMap
  symbolMap_apply toForm toForm_imaginaryPart valueSymbol)
open FurtherProofs.PropertyP (FormSpace contDiff_stepCutoff formBracket stepCutoff
  stepCutoff_eq_zero)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {A : M → FormSpace}

/-- The images under a parallel linear map. -/
private theorem exists_orderSize_map_le {V V' : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] {G : MetricBundle T V} {G' : MetricBundle T V'} {L : V →L[ℝ] V'}
    (hL : IsParallel G G' L) (m : ℕ) : ∃ C : ℝ≥0, ∀ f, G.IsSmooth f → ∀ x,
      G'.orderSize m (fun y => L (f y)) x ≤ C * G.orderSize m f x := by
  have hc : ‖L‖ + 1 ≠ 0 := by positivity
  have h1 : IsParallel G G' ((‖L‖ + 1)⁻¹ • L : V →L[ℝ] V') :=
    ⟨fun hk p => by simp [← InstantonKnot.IsParallel.turn hL hk],
      fun hk i p => by simp [← InstantonKnot.IsParallel.form hL hk]⟩
  refine ⟨‖L‖₊ + 1, fun f hf x => ?_⟩
  have h2 : (fun y => L (f y)) = fun y => (‖L‖ + 1) • ((‖L‖ + 1)⁻¹ • L : V →L[ℝ] V') (f y) :=
    funext fun y => (smul_inv_smul₀ hc _).symm
  rw [h2]
  refine (MetricBundle.orderSize_const_smul m (h1.isSmooth hf) _ x).trans_le (mul_le_mul' ?_
    (h1.orderSize_le (fun v => ?_) m hf x))
  · rw [Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_add (norm_nonneg _) zero_le_one,
      ofReal_norm, ENNReal.ofReal_one]
    rfl
  · refine (norm_smul _ (L v)).trans_le ?_
    rw [norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))

/-- **The deformation operator** at a connection with bounded derivatives. -/
theorem exists_orderSize_deformation_le (hA : F.IsConnection A) {m : ℕ} {K : ℝ≥0}
    (hK : ∀ x, F.forms.orderSize m A x ≤ K) : ∃ C : ℝ≥0, ∀ w, F.IsConnection w → ∀ x,
      F.values.orderSize m (F.deformation A w) x ≤ C * F.forms.orderSize (m + 1) w x := by
  obtain ⟨C, hC⟩ := F.isParallelPairing_formBracket.exists_orderSize_le_mul m K
  have h1 := isParallelSymbol_iff.1 F.isParallelSymbol_valueSymbol
  obtain ⟨D, hD⟩ := exists_orderSize_map_le h1 m
  refine ⟨D + C, fun w hw x => ?_⟩
  have h2 := MetricBundle.isSmooth_gradient hw.1
  have h3 : F.deformation A w = fun x => symbolMap (valueSymbol ℍ[ℝ]) (F.forms.gradient w x) +
      formBracket (A x) (w x) := funext fun x => by
    rw [deformation_eq, symbolMap_apply]
    rfl
  rw [h3, ENNReal.coe_add, add_mul]
  exact (MetricBundle.orderSize_add_le m (h1.isSmooth h2)
    (F.isParallelPairing_formBracket.isSmooth hA.1 hw.1) x).trans (add_le_add
      ((hD _ h2 x).trans (mul_le_mul' le_rfl le_add_self))
      ((hC A w x hA.1 hw.1 (hK x)).trans (mul_le_mul' le_rfl
        (MetricBundle.orderSize_le_orderSize m.le_succ))))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {W : F.Ends N ε}

/-- Smooth sections which are imaginary almost everywhere are so everywhere. -/
private theorem re_eq_zero_of_ae {z : M → FormSpace} (hz : F.values.IsSmooth z)
    (h : ∀ᵐ x ∂T.volume, ∀ k, (z x k).re = 0) (x : M) (k : Fin 4) : (z x k).re = 0 := by
  have h1 := isParallel_toForm_values.isSmooth ((MetricBundle.isParallel_projection
    (F.isInvariant_imaginary.tensor T.values)).isSmooth hz)
  have h2 := MetricBundle.eqOn_of_ae_eq (F := F.values) isOpen_univ (fun x _ => hz.isSmoothAt x)
    (fun x _ => h1.isSmoothAt x) (h.mono fun x hx _ => (toForm_imaginaryPart hx).symm) (mem_univ x)
  exact (congrArg (fun v : FormSpace => (v k).re) h2).trans (re_toForm _ k)

/-- Solutions of the linearised equation are bounded with one derivative more. -/
private theorem exists_formSize_succ_le (P : Perturbation F) (hA : F.IsConnection A) {m : ℕ}
    {K : ℝ≥0} (hK : ∀ x, F.forms.orderSize m A x ≤ K) :
    ∃ C, ∀ (w : W.decayingForms) (v : W.decayingValues),
      (fun x => F.deformation A w.1 x + P.deriv A w.1 x) = v →
        W.formSize (m + 1) w ≤ C * (W.formSize m w + W.valueSize m v) := by
  obtain ⟨C₀, h0⟩ := W.exists_eLpNorm_orderSize_succ_le m
  obtain ⟨C₁, h1⟩ := F.isParallelPairing_formBracket.exists_orderSize_le_mul m K
  obtain ⟨C₂, h2⟩ := P.exists_eLpNorm_orderSize_deriv_le_of_le hA hK
  refine ⟨C₀ * (1 + C₁ + C₂), fun w v h => ?_⟩
  have hb := F.isParallelPairing_formBracket.isSmooth hA.1 w.2.1.1
  have hP := P.isSmooth_deriv hA w.2.1
  have h3 : (fun x => ∑ i, valueSymbol ℍ[ℝ] i (F.forms.deriv i w.1 x)) =
      fun x => v.1 x + (-1 : ℝ) • (formBracket (A x) (w.1 x) + P.deriv A w.1 x) := by
    ext1 x
    rw [← congrFun h x, deformation_eq, neg_one_smul]
    abel
  have h4 : eLpNorm (F.values.orderSize m fun x => ∑ i, valueSymbol ℍ[ℝ] i (F.forms.deriv i w.1 x))
      2 T.volume ≤ eLpNorm (F.values.orderSize m v.1) 2 T.volume +
        (C₁ * eLpNorm (F.forms.orderSize m w.1) 2 T.volume +
          C₂ * eLpNorm (F.forms.orderSize m w.1) 2 T.volume) := by
    rw [h3]
    refine (eLpNorm_mono_enorm fun x => (MetricBundle.orderSize_add_le m v.2.1
      ((hb.add hP).const_smul (-1)) x).trans (add_le_add_right ?_ _)).trans
        ((eLpNorm_add_le (MetricBundle.measurable_orderSize m v.2.1).aestronglyMeasurable
          ((MetricBundle.measurable_orderSize m hb).add
            (MetricBundle.measurable_orderSize m hP)).aestronglyMeasurable one_le_two).trans
              (add_le_add_right ((eLpNorm_add_le
                (MetricBundle.measurable_orderSize m hb).aestronglyMeasurable
                (MetricBundle.measurable_orderSize m hP).aestronglyMeasurable one_le_two).trans
                  (add_le_add ?_ (h2 _ w.2.1))) _))
    · rw [MetricBundle.orderSize_const_smul m (hb.add hP), enorm_neg, enorm_one, one_mul]
      exact MetricBundle.orderSize_add_le m hb hP x
    · exact eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
        (.of_forall fun x => h1 A w.1 x hA.1 w.2.1.1 (hK x)) 2
  have hw := eLpNorm_orderSize_ne_top W m w.2.2
  have hv := eLpNorm_orderSize_ne_top W m v.2.2.2
  have h5 := ENNReal.toReal_mono (by finiteness) ((h0 _ w.2.1.1).trans
    (mul_le_mul' le_rfl (add_le_add_right h4 _)))
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hw (by finiteness), ENNReal.toReal_add hv
    (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.coe_toReal] at h5
  refine h5.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left ?_ C₀.coe_nonneg)
    (mul_assoc _ _ _).symm)
  have h6 : 0 ≤ (C₁ + C₂ : ℝ) * W.valueSize m v := by positivity
  change W.formSize m w + (W.valueSize m v + (C₁ * W.formSize m w + C₂ * W.formSize m w)) ≤ _
  linarith

variable [T2Space M]

/-- **Sections which are cut off late** tend to the section in the norms of all orders. -/
private theorem exists_tendsto_cut (W : F.Ends N ε) {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : MetricBundle T V} {w : M → V}
    (hw : G.IsSmooth w) (h : ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ x, G.orderSize m w x ≤
      C * ENNReal.ofReal (Real.exp (-δ * W.time x))) : ∃ θ : ℕ → M → ℝ,
    (∀ n, IsSmoothFunction I (θ n)) ∧ (∀ n, HasCompactSupport (θ n)) ∧ ∀ m, Tendsto (fun n =>
      eLpNorm (G.orderSize m fun x => θ n x • w x - w x) 2 T.volume) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨fun n x => stepCutoff n (W.time x), fun n => (contDiff_stepCutoff n).contMDiff.comp
    W.isEndSystem.contMDiff, fun n => W.isEndSystem.isExhaustion.hasCompactSupport_comp fun _ =>
      stepCutoff_eq_zero, fun m => W.tendsto_eLpNorm_stepCutoff hw hδ (h m)⟩

/-- The norm of class `L²_1` by that of order one. -/
theorem norm_formJet_le (w : W.decayingForms) :
    ‖W.formJet w‖ ≤ 2 * W.formSize 1 w := by
  have h1 := (W.isJet_formJet w).enorm_le_orderSize.trans (mul_le_mul' le_rfl
    (eLpNorm_mono_enorm (g := F.forms.orderSize 1 w.1) fun x =>
      isParallel_imaginaryPart.orderSize_le norm_imaginaryPart_le 1 w.2.1.1 x))
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (eLpNorm_orderSize_ne_top W 1 w.2.2)) h1
  rwa [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h2

/-- The norm in square mean by that of order zero. -/
theorem norm_valueClass_le (v : W.decayingValues) :
    ‖W.valueClass v‖ ≤ W.valueSize 0 v := by
  refine ENNReal.toReal_mono (eLpNorm_orderSize_ne_top W 0 v.2.2.2) (eLpNorm_mono_enorm_ae ?_)
  filter_upwards [toForm_valueClass v] with x hx
  rw [← toForm.enorm_map, hx]
  exact le_rfl

/-- **Forms with compact support are dense** in the norms of all orders. -/
theorem exists_tendsto_forms (w : W.decayingForms) : ∃ v : ℕ → W.decayingForms,
    (∀ n, HasCompactSupport (v n : M → FormSpace)) ∧
      Tendsto (fun n => W.formJet (v n)) atTop (𝓝 (W.formJet w)) ∧
        ∀ m, Tendsto (fun n => W.formSize m (v n - w)) atTop (𝓝 0) := by
  obtain ⟨θ, hθ, hc, h⟩ := exists_tendsto_cut W w.2.1.1 w.2.2
  have hv (n : ℕ) : F.IsConnection fun x => θ n x • w.1 x := w.2.1.smul (hθ n)
  set v : ℕ → W.decayingForms := fun n => ⟨_, hv n,
    exists_orderSize_le_exp_of_hasCompactSupport W (hv n).1 (hc n).smul_right⟩
  have h1 (m : ℕ) : Tendsto (fun n => W.formSize m (v n - w)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h m)
  refine ⟨v, fun n => (hc n).smul_right, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero
    (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using (h1 1).const_mul 2)), h1⟩
  rw [← map_sub]
  exact norm_formJet_le _

/-- **Right sides with compact support are dense** in the norms of all orders. -/
theorem exists_tendsto_values (w : W.decayingValues) : ∃ v : ℕ → W.decayingValues,
    (∀ n, HasCompactSupport (v n : M → FormSpace)) ∧
      Tendsto (fun n => W.valueClass (v n)) atTop (𝓝 (W.valueClass w)) ∧
        ∀ m, Tendsto (fun n => W.valueSize m (v n - w)) atTop (𝓝 0) := by
  obtain ⟨θ, hθ, hc, h⟩ := exists_tendsto_cut W w.2.1 w.2.2.2
  have hv (n : ℕ) : F.values.IsSmooth fun x => θ n x • w.1 x := w.2.1.smul (hθ n)
  set v : ℕ → W.decayingValues := fun n => ⟨_, hv n, fun x k => by simp [w.2.2.1 x k],
    exists_orderSize_le_exp_of_hasCompactSupport W (hv n) (hc n).smul_right⟩
  have h1 (m : ℕ) : Tendsto (fun n => W.valueSize m (v n - w)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h m)
  refine ⟨v, fun n => (hc n).smul_right, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero
    (fun _ => norm_nonneg _) (fun n => ?_) (h1 0)), h1⟩
  rw [← map_sub]
  exact norm_valueClass_le _

/-- The norm in square mean by that of class `L²_1`. -/
theorem eLpNorm_orderSize_zero_le (w : W.decayingForms) :
    eLpNorm (F.forms.orderSize 0 w.1) 2 T.volume ≤ ‖W.formJet w‖ₑ := by
  refine le_trans (le_of_eq ?_) (WithLp.enorm_fst_le _ (W.formJet w).1)
  rw [Lp.enorm_def, eLpNorm_congr_ae (W.isJet_formJet w).fst_ae_eq]
  refine eLpNorm_congr_enorm_ae (.of_forall fun x => ?_)
  rw [enorm_eq_self, MetricBundle.orderSize_zero, ← toForm.enorm_map,
    toForm_imaginaryPart (w.2.1.2 x)]

/-- **The values at a point** are bounded by the norm of class `L²_1`, up to small multiples of the
norm of order five. -/
theorem exists_norm_apply_le (W : F.Ends N ε) (x : M) {r : ℝ} (hr : 0 < r) :
    ∃ C, ∀ w : W.decayingForms, ‖w.1 x‖ ≤ r * W.formSize 5 w + C * ‖W.formJet w‖ := by
  by_contra! h
  choose w hw using fun n : ℕ => h n
  have hx0 (n : ℕ) : 0 < ‖(w n).1 x‖ := by
    have h1 := apply_nonneg (W.formSize 5) (w n)
    exact lt_of_le_of_lt (by positivity) (hw n)
  set g : ℕ → W.decayingForms := fun n => ‖(w n).1 x‖⁻¹ • w n
  have hg1 (n : ℕ) : ‖(g n).1 x‖ = 1 := by
    refine (norm_smul ‖(w n).1 x‖⁻¹ ((w n).1 x)).trans ?_
    rw [norm_inv, norm_norm, inv_mul_cancel₀ (hx0 n).ne']
  have hg5 (n : ℕ) : W.formSize 5 (g n) ≤ r⁻¹ := by
    have h1 := mul_nonneg n.cast_nonneg (norm_nonneg (W.formJet (w n)))
    rw [map_smul_eq_mul, norm_inv, norm_norm, inv_mul_le_iff₀ (hx0 n), ← div_eq_mul_inv,
      le_div_iff₀' hr]
    linarith [hw n]
  have hgJ (n : ℕ) : n * ‖W.formJet (g n)‖ ≤ 1 := by
    have h1 := mul_nonneg hr.le (apply_nonneg (W.formSize 5) (w n))
    rw [map_smul, norm_smul, norm_inv, norm_norm, mul_left_comm, inv_mul_le_iff₀ (hx0 n), mul_one]
    linarith [hw n]
  have hK : IsCompact {y | W.time y ≤ W.time x + 2} := W.isEndSystem.isCompact_le _
  have hK' : IsCompact {y | W.time y ≤ W.time x + 1} := W.isEndSystem.isCompact_le _
  obtain ⟨C, hC⟩ := F.forms.exists_orderSize_le_eLpNorm hK (K' := univ) (by simp) 1
  rw [@MetricFrame.finrank_eq _ _ _ _ _ _ _ _ _ _ _ ⟨x⟩ T, Measure.restrict_univ] at hC
  have h1 (n : ℕ) (y : M) (hy : W.time y ≤ W.time x + 2) :
      F.forms.orderSize 1 (g n).1 y ≤ (C * r⁻¹.toNNReal : ℝ≥0) := by
    refine (hC _ (g n).2.1.1 y hy).trans ?_
    rw [ENNReal.coe_mul]
    refine mul_le_mul' le_rfl ((ENNReal.le_ofReal_iff_toReal_le
      (eLpNorm_orderSize_ne_top W 5 (g n).2.2) (by positivity)).2 (hg5 n))
  have hc : Continuous W.time := W.isEndSystem.contMDiff.continuous
  -- a subsequence is nearly constant on a compact set
  obtain ⟨s, hs, hsg⟩ : ∃ s ∈ hyperfilter ℕ, ∀ i ∈ s, ∀ j ∈ s, ∀ y, W.time y ≤ W.time x + 1 →
      ‖(g i).1 y - (g j).1 y‖ₑ ≤ 1 / 4 := by
    have : IsFiniteMeasure (T.volume.restrict {y | W.time y ≤ W.time x + 2}) :=
      ⟨by simpa using hK.measure_lt_top⟩
    have h2 := memLp_const (μ := T.volume.restrict {y | W.time y ≤ W.time x + 2}) (p := 5)
      ((C * r⁻¹.toNNReal : ℝ≥0) : ℝ)
    refine F.forms.exists_forall_enorm_sub_le (p := 5) (g := fun n => (g n).1) (by norm_num)
      (by norm_num) (by norm_num) hK' (fun y hy => ⟨{y | W.time y ≤ W.time x + 2}, ?_, _,
        ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top (r := C * r⁻¹.toNNReal), h2.2.ne⟩, .of_forall
          fun n => ⟨fun z hz => ⟨(g n).2.1.1.isSmoothAt z, ?_⟩, ?_⟩⟩) (by norm_num)
    · filter_upwards [(isOpen_Iio.preimage hc).mem_nhds
        (show W.time y < W.time x + 2 from lt_of_le_of_lt hy (by linarith))] with z hz
      exact le_of_lt hz
    · exact (F.forms.enorm_le_orderSize 1 _ z).trans ((h1 n z hz).trans le_self_add)
    · refine (eLpNorm_mono_enorm_ae ?_).trans le_add_self
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      rw [Real.enorm_of_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
      exact le_add_self.trans (h1 n z hz)
  -- it does not tend to zero in square mean
  obtain ⟨i, hi⟩ := (hyperfilter ℕ).nonempty_of_mem hs
  set U : Set M := {y | W.time y < W.time x + 1 ∧ 3 / 4 < ‖(g i).1 y‖}
  have hU : IsOpen U := (isOpen_lt hc continuous_const).inter
    (isOpen_lt continuous_const (g i).2.1.1.continuous_norm)
  have h2 : ∀ᶠ j in hyperfilter ℕ, eLpNorm (U.indicator fun _ => (1 / 2 : ℝ)) 2 T.volume ≤
      ‖W.formJet (g j)‖ₑ := by
    filter_upwards [hs] with j hj
    refine (eLpNorm_mono_enorm fun y => ?_).trans (eLpNorm_orderSize_zero_le (g j))
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy, enorm_eq_self, MetricBundle.orderSize_zero, enorm_le_iff_norm_le]
      have h3 := ENNReal.toReal_mono (by norm_num) (hsg i hi j hj y hy.1.le)
      have h4 := norm_sub_norm_le ((g i).1 y) ((g j).1 y)
      rw [toReal_enorm] at h3
      norm_num at h3 ⊢
      linarith [hy.2]
    · simp [hy]
  have h3 : Tendsto (fun j => ‖W.formJet (g j)‖ₑ) (hyperfilter ℕ) (𝓝 0) := by
    have h4 : Tendsto (fun j => ‖W.formJet (g j)‖) atTop (𝓝 0) := by
      refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
        tendsto_one_div_atTop_nhds_zero_nat
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [le_div_iff₀' (by exact_mod_cast hn)]
      exact hgJ n
    have h5 := ((ENNReal.continuous_ofReal.tendsto 0).comp h4).mono_left Nat.hyperfilter_le_atTop
    rw [ENNReal.ofReal_zero] at h5
    exact h5.congr fun j => ofReal_norm _
  have h4 := ge_of_tendsto h3 h2
  rw [nonpos_iff_eq_zero, eLpNorm_indicator_const hU.measurableSet two_ne_zero
    ENNReal.ofNat_ne_top] at h4
  have h5 := hU.measure_pos T.volume ⟨x, by simp, by norm_num [hg1]⟩
  norm_num [h5.ne'] at h4

/-- The deformation operator maps decaying forms to decaying right sides. -/
theorem deformation_mem_decayingValues (hA : F.IsConnection A)
    (hK : ∀ m, ∃ K : ℝ≥0, ∀ x, F.forms.orderSize m A x ≤ K) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (w : W.decayingForms) : F.deformation A w.1 ∈ W.decayingValues := by
  have h1 : F.values.IsSmooth (F.deformation A w.1) := MetricBundle.isSmooth_iff.2 fun x =>
    isSmoothAt_deformation (hA.1.isSmoothAt x) (w.2.1.1.isSmoothAt x)
  refine ⟨h1, re_eq_zero_of_ae h1 ?_, ?_⟩
  · filter_upwards [toForm_deformationOperator hA hb (W.isJet_formJet w)] with x hx k
    simp only [toForm_imaginaryPart (w.2.1.2 _)] at hx
    rw [← hx, re_toForm]
  · obtain ⟨hw, δ, hδ, h⟩ := w.2
    refine ⟨δ, hδ, fun m => ?_⟩
    obtain ⟨K, hK⟩ := hK m
    obtain ⟨C, hC⟩ := exists_orderSize_deformation_le hA hK
    obtain ⟨D, hD⟩ := h (m + 1)
    refine ⟨C * D, fun x => (hC _ hw x).trans ((mul_le_mul' le_rfl (hD x)).trans_eq ?_)⟩
    rw [ENNReal.coe_mul, mul_assoc]

/-- **Forms which decay are dense** in the space of those of class `L²_1`. -/
theorem denseRange_formJet : DenseRange W.formJet := fun J => MetricBundle.jets_induction
  (P := fun J => J ∈ closure (range W.formJet)) isClosed_closure (fun J u hc hJ =>
    subset_closure ⟨⟨fun x => toForm (u x), isConnection_toForm hJ.isSmooth,
      exists_orderSize_le_exp_of_hasCompactSupport W (isConnection_toForm hJ.isSmooth).1
        (hc.comp_left (map_zero _))⟩, Subtype.ext ((isJet_formJet _).eq (by
          simpa only [imaginaryPart_toForm] using hJ))⟩) J

/-- Right sides are determined by their classes. -/
theorem injective_valueClass : Function.Injective W.valueClass := fun v v' h => by
  refine Subtype.ext (funext fun x => MetricBundle.eqOn_of_ae_eq (F := F.values) isOpen_univ
    (fun x _ => v.2.1.isSmoothAt x) (fun x _ => v'.2.1.isSmoothAt x) ?_ (mem_univ x))
  filter_upwards [toForm_valueClass v, toForm_valueClass v'] with y h1 h2 _
  rw [← h1, ← h2, h]

variable {P : Perturbation F} {R : ℝ} {A₁ : M → FormSpace}
  {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hN : ∀ k, (N k).term.IsRegular) (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
  (hB : ∀ k, (N k).term.IsCritical (B k)) (hA₁ : F.IsConnection A₁)
  (hA₁B : ∀ k t y, R < ε k * t → A₁ ((W.endAt k).map (t, y)) = liftForm (B k y))
  (hA : F.IsConnection A) (hd : A - A₁ ∈ W.decayingForms) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
  {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)

include hP hA₁ hA₁B hd

/-- **The linearised equation loses one derivative.** -/
theorem exists_valueSize_le (k : ℕ) : ∃ K : ℝ≥0, ∀ u : W.decayingForms, ∃ v : W.decayingValues,
    P.sliceDeriv hA hb hC 0 (W.formJet u) = W.valueClass v ∧
      W.valueSize k v ≤ K * W.formSize (k + 1) u := by
  have hK := exists_orderSize_le_of_sub_mem hA₁ hA₁B hd
  obtain ⟨K, hk⟩ := hK k
  obtain ⟨K₁, h₁⟩ := exists_orderSize_deformation_le hA hk
  obtain ⟨K₂, h₂⟩ := P.exists_eLpNorm_orderSize_deriv_le_of_le hA hk
  refine ⟨K₁ + K₂, fun u => ?_⟩
  have h3 {C : ℝ≥0} {v : W.decayingValues} (h : eLpNorm (F.values.orderSize k v.1) 2 T.volume ≤
      C * eLpNorm (F.forms.orderSize (k + 1) u.1) 2 T.volume) :
      W.valueSize k v ≤ C * W.formSize (k + 1) u :=
    (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (eLpNorm_orderSize_ne_top W (k + 1) u.2.2)) h).trans_eq ENNReal.toReal_mul
  refine ⟨⟨_, deformation_mem_decayingValues hA hK hb u⟩ +
    ⟨_, deriv_mem_decayingValues hP hA₁ hA₁B hA hd u.2⟩, Lp.ext ?_, (map_add_le_add _ _ _).trans ?_⟩
  · have h4 := P.toForm_sliceDeriv hA hb hC (isJet_formJet u)
    simp only [toForm_imaginaryPart (u.2.1.2 _)] at h4
    filter_upwards [h4, toForm_valueClass (W := W) (⟨_, deformation_mem_decayingValues hA hK hb u⟩ +
      ⟨_, deriv_mem_decayingValues hP hA₁ hA₁B hA hd u.2⟩)] with x h5 h6
    exact toForm.injective (h5.trans h6.symm)
  · rw [NNReal.coe_add, add_mul]
    exact add_le_add
      (h3 (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (.of_forall fun x => h₁ _ u.2.1 x) 2))
      (h3 ((h₂ _ u.2.1).trans (mul_le_mul_right (eLpNorm_mono_enorm fun x =>
        MetricBundle.orderSize_le_orderSize k.le_succ) _)))

include hN hB

/-- **The linearised equation gains one derivative.** -/
theorem isGaining : IsGaining W.formJet W.valueClass W.formSize W.valueSize
    (P.sliceDeriv hA hb hC 0) := by
  have hK := exists_orderSize_le_of_sub_mem hA₁ hA₁B hd
  exact
    { denseRange_left := denseRange_formJet
      denseRange_right := denseRange_valueClass
      injective := injective_valueClass
      monotone_left := fun m m' h w => ENNReal.toReal_mono (eLpNorm_orderSize_ne_top W m' w.2.2)
        (eLpNorm_mono_enorm fun x => MetricBundle.orderSize_le_orderSize h)
      monotone_right := fun m m' h v => ENNReal.toReal_mono (eLpNorm_orderSize_ne_top W m' v.2.2.2)
        (eLpNorm_mono_enorm fun x => MetricBundle.orderSize_le_orderSize h)
      isFredholm := isFredholm_of_mem_decayingForms hN hP hB hA₁ hA₁B hA hd hb hC
      exists_eq := fun w => ⟨⟨_, add_mem (deformation_mem_decayingValues hA hK hb w)
        (deriv_mem_decayingValues hP hA₁ hA₁B hA hd w.2)⟩,
          (equation_iff hA hb hC w.2.1 (W.isJet_formJet w) _).1 rfl⟩
      exists_solution := fun h => exists_formJet_eq hN hP hB hA₁ hA₁B hA hd hb hC h
      exists_le_norm := ⟨1, fun u => by
        rw [one_mul, ← toReal_enorm]
        exact ENNReal.toReal_mono enorm_ne_top (eLpNorm_orderSize_zero_le u)⟩
      exists_le := fun k => by
        obtain ⟨K, hK⟩ := hK k
        obtain ⟨D, hD⟩ := exists_formSize_succ_le (W := W) P hA hK
        exact ⟨D, fun w v h => hD w v ((equation_iff hA hb hC w.2.1 (W.isJet_formJet w) v).2 h)⟩ }

end FurtherProofs.Orbifold.QuaternionBundle.Ends
