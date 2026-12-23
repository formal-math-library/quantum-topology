/-
Generators of the spectral flow that use the dynamics only up to a finite time.
-/
import Canon.Lemmas.LatticeDynamics.FlowedTerm

/-!
# Generators of the spectral flow with bounded time

The generator of the spectral flow of a gapped path averages the evolved perturbation over all
times. Averages over the times up to `n a` do the same up to an error that decays exponentially in
`n`: every block between the two sides of the gap is a commutator with the Hamiltonian, so that its
uniform average over `(0, a]` is small for a large `a`.

* `FurtherTheorems.TorusSplitting.windowGenerator`: the generator from the times up to `n a`.
* `FurtherTheorems.TorusSplitting.norm_block_windowGenerator_sub_le`: its distance to the exact one.
* `FurtherTheorems.TorusSplitting.norm_map_windowGenerator_le`: its commutators with an observable are
  small when those of the evolved perturbation are.
-/

open LatticeDynamics MeasureTheory Set

namespace FurtherTheorems.TorusSplitting

variable {A : Type*} [CStarAlgebra A]

/-- The uniform weight on `(0, a]`. -/
noncomputable def windowWeight (a : ℝ) : ℝ → ℝ := (Ioc 0 a).indicator fun _ => a⁻¹

/-- The weight on `(0, a]` that falls linearly from one to zero. -/
noncomputable def rampWeight (a : ℝ) : ℝ → ℝ := (Ioc 0 a).indicator fun t => 1 - t / a

/-- The uniform weight is integrable. -/
theorem integrable_windowWeight (a : ℝ) : Integrable (windowWeight a) :=
  (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))

/-- The falling weight is integrable. -/
theorem integrable_rampWeight (a : ℝ) : Integrable (rampWeight a) :=
  (integrable_indicator_iff measurableSet_Ioc).2
    ((by fun_prop : Continuous fun t : ℝ => 1 - t / a).integrableOn_Ioc)

/-- An average against a weight on `(0, a]` is an interval integral. -/
theorem smearedEvolution_indicator {a : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ) (H X : A) :
    smearedEvolution ((Ioc 0 a).indicator f) H X = ∫ t in (0 : ℝ)..a, f t • heisenberg H t X := by
  rw [intervalIntegral.integral_of_le ha, ← integral_indicator measurableSet_Ioc, smearedEvolution]
  exact integral_congr_ae (.of_forall fun t => by
    by_cases h : t ∈ Ioc 0 a <;> simp [h])

/-- The derivative of a Heisenberg evolution in time. -/
theorem hasDerivAt_heisenberg {H : A} (hH : IsSelfAdjoint H) (X : A) (t : ℝ) :
    HasDerivAt (fun r => heisenberg H r X) (Complex.I • heisenberg H t (H * X - X * H)) t := by
  have h := hasDerivAt_conj (fun _ => hH) (hasDerivAt_expPropagator H t) (hasDerivAt_const t X)
  rw [add_zero, mul_smul_comm, smul_mul_assoc, ← heisenberg_eq_conj hH] at h
  simpa only [← heisenberg_eq_conj hH] using h

/-- The evolution at time zero is the identity. -/
theorem heisenberg_zero (H X : A) : heisenberg H 0 X = X := by simp [heisenberg]

/-- The uniform average of a commutator with the Hamiltonian is a difference quotient. -/
theorem smearedEvolution_windowWeight_commutator {a : ℝ} (ha : 0 < a) {H : A}
    (hH : IsSelfAdjoint H) (Z : A) :
    Complex.I • smearedEvolution (windowWeight a) H (H * Z - Z * H) =
      a⁻¹ • (heisenberg H a Z - Z) := by
  rw [windowWeight, smearedEvolution_indicator ha.le, intervalIntegral.integral_smul]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_heisenberg hH Z t) (a := 0) (b := a)
    ((continuous_const.smul (continuous_heisenberg continuous_const continuous_id
      continuous_const)).intervalIntegrable 0 a)
  rw [heisenberg_zero, intervalIntegral.integral_smul] at h
  rw [smul_comm, h]

/-- The falling average of a commutator with the Hamiltonian is a difference with the uniform
average. -/
theorem smearedEvolution_rampWeight_commutator {a : ℝ} (ha : 0 < a) {H : A}
    (hH : IsSelfAdjoint H) (Y : A) :
    Complex.I • smearedEvolution (rampWeight a) H (H * Y - Y * H) =
      smearedEvolution (windowWeight a) H Y - Y := by
  have hd : ∀ t : ℝ, HasDerivAt (fun r => (1 - r / a : ℝ) • heisenberg H r Y)
      ((1 - t / a : ℝ) • (Complex.I • heisenberg H t (H * Y - Y * H)) +
        (-a⁻¹ : ℝ) • heisenberg H t Y) t :=
    fun t => by
      have hr : HasDerivAt (fun r : ℝ => 1 - r / a) (-a⁻¹) t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id t).div_const a).const_sub 1
      exact hr.smul (hasDerivAt_heisenberg hH Y t)
  have hc : ∀ X : A, Continuous fun t => heisenberg H t X := fun X =>
    continuous_heisenberg continuous_const continuous_id continuous_const
  have hc1 : Continuous fun t : ℝ =>
      (1 - t / a : ℝ) • (Complex.I • heisenberg H t (H * Y - Y * H)) :=
    (by fun_prop : Continuous fun t : ℝ => 1 - t / a).smul ((hc _).const_smul _)
  have hc2 : Continuous fun t => (-a⁻¹ : ℝ) • heisenberg H t Y := (hc Y).const_smul _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (a := 0) (b := a)
    ((hc1.add hc2).intervalIntegrable 0 a)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 a) (hc2.intervalIntegrable 0 a)] at h
  rw [rampWeight, windowWeight, smearedEvolution_indicator ha.le, smearedEvolution_indicator ha.le,
    ← intervalIntegral.integral_smul]
  simp only [smul_comm Complex.I]
  simp only [div_self ha.ne', sub_self, zero_smul, zero_div, sub_zero, one_smul, zero_sub,
    heisenberg_zero, neg_smul, intervalIntegral.integral_neg] at h
  rw [← sub_eq_add_neg, sub_eq_iff_eq_add'] at h
  rw [h, sub_eq_add_neg]

/-- Factors commuting with the Hamiltonian pass through an average. -/
theorem smearedEvolution_mul_mul {W : ℝ → ℝ} (hW : Integrable W) {H b c : A}
    (hH : IsSelfAdjoint H) (hb : Commute b H) (hc : Commute c H) (X : A) :
    smearedEvolution W H (b * X * c) = b * smearedEvolution W H X * c := by
  let L : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A b).comp ((ContinuousLinearMap.mul ℝ A).flip c)
  have hL : ∀ x, L x = b * x * c := fun x => by simp [L, mul_assoc]
  rw [← hL (smearedEvolution W H X), smearedEvolution, smearedEvolution,
    ← L.integral_comp_comm (integrable_heisenberg hW hH X)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h1 : Commute b (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) := (hb.smul_right _).exp_right
  have h2 : Commute c (NormedSpace.exp (-((Complex.I * (t : ℂ)) • H))) :=
    (hc.smul_right _).neg_right.exp_right
  simp only [hL, mul_smul_comm, smul_mul_assoc, heisenberg]
  refine congrArg (fun x : A => W t • x) ?_
  simp only [mul_assoc]
  rw [← mul_assoc, ← h1.eq, h2.eq, mul_assoc]

/-- An average is linear in the element. -/
theorem smearedEvolution_smul (W : ℝ → ℝ) (H : A) (z : ℂ) (X : A) :
    smearedEvolution W H (z • X) = z • smearedEvolution W H X := by
  simp only [smearedEvolution, heisenberg, mul_smul_comm, smul_mul_assoc, smul_comm (W _) z]
  exact integral_smul z _

/-- An average commutes with the commutator with the Hamiltonian. -/
theorem smearedEvolution_commutator {W : ℝ → ℝ} (hW : Integrable W) {H : A}
    (hH : IsSelfAdjoint H) (X : A) :
    smearedEvolution W H (H * X - X * H) =
      H * smearedEvolution W H X - smearedEvolution W H X * H := by
  have h1 := smearedEvolution_mul_mul hW hH (Commute.refl H) (Commute.one_left H) X
  have h2 := smearedEvolution_mul_mul hW hH (Commute.one_left H) (Commute.refl H) X
  rw [mul_one, mul_one] at h1
  rw [one_mul, one_mul] at h2
  have h3 := smearedEvolution_add hW hH (H * X - X * H) (X * H)
  rw [sub_add_cancel, h1, h2] at h3
  rw [h3, add_sub_cancel_right]

/-- The generator of the spectral flow from the evolution of the perturbation up to the time
`n a`. -/
noncomputable def windowGenerator (a : ℝ) (H : A) : ℕ → A → A
  | 0, _ => 0
  | n + 1, F => windowGenerator a H n (smearedEvolution (windowWeight a) H F) -
      smearedEvolution (rampWeight a) H F

/-- The generator of a self-adjoint perturbation is self-adjoint. -/
theorem isSelfAdjoint_windowGenerator (a : ℝ) {H : A} (hH : IsSelfAdjoint H) (n : ℕ) {F : A}
    (hF : IsSelfAdjoint F) : IsSelfAdjoint (windowGenerator a H n F) := by
  induction n generalizing F with
  | zero => exact .zero A
  | succ n ih =>
    exact (ih (isSelfAdjoint_smearedEvolution _ hH hF)).sub (isSelfAdjoint_smearedEvolution _ hH hF)

/-- The generator is continuous in the Hamiltonian and the perturbation. -/
theorem continuous_windowGenerator (a : ℝ) {H F : ℝ → A} (hH : Continuous H)
    (hsa : ∀ t, IsSelfAdjoint (H t)) (n : ℕ) (hF : Continuous F) :
    Continuous fun t => windowGenerator a (H t) n (F t) := by
  induction n generalizing F with
  | zero => exact continuous_const
  | succ n ih =>
    exact (ih (continuous_smearedEvolution (integrable_windowWeight a) hH hsa hF)).sub
      (continuous_smearedEvolution (integrable_rampWeight a) hH hsa hF)

/-- A linear map that is small along an evolution is small on its averages. -/
theorem norm_map_smearedEvolution_le {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ} {K : ℝ}
    (hf : ∀ t ∈ Ioc 0 a, |f t| ≤ K) (hfi : Integrable ((Ioc 0 a).indicator f)) {H : A}
    (hH : IsSelfAdjoint H) (T : A →L[ℝ] A) {X : A} {g : ℝ}
    (hT : ∀ t ∈ Ioc 0 a, ‖T (heisenberg H t X)‖ ≤ g) :
    ‖T (smearedEvolution ((Ioc 0 a).indicator f) H X)‖ ≤ K * g * a := by
  have h : T (smearedEvolution ((Ioc 0 a).indicator f) H X) =
      ∫ t in (0 : ℝ)..a, f t • T (heisenberg H t X) := by
    rw [smearedEvolution, ← T.integral_comp_comm (integrable_heisenberg hfi hH X),
      intervalIntegral.integral_of_le ha, ← integral_indicator measurableSet_Ioc]
    exact integral_congr_ae (.of_forall fun t => by by_cases h : t ∈ Ioc 0 a <;> simp [h])
  rw [h]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * g) fun t ht => ?_).trans
    (by rw [sub_zero, abs_of_nonneg ha])
  rw [uIoc_of_le ha] at ht
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hf t ht) (hT t ht) (norm_nonneg _) ((abs_nonneg _).trans (hf t ht))

/-- Two evolutions in a row. -/
theorem heisenberg_heisenberg (H : A) (s t : ℝ) (X : A) :
    heisenberg H s (heisenberg H t X) = heisenberg H (s + t) X := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have h : Commute ((Complex.I * (s : ℂ)) • H) ((Complex.I * (t : ℂ)) • H) :=
    ((Commute.refl H).smul_left _).smul_right _
  have h1 : (Complex.I * ((s + t : ℝ) : ℂ)) • H =
      (Complex.I * (s : ℂ)) • H + (Complex.I * (t : ℂ)) • H := by
    rw [Complex.ofReal_add, mul_add, add_smul]
  simp only [heisenberg, h1, neg_add, NormedSpace.exp_add_of_commute h]
  rw [NormedSpace.exp_add_of_commute h.neg_left.neg_right,
    (h.neg_left.neg_right.exp_left.exp_right).eq]
  simp only [mul_assoc]

/-- An average commutes with the evolution. -/
theorem heisenberg_smearedEvolution {W : ℝ → ℝ} (hW : Integrable W) {H : A} (hH : IsSelfAdjoint H)
    (t : ℝ) (X : A) :
    heisenberg H t (smearedEvolution W H X) = smearedEvolution W H (heisenberg H t X) := by
  have h : Commute (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) H :=
    (((Commute.refl H).smul_right _).exp_right).symm
  have h' : Commute (NormedSpace.exp (-((Complex.I * (t : ℂ)) • H))) H :=
    (((Commute.refl H).smul_right _).neg_right.exp_right).symm
  exact (smearedEvolution_mul_mul hW hH h h' X).symm

/-- A linear map that is small along an evolution is small on the generator. -/
theorem norm_map_windowGenerator_le {a : ℝ} (ha : 0 < a) {H : A} (hH : IsSelfAdjoint H)
    (T : A →L[ℝ] A) (n : ℕ) {F : A} {g : ℝ}
    (hT : ∀ t ∈ Icc 0 (n * a), ‖T (heisenberg H t F)‖ ≤ g) :
    ‖T (windowGenerator a H n F)‖ ≤ n * a * g := by
  induction n generalizing F with
  | zero => simp [windowGenerator]
  | succ n ih =>
    have hna : 0 ≤ n * a := by positivity
    push_cast at hT
    have h1 : ‖T (windowGenerator a H n (smearedEvolution (windowWeight a) H F))‖ ≤ n * a * g := by
      refine ih fun t ht => ?_
      rw [heisenberg_smearedEvolution (integrable_windowWeight a) hH]
      refine (norm_map_smearedEvolution_le ha.le (f := fun _ => a⁻¹) (K := a⁻¹)
        (fun t _ => (abs_of_pos (inv_pos.2 ha)).le) (integrable_windowWeight a) hH T (g := g)
        fun s hs => ?_).trans_eq (by field_simp)
      rw [heisenberg_heisenberg]
      exact hT _ ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
    have h2 : ‖T (smearedEvolution (rampWeight a) H F)‖ ≤ 1 * g * a := by
      refine norm_map_smearedEvolution_le ha.le (f := fun t => 1 - t / a) (fun t ht => ?_)
        (integrable_rampWeight a) hH T fun s hs => hT _ ⟨hs.1.le, by linarith [hs.2]⟩
      have h3 : t / a ≤ 1 := (div_le_one ha).2 ht.2
      have h4 : 0 ≤ t / a := div_nonneg ht.1.le ha.le
      rw [abs_of_nonneg] <;> linarith
    rw [windowGenerator, map_sub]
    refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    push_cast
    ring

section Gap

variable {W : ℝ → ℝ} {γ m : ℝ} {H : A}

/-- A block between the two sides of a gap is the commutator of the Hamiltonian with the average
of the block against the filter of the gap. -/
theorem block_eq_commutator (hW : Integrable W) (hγ : 0 < γ)
    (hF : ∀ ω : ℝ, γ ≤ |ω| →
      ∫ t, (W t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I) = -Complex.I / ω)
    (hH : IsSelfAdjoint H) (hfin : (spectrum ℝ H).Finite)
    (hgap : spectrum ℝ H ∩ Ioo m (m + γ) = ∅) (X : A) :
    gapProjection H m * X * (1 - gapProjection H m) =
      Complex.I • (H * smearedEvolution W H (gapProjection H m * X * (1 - gapProjection H m)) -
        smearedEvolution W H (gapProjection H m * X * (1 - gapProjection H m)) * H) := by
  have h := smearedPair_sylvester hW hγ hF hH hH hfin hfin ((Iic m).indicator 1)
    ((Ioi m).indicator 1) (half_le_abs_sub_of_indicator_mul_ne_zero hgap (by simp)) X
  rw [smearedPair_self W hH, ← one_sub_gapProjection hH hfin] at h
  change smearedEvolution W H (H * (gapProjection H m * X * (1 - gapProjection H m)) -
    gapProjection H m * X * (1 - gapProjection H m) * H) =
      -(Complex.I • (gapProjection H m * X * (1 - gapProjection H m))) at h
  rw [← smearedEvolution_commutator hW hH, h, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul,
    neg_neg]

/-- The uniform averages of a block between the two sides of a gap are small. -/
theorem norm_iterate_window_block_le (hW : Integrable W) (hγ : 0 < γ)
    (hF : ∀ ω : ℝ, γ ≤ |ω| →
      ∫ t, (W t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I) = -Complex.I / ω)
    (hH : IsSelfAdjoint H) (hfin : (spectrum ℝ H).Finite)
    (hgap : spectrum ℝ H ∩ Ioo m (m + γ) = ∅) {a : ℝ} (ha : 0 < a) (n : ℕ) (X : A) :
    ‖(smearedEvolution (windowWeight a) H)^[n]
        (gapProjection H m * X * (1 - gapProjection H m))‖ ≤
      (2 * (∫ t, |W t|) / a) ^ n * ‖gapProjection H m * X * (1 - gapProjection H m)‖ := by
  have hp : Commute (gapProjection H m) H := ((Commute.refl H).cfc_real _)
  have hq : Commute (1 - gapProjection H m) H := (Commute.one_left H).sub_left hp
  have hI : 0 ≤ ∫ t, |W t| := integral_nonneg fun t => abs_nonneg _
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, smearedEvolution_mul_mul (integrable_windowWeight a) hH hp hq]
    refine (ih _).trans ?_
    rw [← smearedEvolution_mul_mul (integrable_windowWeight a) hH hp hq, pow_succ,
      mul_assoc ((2 * (∫ t, |W t|) / a) ^ n)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    conv_lhs => rw [block_eq_commutator hW hγ hF hH hfin hgap X]
    rw [smearedEvolution_smul, smearedEvolution_windowWeight_commutator ha hH]
    set Y := gapProjection H m * X * (1 - gapProjection H m)
    have hY := norm_smearedEvolution_le hW hH Y
    have ha' : (0 : ℝ) ≤ a⁻¹ := (inv_pos.2 ha).le
    calc ‖a⁻¹ • (heisenberg H a (smearedEvolution W H Y) - smearedEvolution W H Y)‖
        ≤ a⁻¹ * (‖smearedEvolution W H Y‖ + ‖smearedEvolution W H Y‖) := by
          rw [norm_smul, Real.norm_of_nonneg ha']
          exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
            (add_le_add (norm_heisenberg_le hH _ _) le_rfl)) ha'
      _ ≤ a⁻¹ * ((∫ t, |W t|) * ‖Y‖ + (∫ t, |W t|) * ‖Y‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hY hY) ha'
      _ = 2 * (∫ t, |W t|) / a * ‖Y‖ := by ring

/-- The block of the generator with bounded time, from a solution of the commutator equation. -/
theorem block_windowGenerator {a : ℝ} (ha : 0 < a) (hH : IsSelfAdjoint H) {p q : A}
    (hp : Commute p H) (hq : Commute q H) (n : ℕ) {F Y : A}
    (hY : p * F * q = Complex.I • (H * Y - Y * H)) :
    p * windowGenerator a H n F * q = Y - (smearedEvolution (windowWeight a) H)^[n] Y := by
  induction n generalizing F Y with
  | zero => simp [windowGenerator]
  | succ n ih =>
    have h1 : p * smearedEvolution (windowWeight a) H F * q =
        Complex.I • (H * smearedEvolution (windowWeight a) H Y -
          smearedEvolution (windowWeight a) H Y * H) := by
      rw [← smearedEvolution_mul_mul (integrable_windowWeight a) hH hp hq, hY,
        smearedEvolution_smul, smearedEvolution_commutator (integrable_windowWeight a) hH]
    rw [windowGenerator, mul_sub, sub_mul, ih h1,
      ← smearedEvolution_mul_mul (integrable_rampWeight a) hH hp hq, hY, smearedEvolution_smul,
      smearedEvolution_rampWeight_commutator ha hH, Function.iterate_succ_apply]
    abel

/-- **Bounded times suffice.** The block of the generator with bounded time between the two sides
of a gap is exponentially close to that of the generator of the spectral flow. -/
theorem norm_block_windowGenerator_sub_le (hW : Integrable W) (hγ : 0 < γ)
    (hF : ∀ ω : ℝ, γ ≤ |ω| →
      ∫ t, (W t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I) = -Complex.I / ω)
    (hH : IsSelfAdjoint H) (hfin : (spectrum ℝ H).Finite)
    (hgap : spectrum ℝ H ∩ Ioo m (m + γ) = ∅) {a : ℝ} (ha : 0 < a) (n : ℕ) (F : A) :
    ‖gapProjection H m * (smearedEvolution W H F - windowGenerator a H n F) *
        (1 - gapProjection H m)‖ ≤ (2 * (∫ t, |W t|) / a) ^ n * ((∫ t, |W t|) * ‖F‖) := by
  have hp : Commute (gapProjection H m) H := ((Commute.refl H).cfc_real _)
  have hq : Commute (1 - gapProjection H m) H := (Commute.one_left H).sub_left hp
  have hI : 0 ≤ ∫ t, |W t| := integral_nonneg fun t => abs_nonneg _
  have hb := block_windowGenerator ha hH hp hq n (block_eq_commutator hW hγ hF hH hfin hgap F)
  rw [mul_sub (gapProjection H m), sub_mul _ _ (1 - gapProjection H m), hb,
    ← smearedEvolution_mul_mul hW hH hp hq, sub_sub_cancel, smearedEvolution_mul_mul hW hH hp hq]
  refine (norm_iterate_window_block_le hW hγ hF hH hfin hgap ha n _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖gapProjection H m * smearedEvolution W H F * (1 - gapProjection H m)‖
      ≤ ‖gapProjection H m‖ * ‖smearedEvolution W H F‖ * ‖1 - gapProjection H m‖ := norm_mul₃_le
    _ ≤ 1 * ‖smearedEvolution W H F‖ * 1 := by
        gcongr
        · exact norm_cfc_indicator_le _ _
        · rw [one_sub_gapProjection hH hfin]
          exact norm_cfc_indicator_le _ _
    _ ≤ _ := by rw [one_mul, mul_one]; exact norm_smearedEvolution_le hW hH F

end Gap

end FurtherTheorems.TorusSplitting
