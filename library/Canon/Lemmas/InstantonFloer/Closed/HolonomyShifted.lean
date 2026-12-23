/-
Parallel transport from a fixed early time as a function of the time and of parameters.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.InstantonFloer.Closed.HolonomyJets
import Canon.Lemmas.InstantonFloer.Closed.HolonomyUnitary

/-!
# Transport from the time `-L`

For a smooth family `a (τ, y)` of imaginary quaternions, `fromBase L a (τ, y)` is the value at `τ`
of the solution of `u' = -a u` which is `1` at the time `-L`.  It is smooth in `(τ, y)`, and after
scaling the variables by `ε` about a point its derivatives, and those of its derivatives along a
direction `b`, are bounded by the integrals over the time of the derivatives of `a` and `b`,
weighted by the powers of `ε`.

## Main results

* `LinearTransport.hasDerivAt_fromBase`: the equation.
* `LinearTransport.deriv_fromBase_add_smul`: the derivative along a direction.
* `LinearTransport.exists_norm_iteratedFDeriv_fromBase_le`: the estimate.
-/

open Set MeasureTheory Filter
open scoped ContDiff Topology Quaternion RealInnerProductSpace

noncomputable section

namespace LinearTransport

variable {E E' : Type} {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The iterated integrals at the image of a parameter. -/
theorem term_comp (β : E × ℝ → 𝔸) (g : E' → E) (n : ℕ) (z : E') (τ : ℝ) :
    term (fun p : E' × ℝ => β (g p.1, p.2)) n (z, τ) = term β n (g z, τ) := by
  induction n generalizing τ with
  | zero => rfl
  | succ n ih => simp only [term, ih]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The time `t (τ + L) - L` between `-L` and `τ`. -/
def timeMap (L : ℝ) (x : ℝ × Y) (t : ℝ) : ℝ × Y := (t * (x.1 + L) - L, x.2)

/-- The coefficient of `u' = -a u` from the time `-L` to the time `x.1`, on the unit interval. -/
def coefficient (L : ℝ) (a : ℝ × Y → ℍ[ℝ]) (p : (ℝ × Y) × ℝ) : ℍ[ℝ] :=
  -(p.1.1 + L) • a (timeMap L p.1 p.2)

/-- The value at `x.1` of the solution of `u' = -a u` that is `1` at the time `-L`. -/
def fromBase (L : ℝ) (a : ℝ × Y → ℍ[ℝ]) (x : ℝ × Y) : ℍ[ℝ] :=
  solution (coefficient L a) (x, 1)

/-- The integral over the times in `[-L, L]` of the derivative of order `k`. -/
def loopIntegral (L : ℝ) (k : ℕ) (a : ℝ × Y → ℍ[ℝ]) (y : Y) : ℝ :=
  ∫ σ in (-L)..L, ‖iteratedFDeriv ℝ k a (σ, y)‖

variable (L : ℝ) {a b : ℝ × Y → ℍ[ℝ]}

/-- The time map is smooth. -/
theorem contDiff_timeMap : ContDiff ℝ ∞ fun p : (ℝ × Y) × ℝ => timeMap L p.1 p.2 := by
  unfold timeMap
  fun_prop

/-- The coefficient is smooth. -/
theorem contDiff_coefficient (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (coefficient L a) :=
  ((contDiff_fst.fst.add contDiff_const).neg).smul (ha.comp (contDiff_timeMap L))

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- The coefficient is affine in the family. -/
theorem coefficient_add_smul (s : ℝ) :
    coefficient L (a + s • b) = fun p => coefficient L a p + s • coefficient L b p := by
  funext p
  simp only [coefficient, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm s]

variable [FiniteDimensional ℝ Y]

/-- The transport is smooth. -/
theorem contDiff_fromBase (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (fromBase L a) :=
  contDiff_solution (contDiff_coefficient L ha) ⟨zero_le_one, le_rfl⟩

/-- On each line the transport is the solution on the line. -/
theorem exists_line_solution (ha : ContDiff ℝ ∞ a) (y : Y) :
    ∃ G : ℝ → ℍ[ℝ], G 0 = 1 ∧ (∀ σ, HasDerivAt G (-a (σ - L, y) * G σ) σ) ∧
      ∀ x : ℝ × Y, x.2 = y → ∀ t ∈ Icc (0 : ℝ) 1,
        solution (coefficient L a) (x, t) = G (t * (x.1 + L)) := by
  have hc : Continuous fun σ => -a (σ - L, y) := (ha.continuous.comp (by fun_prop)).neg
  obtain ⟨G, hG0, hG⟩ := LinearEquationLine.exists_solution hc
  refine ⟨G, hG0, hG, fun x hx t ht => ?_⟩
  refine (eq_solution (contDiff_coefficient L ha) x (u := fun r => G (r * (x.1 + L)))
    (by simpa using hG0) (fun r _ => ?_) t ht).symm
  refine (((hG _).scomp r ((hasDerivAt_id r).mul_const (x.1 + L))).congr_deriv ?_).hasDerivWithinAt
  simp only [coefficient, timeMap, hx, id_eq, one_mul, neg_smul, neg_mul, smul_neg, smul_mul_assoc]

/-- The transport at the time `-L` is `1`. -/
theorem fromBase_base (ha : ContDiff ℝ ∞ a) (y : Y) : fromBase L a (-L, y) = 1 := by
  obtain ⟨G, hG0, -, hG⟩ := exists_line_solution L ha y
  rw [fromBase, hG _ rfl 1 ⟨zero_le_one, le_rfl⟩]
  simpa using hG0

/-- **The transport solves `u' = -a u`.** -/
theorem hasDerivAt_fromBase (ha : ContDiff ℝ ∞ a) (τ : ℝ) (y : Y) :
    HasDerivAt (fun r => fromBase L a (r, y)) (-a (τ, y) * fromBase L a (τ, y)) τ := by
  obtain ⟨G, -, hd, hG⟩ := exists_line_solution L ha y
  have he : ∀ r, fromBase L a (r, y) = G (r + L) := fun r => by
    rw [fromBase, hG _ rfl 1 ⟨zero_le_one, le_rfl⟩, one_mul]
  simp only [he]
  simpa using (hd (τ + L)).comp_add_const τ L

/-- The sum of the iterated integrals at an intermediate time is the transport there. -/
theorem solution_coefficient (ha : ContDiff ℝ ∞ a) (x : ℝ × Y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    solution (coefficient L a) (x, t) = fromBase L a (timeMap L x t) := by
  obtain ⟨G, -, -, hG⟩ := exists_line_solution L ha x.2
  rw [hG x rfl t ht, fromBase, hG (timeMap L x t) rfl 1 ⟨zero_le_one, le_rfl⟩]
  simp [timeMap]

/-- The transport of an imaginary family consists of unit quaternions. -/
theorem norm_fromBase (ha : ContDiff ℝ ∞ a) (hre : ∀ x, (a x).re = 0) (x : ℝ × Y) :
    ‖fromBase L a x‖ = 1 := by
  have h := norm_eq_one_of_re_eq_zero (u := fun r => fromBase L a (r - L, x.2))
    (w := fun r => -a (r - L, x.2))
    (fun r => (hasDerivAt_fromBase L ha (r - L) x.2).comp_sub_const r L)
    (fun r => by simp [hre]) (by simpa using fromBase_base L ha x.2) (x.1 + L)
  simpa using h

/-- The derivative in the time of the transport at the intermediate times. -/
theorem hasDerivAt_fromBase_timeMap (ha : ContDiff ℝ ∞ a) (x : ℝ × Y) (t : ℝ) :
    HasDerivAt (fun r => fromBase L a (timeMap L x r))
      (coefficient L a (x, t) * fromBase L a (timeMap L x t)) t := by
  refine ((hasDerivAt_fromBase L ha (timeMap L x t).1 x.2).scomp t
    (((hasDerivAt_id t).mul_const (x.1 + L)).sub_const L)).congr_deriv ?_
  simp [coefficient, timeMap]
  module

/-- The conjugated coefficient of a direction. -/
def lineCoefficient (a b : ℝ × Y → ℍ[ℝ]) (p : (ℝ × Y) × ℝ) : ℍ[ℝ] :=
  star (fromBase L a (timeMap L p.1 p.2)) * coefficient L b p *
    fromBase L a (timeMap L p.1 p.2)

/-- The derivatives along a direction of the transport are iterated integrals. -/
theorem iteratedDeriv_fromBase_add_smul (ha : ContDiff ℝ ∞ a) (hre : ∀ x, (a x).re = 0)
    (hb : ContDiff ℝ ∞ b) (j : ℕ) (x : ℝ × Y) :
    iteratedDeriv j (fun s : ℝ => fromBase L (a + s • b) x) 0 =
      (j.factorial : ℝ) • (fromBase L a x * term (lineCoefficient L a b) j (x, 1)) := by
  simp only [fromBase, coefficient_add_smul]
  rw [iteratedDeriv_solution_add_smul (U := fun p => fromBase L a (timeMap L p.1 p.2))
    (contDiff_coefficient L ha) (contDiff_coefficient L hb)
    ((contDiff_fromBase L ha).comp (contDiff_timeMap L))
    (fun x => by simpa [timeMap] using fromBase_base L ha x.2)
    (fun x t => hasDerivAt_fromBase_timeMap L ha x t) (fun p => norm_fromBase L ha hre _) x
    ⟨zero_le_one, le_rfl⟩ j]
  simp [timeMap, fromBase, lineCoefficient]
  rfl

/-- **The derivative along a direction of the transport.** -/
theorem deriv_fromBase_add_smul (ha : ContDiff ℝ ∞ a) (hre : ∀ x, (a x).re = 0)
    (hb : ContDiff ℝ ∞ b) (τ : ℝ) (y : Y) :
    deriv (fun s : ℝ => fromBase L (a + s • b) (τ, y)) 0 =
      -(fromBase L a (τ, y) * ∫ σ in (-L)..τ,
        star (fromBase L a (σ, y)) * b (σ, y) * fromBase L a (σ, y)) := by
  rw [← iteratedDeriv_one, iteratedDeriv_fromBase_add_smul L ha hre hb 1 (τ, y),
    Nat.factorial_one, Nat.cast_one, one_smul, term_succ_eq_integral, ← mul_neg]
  congr 1
  have h := intervalIntegral.smul_integral_comp_mul_add
    (fun σ => star (fromBase L a (σ, y)) * b (σ, y) * fromBase L a (σ, y)) (τ + L) (-L)
    (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, zero_add, mul_one, add_neg_cancel_right] at h
  rw [← h, ← intervalIntegral.integral_smul, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp [lineCoefficient, coefficient, timeMap, term, mul_comm (τ + L) t, sub_eq_add_neg]
  module

/-! ### The estimate -/

/-- The derivatives of a family read at an intermediate time are at most those of the family. -/
theorem norm_iteratedFDeriv_comp_timeMap_le {L : ℝ} (ha : ContDiff ℝ ∞ a) (x : ℝ × Y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun z => a (timeMap L z t)) x‖ ≤
      ‖iteratedFDeriv ℝ k a (timeMap L x t)‖ := by
  set T : ℝ × Y →L[ℝ] ℝ × Y :=
    (t • ContinuousLinearMap.fst ℝ ℝ Y).prod (ContinuousLinearMap.snd ℝ ℝ Y) with hT
  have hTn : ‖T‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]
    refine max_le ?_ (norm_snd_le z)
    show ‖t * z.1‖ ≤ ‖z‖
    rw [norm_mul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (norm_fst_le z)
  have hTx : ∀ z, timeMap L z t = T z + (t * L - L, 0) := fun z => by
    simp only [timeMap, hT]
    ext <;> simp <;> ring
  have hac : ContDiff ℝ ∞ fun z : ℝ × Y => a (z + (t * L - L, 0)) :=
    ha.comp (contDiff_id.add contDiff_const)
  rw [show (fun z => a (timeMap L z t)) = (fun z => a (z + (t * L - L, 0))) ∘ T from
    funext fun z => by rw [Function.comp_apply, hTx],
    T.iteratedFDeriv_comp_right (hac.of_le (mod_cast le_top)) x le_rfl,
    iteratedFDeriv_comp_add_right, hTx]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hTn)

omit [FiniteDimensional ℝ Y] in
/-- The derivatives of the length of the time interval. -/
theorem norm_iteratedFDeriv_length_le (L : ℝ) (x : ℝ × Y) :
    ‖iteratedFDeriv ℝ 0 (fun z : ℝ × Y => -(z.1 + L)) x‖ = |x.1 + L| ∧
      ‖iteratedFDeriv ℝ 1 (fun z : ℝ × Y => -(z.1 + L)) x‖ ≤ 1 ∧
      ∀ l, ‖iteratedFDeriv ℝ (l + 2) (fun z : ℝ × Y => -(z.1 + L)) x‖ = 0 := by
  have hfd : fderiv ℝ (fun z : ℝ × Y => -(z.1 + L)) = fun _ => -ContinuousLinearMap.fst ℝ ℝ Y :=
    funext fun z => ((hasFDerivAt_fst.add_const L).neg).fderiv
  refine ⟨by rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_neg], ?_, fun l => ?_⟩
  · rw [← norm_iteratedFDeriv_fderiv, hfd, norm_iteratedFDeriv_zero, norm_neg]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z =>
      (norm_fst_le z).trans (one_mul ‖z‖).ge
  · rw [← norm_iteratedFDeriv_fderiv, hfd, iteratedFDeriv_const_of_ne (by omega)]
    simp

/-- The derivatives of the coefficient at an intermediate time. -/
theorem norm_iteratedFDeriv_coefficient_le {L : ℝ} (ha : ContDiff ℝ ∞ a) {x : ℝ × Y}
    (hx : 0 ≤ x.1 + L) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun x' => coefficient L a (x', t)) x‖ ≤
      (x.1 + L) * ‖iteratedFDeriv ℝ i a (timeMap L x t)‖ +
        i * ‖iteratedFDeriv ℝ (i - 1) a (timeMap L x t)‖ := by
  obtain ⟨h0, h1, h2⟩ := norm_iteratedFDeriv_length_le L x
  rw [abs_of_nonneg hx] at h0
  have hT : ContDiff ℝ ∞ fun z : ℝ × Y => timeMap L z t :=
    (contDiff_timeMap L).comp (contDiff_id.prodMk contDiff_const)
  have hg : ContDiff ℝ ∞ fun z : ℝ × Y => -(z.1 + L) := (contDiff_fst.add contDiff_const).neg
  refine (norm_iteratedFDeriv_smul_le (f := fun z : ℝ × Y => -(z.1 + L))
    (g := fun z => a (timeMap L z t)) hg (ha.comp hT) x (mod_cast le_top)).trans ?_
  cases i with
  | zero =>
    rw [Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul,
      add_zero, h0]
    exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_comp_timeMap_le ha x ht 0) hx
  | succ i =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun l _ => by
      rw [h2 l, mul_zero, zero_mul]]
    simp only [zero_add, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.add_sub_cancel, Nat.sub_zero]
    rw [add_comm, h0]
    refine add_le_add
      (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_comp_timeMap_le ha x ht _) hx) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul h1 (norm_iteratedFDeriv_comp_timeMap_le ha x ht i)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)) (Nat.cast_nonneg _)

/-- The integral over the unit interval of a function at the intermediate times. -/
theorem integral_timeMap_le {L : ℝ} {f : ℝ × Y → ℝ} (hf : Continuous f) (h0 : ∀ z, 0 ≤ f z)
    {x : ℝ × Y} (hx : 1 ≤ x.1 + L) (hxL : x.1 ≤ L) :
    (x.1 + L) * ∫ t in (0 : ℝ)..1, f (timeMap L x t) ≤ ∫ σ in (-L)..L, f (σ, x.2) ∧
      ∫ t in (0 : ℝ)..1, f (timeMap L x t) ≤ ∫ σ in (-L)..L, f (σ, x.2) := by
  have h := intervalIntegral.smul_integral_comp_mul_add (fun σ => f (σ, x.2)) (x.1 + L) (-L)
    (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, zero_add, mul_one, add_neg_cancel_right, smul_eq_mul] at h
  have e : ∫ t in (0 : ℝ)..1, f (timeMap L x t) = ∫ t in (0 : ℝ)..1, f ((x.1 + L) * t + -L, x.2) :=
    intervalIntegral.integral_congr fun t _ => by simp [timeMap, mul_comm t, sub_eq_add_neg]
  have h1 : (x.1 + L) * ∫ t in (0 : ℝ)..1, f (timeMap L x t) ≤ ∫ σ in (-L)..L, f (σ, x.2) := by
    rw [e, h]
    exact intervalIntegral.integral_mono_interval le_rfl (by linarith) hxL
      (ae_of_all _ fun σ => h0 _) ((hf.comp (by fun_prop)).intervalIntegrable _ _)
  refine ⟨h1, le_trans ?_ h1⟩
  exact le_mul_of_one_le_left (intervalIntegral.integral_nonneg zero_le_one fun t _ => h0 _) hx

/-- The bound on the coefficient scaled by `ε`, summed over the orders in `s`. -/
def scaledBound (L ε : ℝ) (s : Finset ℕ) (a : ℝ × Y → ℍ[ℝ]) (x : ℝ × Y) (t : ℝ) : ℝ :=
  ∑ i ∈ s, |ε| ^ i * (|x.1 + L| * ‖iteratedFDeriv ℝ i a (timeMap L x t)‖ +
    i * ‖iteratedFDeriv ℝ (i - 1) a (timeMap L x t)‖)

/-- The bound is continuous in the time and non-negative, its integral is bounded by the loop
integrals, and it bounds the derivatives of the scaled coefficient. -/
theorem scaledBound_spec {L ε : ℝ} (ha : ContDiff ℝ ∞ a) {x : ℝ × Y} (hx : 1 ≤ x.1 + L)
    (hxL : x.1 ≤ L) (s : Finset ℕ) :
    Continuous (scaledBound L ε s a x) ∧ (∀ t, 0 ≤ scaledBound L ε s a x t) ∧
      (∫ t in (0 : ℝ)..1, scaledBound L ε s a x t) ≤
        ∑ i ∈ s, |ε| ^ i * (loopIntegral L i a x.2 + i * loopIntegral L (i - 1) a x.2) ∧
      ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ i (fun z => coefficient L a (x + ε • z, t)) 0‖ ≤
          scaledBound L ε s a x t := by
  have hk : ∀ k : ℕ, Continuous fun z => ‖iteratedFDeriv ℝ k a z‖ := fun k =>
    (ha.continuous_iteratedFDeriv (mod_cast le_top)).norm
  have hterm : ∀ i : ℕ, Continuous fun t =>
      |ε| ^ i * (|x.1 + L| * ‖iteratedFDeriv ℝ i a (timeMap L x t)‖ +
        i * ‖iteratedFDeriv ℝ (i - 1) a (timeMap L x t)‖) := fun i => by
    have hT : Continuous fun t => timeMap L x t := by unfold timeMap; fun_prop
    exact continuous_const.mul ((continuous_const.mul ((hk i).comp hT)).add
      (continuous_const.mul ((hk (i - 1)).comp hT)))
  have hpos : ∀ (i : ℕ) (t : ℝ), 0 ≤ |ε| ^ i * (|x.1 + L| *
      ‖iteratedFDeriv ℝ i a (timeMap L x t)‖ +
        i * ‖iteratedFDeriv ℝ (i - 1) a (timeMap L x t)‖) := fun i t => by positivity
  refine ⟨continuous_finsetSum _ fun i _ => hterm i, fun t => Finset.sum_nonneg fun i _ => hpos i t,
    ?_, fun i hi t ht => ?_⟩
  · simp only [scaledBound]
    rw [intervalIntegral.integral_finsetSum fun i _ => (hterm i).intervalIntegrable _ _]
    refine Finset.sum_le_sum fun i _ => ?_
    have hT : Continuous fun t => timeMap L x t := by unfold timeMap; fun_prop
    have h1 : Continuous fun r => |x.1 + L| * ‖iteratedFDeriv ℝ i a (timeMap L x r)‖ :=
      continuous_const.mul ((hk i).comp hT)
    have h2 : Continuous fun r => (i : ℝ) * ‖iteratedFDeriv ℝ (i - 1) a (timeMap L x r)‖ :=
      continuous_const.mul ((hk (i - 1)).comp hT)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ x.1 + L)]
    gcongr
    · exact (integral_timeMap_le (hk i) (fun _ => norm_nonneg _) hx hxL).1
    · exact (integral_timeMap_le (hk (i - 1)) (fun _ => norm_nonneg _) hx hxL).2
  · refine le_trans ?_ (Finset.single_le_sum
      (f := fun i : ℕ => |ε| ^ i * (|x.1 + L| * ‖iteratedFDeriv ℝ i a (timeMap L x t)‖ +
        i * ‖iteratedFDeriv ℝ (i - 1) a (timeMap L x t)‖)) (fun i _ => hpos i t) hi)
    rw [LineJets.iteratedFDeriv_comp_homothety (f := fun z => coefficient L a (z, t))
      ((contDiff_coefficient L ha).comp (contDiff_id.prodMk contDiff_const)) x ε i,
      norm_smul, norm_pow, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x.1 + L)]
    exact norm_iteratedFDeriv_coefficient_le ha (by linarith) ht i

/-- **The estimate.**  About a point `x` with `1 ≤ x.1 + L`, `x.1 ≤ L`, and for the variables
scaled by `ε`, the derivatives of order at most `m` of the `j`-th derivative along `b` of the
transport are bounded, where `ε ^ i` times the loop integrals of the orders `i` and `i - 1` of `a`
are at most `1` and those of `b` at most `B`. -/
theorem exists_norm_iteratedFDeriv_fromBase_le (L : ℝ) (m j : ℕ) (B : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (a b : ℝ × Y → ℍ[ℝ]) (x : ℝ × Y) (ε : ℝ), ContDiff ℝ ∞ a →
      (∀ z, (a z).re = 0) → ContDiff ℝ ∞ b → 1 ≤ x.1 + L → x.1 ≤ L →
      (∀ i, 1 ≤ i → i ≤ m →
        |ε| ^ i * (loopIntegral L i a x.2 + loopIntegral L (i - 1) a x.2) ≤ 1) →
      (∀ i ≤ m, |ε| ^ i * (loopIntegral L i b x.2 + loopIntegral L (i - 1) b x.2) ≤ B) →
      ∀ i ≤ m, ‖iteratedFDeriv ℝ i
        (fun z => iteratedDeriv j (fun s : ℝ => fromBase L (a + s • b) (x + ε • z)) 0) 0‖ ≤ C := by
  set Q : ℝ := Real.exp (2 ^ m * ((m + 1) * (m + 1))) with hQ
  set R₁ : ℝ := 4 ^ m * Q ^ 2 * ((m + 1) * (m + 1) * max B 0) with hR₁
  refine ⟨j.factorial * (2 ^ m * (Q * ((2 ^ m * R₁) ^ j / j.factorial))), by positivity,
    fun a b x ε ha hre hb hx hxL hA hB i hi => ?_⟩
  have hloop : ∀ (k : ℕ) (f : ℝ × Y → ℍ[ℝ]), 0 ≤ loopIntegral L k f x.2 := fun k f =>
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
  have hsum : ∀ (c : ℝ) (f : ℝ × Y → ℍ[ℝ]) (s : Finset ℕ), s ⊆ Finset.range (m + 1) →
      (∀ k ∈ s, |ε| ^ k * (loopIntegral L k f x.2 + loopIntegral L (k - 1) f x.2) ≤ c) → 0 ≤ c →
      ∑ k ∈ s, |ε| ^ k * (loopIntegral L k f x.2 + k * loopIntegral L (k - 1) f x.2) ≤
        (m + 1) * (m + 1) * c := by
    intro c f s hs h hc
    refine (Finset.sum_le_card_nsmul s _ ((m + 1) * c) fun k hk => ?_).trans ?_
    · have hkm : (k : ℝ) ≤ m := mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 (hs hk))
      calc |ε| ^ k * (loopIntegral L k f x.2 + k * loopIntegral L (k - 1) f x.2)
          ≤ |ε| ^ k * ((m + 1) * (loopIntegral L k f x.2 + loopIntegral L (k - 1) f x.2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith [hloop k f, hloop (k - 1) f, (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
              (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        _ ≤ (m + 1) * c := by
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left (h k hk) (by positivity)
    · rw [nsmul_eq_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := Finset.card_le_card hs
      rw [Finset.card_range] at this
      exact_mod_cast this
  have hxe : ∀ z : ℝ × Y, ∀ t ∈ Icc (0 : ℝ) 1,
      solution (fun p => coefficient L a (x + ε • p.1, p.2)) (z, t) =
        fromBase L a (timeMap L (x + ε • z) t) := fun z t ht => by
    rw [← solution_coefficient L ha _ ht]
    exact tsum_congr fun n => term_comp _ (fun z => x + ε • z) n z t
  have hsc : ∀ {f : ℝ × Y → ℍ[ℝ]}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun p : (ℝ × Y) × ℝ => coefficient L f (x + ε • p.1, p.2) := fun hf =>
    (contDiff_coefficient L hf).comp (by fun_prop)
  -- the transport at the intermediate times
  have hU : ∀ k ≤ m, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ k (fun z => fromBase L a (timeMap L (x + ε • z) t)) 0‖ ≤ Q := by
    intro k hk t ht
    obtain ⟨hc, h0, hint, hbd⟩ := scaledBound_spec (ε := ε) ha hx hxL (Finset.Icc 1 m)
    rw [← funext fun z => hxe z t ht]
    refine (norm_iteratedFDeriv_solution_le_frozen (hsc ha) hc h0 (fun r => ?_)
      (fun l h1 hl r hr => hbd l (Finset.mem_Icc.2 ⟨h1, hl⟩) r hr)
      (u := fun r => fromBase L a (timeMap L x r))
      ((contDiff_fromBase L ha).comp ((contDiff_timeMap L).comp
        (f := fun r : ℝ => (x, r)) (by fun_prop))) ?_ (fun r => ?_)
      hk ht).trans ?_
    · simp [coefficient, hre]
    · simpa [timeMap] using fromBase_base L ha x.2
    · simpa using hasDerivAt_fromBase_timeMap L ha x r
    · refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hint.trans ?_) (by positivity))
      exact (hsum 1 a _ (fun k hk => Finset.mem_range.2 (by have := Finset.mem_Icc.1 hk; omega))
        (fun k hk => hA k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2) zero_le_one).trans_eq
        (mul_one _)
  -- the conjugated coefficient of `b`
  set γ : (ℝ × Y) × ℝ → ℍ[ℝ] := fun p => lineCoefficient L a b (x + ε • p.1, p.2) with hγ
  have hUc : ContDiff ℝ ∞ fun p : (ℝ × Y) × ℝ => fromBase L a (timeMap L (x + ε • p.1) p.2) :=
    (contDiff_fromBase L ha).comp ((contDiff_timeMap L).comp
      (f := fun p : (ℝ × Y) × ℝ => (x + ε • p.1, p.2)) (by fun_prop))
  have hγc : ContDiff ℝ ∞ γ := ((contDiff_quaternion_star.comp hUc).mul (hsc hb)).mul hUc
  obtain ⟨hc, h0, hint, hbd⟩ := scaledBound_spec (ε := ε) hb hx hxL (Finset.range (m + 1))
  have hγb : ∀ k ≤ m, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ k (fun z => γ (z, t)) 0‖ ≤
        4 ^ m * Q ^ 2 * scaledBound L ε (Finset.range (m + 1)) b x t := by
    intro k hk t ht
    set U : ℝ × Y → ℍ[ℝ] := fun z => fromBase L a (timeMap L (x + ε • z) t) with hUdef
    have hU' : ContDiff ℝ ∞ U := hUc.comp (contDiff_id.prodMk contDiff_const)
    have hd : ContDiff ℝ ∞ fun z : ℝ × Y => coefficient L b (x + ε • z, t) :=
      (hsc hb).comp (contDiff_id.prodMk contDiff_const)
    have hs : ∀ l ≤ m, ‖iteratedFDeriv ℝ l (fun z => star (U z)) 0‖ ≤ Q := fun l hl => by
      set S : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
        ({ toFun := star, map_add' := star_add, map_smul' := fun c q => by simp } :
          ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) with hS
      refine (S.norm_iteratedFDeriv_comp_left hU'.contDiffAt (mod_cast le_top)).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hU l hl t ht)
      exact S.opNorm_le_bound zero_le_one fun q => by simp [hS]
    have hin : ∀ l ≤ m, ‖iteratedFDeriv ℝ l
        (fun z => star (U z) * coefficient L b (x + ε • z, t)) 0‖ ≤
          2 ^ m * (Q * scaledBound L ε (Finset.range (m + 1)) b x t) := fun l hl => by
      refine (norm_iteratedFDeriv_mul_le (contDiff_quaternion_star.comp hU') hd 0
        (mod_cast le_top)).trans ?_
      calc _ ≤ ∑ r ∈ Finset.range (l + 1),
            (l.choose r : ℝ) * (Q * scaledBound L ε (Finset.range (m + 1)) b x t) :=
            Finset.sum_le_sum fun r hr => by
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left (mul_le_mul (hs r ?_)
                (hbd _ (Finset.mem_range.2 ?_) t ht) (norm_nonneg _) (Real.exp_pos _).le)
                (Nat.cast_nonneg _)
              · rw [Finset.mem_range] at hr; omega
              · omega
        _ = 2 ^ l * (Q * scaledBound L ε (Finset.range (m + 1)) b x t) := by
            rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl)
            (mul_nonneg (Real.exp_pos _).le (h0 t))
    show ‖iteratedFDeriv ℝ k
      (fun z => star (U z) * coefficient L b (x + ε • z, t) * U z) 0‖ ≤ _
    refine (norm_iteratedFDeriv_mul_le ((contDiff_quaternion_star.comp hU').mul hd) hU' 0
      (mod_cast le_top)).trans ?_
    calc _ ≤ ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) *
          (2 ^ m * (Q * scaledBound L ε (Finset.range (m + 1)) b x t) * Q) :=
          Finset.sum_le_sum fun r hr => by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left (mul_le_mul (hin r ?_) (hU _ ?_ t ht)
              (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (h0 t))))
              (Nat.cast_nonneg _)
            · rw [Finset.mem_range] at hr; omega
            · omega
      _ = 2 ^ k * (2 ^ m * (Q * scaledBound L ε (Finset.range (m + 1)) b x t) * Q) := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; norm_num
      _ ≤ 2 ^ m * (2 ^ m * (Q * scaledBound L ε (Finset.range (m + 1)) b x t) * Q) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk)
            (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (h0 t)))
              (Real.exp_pos _).le)
      _ = _ := by rw [show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]; ring
  -- the iterated integral
  have hterm : ∀ k ≤ m, ‖iteratedFDeriv ℝ k (fun z => term γ j (z, 1)) 0‖ ≤
      (2 ^ m * R₁) ^ j / j.factorial := by
    intro k hk
    refine (norm_iteratedFDeriv_term_le_integral hγc
      (R := fun t => 4 ^ m * Q ^ 2 * scaledBound L ε (Finset.range (m + 1)) b x t)
      (continuous_const.mul hc)
      (fun t => mul_nonneg (by positivity) (h0 t)) hγb j k hk 1 ⟨zero_le_one, le_rfl⟩).trans ?_
    have hI : (0 : ℝ) ≤ ∫ t in (0 : ℝ)..1,
        4 ^ m * Q ^ 2 * scaledBound L ε (Finset.range (m + 1)) b x t :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ => mul_nonneg (by positivity) (h0 t)
    gcongr
    rw [intervalIntegral.integral_const_mul, hR₁]
    refine mul_le_mul_of_nonneg_left (hint.trans (hsum _ b _ subset_rfl (fun k hk =>
      (hB k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).trans (le_max_left _ _))
      (le_max_right _ _))) (by positivity)
  have he : (fun z => iteratedDeriv j (fun s : ℝ => fromBase L (a + s • b) (x + ε • z)) 0) =
      fun z => (j.factorial : ℝ) • (fromBase L a (x + ε • z) * term γ j (z, 1)) := by
    funext z
    rw [iteratedDeriv_fromBase_add_smul L ha hre hb j]
    rw [show term γ j (z, 1) = term (lineCoefficient L a b) j (x + ε • z, 1) from
      term_comp _ (fun z => x + ε • z) j z 1]
  have hU0 : ContDiff ℝ ∞ fun z : ℝ × Y => fromBase L a (x + ε • z) :=
    (contDiff_fromBase L ha).comp (by fun_prop)
  have ht0 : ContDiff ℝ ∞ fun z : ℝ × Y => term γ j (z, 1) :=
    (contDiff_term hγc j).comp (contDiff_id.prodMk contDiff_const)
  rw [he, iteratedFDeriv_const_smul_apply' ((hU0.mul ht0).contDiffAt.of_le (mod_cast le_top)),
    norm_smul, Real.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (norm_iteratedFDeriv_mul_le hU0 ht0 0 (mod_cast le_top)).trans ?_
  calc _ ≤ ∑ r ∈ Finset.range (i + 1),
        (i.choose r : ℝ) * (Q * ((2 ^ m * R₁) ^ j / j.factorial)) :=
        Finset.sum_le_sum fun r hr => by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (hterm _ (by omega)) (norm_nonneg _)
            (Real.exp_pos _).le) (Nat.cast_nonneg _)
          have := hU r (by rw [Finset.mem_range] at hr; omega) 1 ⟨zero_le_one, le_rfl⟩
          simp only [timeMap, one_mul, add_sub_cancel_right] at this
          exact this
    _ = 2 ^ i * (Q * ((2 ^ m * R₁) ^ j / j.factorial)) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)

end LinearTransport
