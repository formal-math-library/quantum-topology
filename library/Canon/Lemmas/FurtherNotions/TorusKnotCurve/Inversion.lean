/-
Lagrange inversion on the spectral curve of a torus knot.
-/
import Canon.Lemmas.Homfly.TorusKnot.Junction
import Canon.Lemmas.Homfly.TorusKnot.LocalCoordinate
import Canon.Lemmas.TopologicalVertex.OneLeg.Unstable

/-!
# The series in a local coordinate of the curve of a torus knot

In a coordinate `ξ` with `X = ξ^P` on the curve of `T(P, Q)` the function `s` and the logarithm of
`V` have series whose coefficients are finite sums, by Lagrange inversion.

## Main definition

* `FurtherNotions.TorusKnotCurve.discSum`: the sum in the coefficients.

## Main results

* `FurtherNotions.TorusKnotCurve.coeff_taylorSeries_vPow`: the coefficients of a power of `V`.
* `FurtherNotions.TorusKnotCurve.iteratedDeriv_localCoordinate`: the series of `s`.
* `FurtherNotions.TorusKnotCurve.iteratedDeriv_neg_log_conifoldV`: the series of `-log V`.
-/

noncomputable section

namespace FurtherNotions.TorusKnotCurve

open Filter Homfly.TorusKnot TopologicalRecursion
open scoped Topology Nat

/-- The sum `∑_ℓ (-1)^(n-ℓ) (n choose ℓ) λ^ℓ ∏_j (a - j)` over `0 ≤ ℓ ≤ n` and
`-ℓ < j < n - ℓ`. -/
def discSum (lam a : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ (n - k) * n.choose k * lam ^ k *
    ∏ j ∈ Finset.Ioo (-(k : ℤ)) (n - k), (a - j)

/-- The product over the integers between `-k` and `m`, times the missing factor. -/
theorem mul_prod_Ioo (a : ℂ) (k m : ℕ) (h : 0 < k + m) :
    a * ∏ j ∈ Finset.Ioo (-(k : ℤ)) m, (a - j) =
      (∏ t ∈ Finset.range k, (a + t)) * ∏ t ∈ Finset.range m, (a - t) := by
  induction m with
  | zero =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    clear h
    induction n with
    | zero => simp [show Finset.Ioo (-1 : ℤ) 0 = ∅ from rfl]
    | succ n ih =>
      have e : Finset.Ioo (-((n + 1 + 1 : ℕ) : ℤ)) (0 : ℕ) =
          insert (-((n + 1 : ℕ) : ℤ)) (Finset.Ioo (-((n + 1 : ℕ) : ℤ)) (0 : ℕ)) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_Ioo]
        omega
      rw [e, Finset.prod_insert (by simp), mul_left_comm, ih, Finset.prod_range_succ _ (n + 1)]
      push_cast
      ring
  | succ m ih =>
    rcases Nat.eq_zero_or_pos (k + m) with h0 | h0
    · obtain ⟨rfl, rfl⟩ : k = 0 ∧ m = 0 := by omega
      simp [show Finset.Ioo (0 : ℤ) 1 = ∅ from rfl]
    · have e : Finset.Ioo (-(k : ℤ)) (m + 1 : ℕ) = insert (m : ℤ) (Finset.Ioo (-(k : ℤ)) m) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_Ioo]
        omega
      rw [e, Finset.prod_insert (by simp), mul_left_comm, ih h0, Finset.prod_range_succ _ m]
      push_cast
      ring

/-- **The coefficients of a power of `V`.** -/
theorem coeff_taylorSeries_vPow (lam a : ℂ) {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n (taylorSeries (vPow lam a)) = a * discSum lam a n / n ! := by
  have h0 : taylorSeries (fun s => vPow 0 (-a) (lam * s)) =
      PowerSeries.mk fun n => TopologicalVertex.OneLeg.powerCoeff (-a) n * lam ^ n := by
    have hl : Tendsto (fun s : ℂ => lam * s) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul lam).tendsto 0
    refine taylorSeries_eq_of_hasSum ?_
    filter_upwards [hl.eventually (hasSum_taylorSeries (analyticAt_vPow 0 (-a)))] with s hs
    refine hs.congr_fun fun n => ?_
    rw [TopologicalVertex.OneLeg.coeff_taylorSeries_vPow_zero, mul_pow, mul_assoc]
  have h1 : vPow lam a = fun s => vPow 0 a s * vPow 0 (-a) (lam * s) := by
    funext s
    simp only [vPow, vLog, ← Complex.exp_add]
    congr 1
    simp
    ring
  have h2 : AnalyticAt ℂ (fun s => vPow 0 (-a) (lam * s)) 0 :=
    AnalyticAt.fun_comp (by simpa using analyticAt_vPow 0 (-a))
      (analyticAt_const.fun_mul analyticAt_id)
  rw [h1, taylorSeries_mul (analyticAt_vPow 0 a) h2, h0, mul_comm (taylorSeries _),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, discSum, Finset.mul_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h3 := mul_prod_Ioo a k (n - k) (by omega)
  rw [Nat.cast_sub hk'] at h3
  have h4 : ∏ t ∈ Finset.range (n - k), ((t : ℂ) - a) =
      (-1) ^ (n - k) * ∏ t ∈ Finset.range (n - k), (a - t) := by
    simp only [← neg_sub a, Finset.prod_neg, Finset.card_range]
  rw [PowerSeries.coeff_mk, TopologicalVertex.OneLeg.coeff_taylorSeries_vPow_zero,
    TopologicalVertex.OneLeg.powerCoeff, TopologicalVertex.OneLeg.powerCoeff, h4,
    Nat.cast_choose ℂ hk']
  have : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (n - k).factorial_ne_zero
  simp only [sub_neg_eq_add, add_comm _ a]
  field_simp
  linear_combination -lam ^ k * h3

variable {P : ℕ} {Q : ℤ} {l : ℂˣ} {S : ℂ → ℂ}

/-- The constant of a local coordinate is its derivative, and a root of a power of `l`. -/
theorem localCoordinate_scale (h : IsLocalCoordinate P Q l S) : deriv S 0 ^ P = (l : ℂ) ^ (Q - P) ∧
    ∀ᶠ z in 𝓝 0, zetaCoord ((Q : ℂ) / P) ((l : ℂ) ^ 2) (S z) = deriv S 0 * z := by
  obtain ⟨κ, -, hP, hκ⟩ := h.exists_scale h.1
  have hρ : HasDerivAt (zetaCoord ((Q : ℂ) / P) ((l : ℂ) ^ 2)) 1 (S 0) := by
    rw [h.2.2.1, ← deriv_zetaCoord_zero ((Q : ℂ) / P) ((l : ℂ) ^ 2)]
    exact (analyticAt_zetaCoord _ _).differentiableAt.hasDerivAt
  have h1 := (hρ.comp 0 h.2.1.differentiableAt.hasDerivAt).unique
    (((hasDerivAt_id' (0 : ℂ)).const_mul κ).congr_of_eventuallyEq hκ)
  rw [one_mul, mul_one] at h1
  rw [h1]
  exact ⟨hP, hκ⟩

/-- The coefficients of a differential in a local coordinate. -/
theorem coeff_taylorSeries_comp (h : IsLocalCoordinate P Q l S) {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (n : ℕ) : PowerSeries.coeff n (taylorSeries fun z => u (S z) * deriv S z) =
      deriv S 0 ^ (n + 1) * PowerSeries.coeff n
        (taylorSeries fun s => u s * vPow ((l : ℂ) ^ 2) ((Q : ℂ) / P * (n + 1)) s) := by
  rw [coeff_taylorSeries_comp_of_scale hu h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.1
    (localCoordinate_scale h).2, coordCoeff_zetaCoord, zetaCoeff]
  have h1 := residue_mul_inv_zpow (hu.fun_mul (analyticAt_vPow ((l : ℂ) ^ 2) ((Q : ℂ) / P * (n + 1))))
    (n : ℤ)
  rw [if_pos (by omega), Int.toNat_natCast] at h1
  rw [← h1]
  congr 2
  funext s
  push_cast
  ring

/-- **The series of `s` in a local coordinate.** -/
theorem iteratedDeriv_localCoordinate (h : IsLocalCoordinate P Q l S) {n : ℕ} (hn : 2 ≤ n) :
    iteratedDeriv n S 0 =
      deriv S 0 ^ n * (Q / P * n * discSum ((l : ℂ) ^ 2) ((Q : ℂ) / P * n) (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := coeff_taylorSeries_comp h (u := fun _ => 1) analyticAt_const m
  simp only [one_mul] at h1
  rw [show (fun z => deriv S z) = deriv S from rfl,
    show (fun s => vPow ((l : ℂ) ^ 2) ((Q : ℂ) / P * (m + 1)) s) =
      vPow ((l : ℂ) ^ 2) ((Q : ℂ) / P * (m + 1)) from rfl, coeff_taylorSeries_vPow _ _ (by omega),
    taylorSeries, PowerSeries.coeff_mk, ← iteratedDeriv_succ', mul_div_assoc', div_left_inj'
      (Nat.cast_ne_zero.2 m.factorial_ne_zero)] at h1
  rw [h1, Nat.add_sub_cancel]
  push_cast
  rfl

/-- The coefficients of a power of `V` depend continuously on the exponent. -/
theorem continuous_coeff_taylorSeries_vPow (lam : ℂ) (n : ℕ) :
    Continuous fun a => PowerSeries.coeff n (taylorSeries (vPow lam a)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : (fun a => PowerSeries.coeff 0 (taylorSeries (vPow lam a))) = fun _ => 1 := by
      funext a
      simp [vPow, vLog_zero]
    rw [h]
    exact continuous_const
  · simp only [coeff_taylorSeries_vPow lam _ hn, discSum]
    fun_prop

/-- The coefficients of `V^a dlog V`. -/
theorem coeff_taylorSeries_deriv_vLog_mul (lam a : ℂ) (n : ℕ) :
    PowerSeries.coeff n (taylorSeries fun s => deriv (vLog lam) s * vPow lam a s) =
      discSum lam a (n + 1) / n ! := by
  have h1 : ∀ a, a * PowerSeries.coeff n (taylorSeries fun s => deriv (vLog lam) s * vPow lam a s) =
      a * (discSum lam a (n + 1) / n !) := fun a => by
    have h2 : deriv (vPow lam a) =ᶠ[𝓝 0] fun s => a * (deriv (vLog lam) s * vPow lam a s) := by
      filter_upwards [(analyticAt_vLog lam).eventually_analyticAt] with s hs
      refine ((hs.differentiableAt.hasDerivAt.const_mul a).cexp).deriv.trans ?_
      rw [vPow]
      ring
    have h3 := congrArg (PowerSeries.coeff n) (taylorSeries_deriv (vPow lam a))
    rw [taylorSeries_congr h2, taylorSeries_mul analyticAt_const
      ((analyticAt_vLog lam).deriv.fun_mul (analyticAt_vPow lam a)), taylorSeries_const,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative,
      coeff_taylorSeries_vPow lam a n.succ_pos, Nat.factorial_succ] at h3
    rw [h3]
    have : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    push_cast
    field_simp
  have h2 : Continuous fun a =>
      PowerSeries.coeff n (taylorSeries fun s => deriv (vLog lam) s * vPow lam a s) := by
    simp only [taylorSeries_mul (analyticAt_vLog lam).deriv (analyticAt_vPow lam _),
      PowerSeries.coeff_mul]
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_coeff_taylorSeries_vPow lam i.2)
  have h3 : Continuous fun a => discSum lam a (n + 1) / n ! := by
    unfold discSum
    fun_prop
  exact congrFun (h2.ext_on (dense_compl_singleton 0) h3 fun a ha =>
    mul_left_cancel₀ (show a ≠ 0 from ha) (h1 a)) a

/-- Near `0` the branch of the logarithm is the principal one. -/
theorem eventually_log_conifoldV (l : ℂˣ) :
    ∀ᶠ s in 𝓝 0, -Complex.log (conifoldV l s) = vLog ((l : ℂ) ^ 2) s := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), 1 - s ≠ 0 ∧ 1 - (l : ℂ) ^ 2 * s ≠ 0 :=
    ((by fun_prop : ContinuousAt (fun s : ℂ => 1 - s) 0).eventually_ne (by simp)).and
      ((by fun_prop : ContinuousAt (fun s : ℂ => 1 - (l : ℂ) ^ 2 * s) 0).eventually_ne (by simp))
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), (-vLog ((l : ℂ) ^ 2) s).im ∈ Set.Ioo (-Real.pi) Real.pi := by
    have h3 : ContinuousAt (fun s => (-vLog ((l : ℂ) ^ 2) s).im) 0 :=
      Complex.continuous_im.continuousAt.comp (analyticAt_vLog _).continuousAt.neg
    exact h3.eventually (isOpen_Ioo.mem_nhds (by simp [vLog_zero, Real.pi_pos]))
  filter_upwards [h1, h2] with s ⟨e1, e2⟩ h3
  have h4 : conifoldV l s = Complex.exp (-vLog ((l : ℂ) ^ 2) s) := by
    rw [vLog, neg_sub, Complex.exp_sub, Complex.exp_log e2, Complex.exp_log e1, conifoldV]
  rw [h4, Complex.log_exp h3.1 h3.2.le, neg_neg]

/-- **The series of `-log V` in a local coordinate.** -/
theorem iteratedDeriv_neg_log_conifoldV (h : IsLocalCoordinate P Q l S) {n : ℕ} (hn : 0 < n) :
    iteratedDeriv n (fun z => -Complex.log (conifoldV l (S z))) 0 =
      deriv S 0 ^ n * discSum ((l : ℂ) ^ 2) ((Q : ℂ) / P * n) n := by
  set lam := (l : ℂ) ^ 2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hlim : Tendsto S (𝓝 0) (𝓝 0) := by simpa [h.2.2.1] using h.2.1.continuousAt.tendsto
  have hd : deriv (fun z => vLog lam (S z)) =ᶠ[𝓝 0] fun z => deriv (vLog lam) (S z) * deriv S z := by
    filter_upwards [hlim.eventually (analyticAt_vLog lam).eventually_analyticAt,
      h.2.1.eventually_analyticAt] with z h1 h2
    exact (h1.differentiableAt.hasDerivAt.comp z h2.differentiableAt.hasDerivAt).deriv
  have h1 := coeff_taylorSeries_comp h (analyticAt_vLog lam).deriv m
  rw [← taylorSeries_congr hd, coeff_taylorSeries_deriv_vLog_mul, taylorSeries,
    PowerSeries.coeff_mk, ← iteratedDeriv_succ', mul_div_assoc', div_left_inj'
      (Nat.cast_ne_zero.2 m.factorial_ne_zero)] at h1
  have h2 : (fun z => -Complex.log (conifoldV l (S z))) =ᶠ[𝓝 0] fun z => vLog lam (S z) :=
    hlim.eventually (eventually_log_conifoldV l)
  rw [h2.iteratedDeriv_eq (m + 1), h1]
  push_cast
  rfl

end FurtherNotions.TorusKnotCurve
