/-
Periods of the domains that a multiplication of the plane permutes.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Periods of permuted domains

Let `c` be a complex number of modulus other than one and let a family of connected open subsets
of the punctured plane be permuted by the multiplication by `c`, any two of them being equal or
disjoint.  The domains that some power of `c` fixes then all have the same period: their
preimages under the exponential map hold periodic curves, which must meet unless their directions
are the same primitive one.

This is what makes the two ends of a cylinder in a discrete group generate the same cyclic group.

## Main results

* `Kleinian.Gluing.exists_eq_add_zsmul_of_periodic`: a periodic curve and an arc across it meet
  up to a period;
* `Kleinian.Gluing.zpow_smul_eq_self_iff_of_domains`: two domains have the same period;
* `Kleinian.Gluing.zpow_smul_eq_self_iff_of_domains_sphere`: the same on the sphere, for a map
  conjugate to a multiplication.
-/

noncomputable section

open Set Function Topology Complex
open scoped Pointwise OnePoint

namespace Kleinian.Gluing

/-- A curve that advances by one in unit time and an arc that runs from below it to above it meet
up to an integer. -/
theorem exists_eq_add_intCast_of_periodic {γ δ : ℝ → ℂ} (hγ : Continuous γ) (hδ : Continuous δ)
    (hper : ∀ t, γ (t + 1) = γ t + 1) (hlow : ∀ t, (δ 0).im ≤ (γ t).im)
    (hhigh : ∀ t, (γ t).im ≤ (δ 1).im) :
    ∃ (t s : ℝ) (n : ℤ), γ t = δ s + n := by
  by_contra hne
  push Not at hne
  let E : ℝ × ℝ → ℂ := fun p => Complex.exp (2 * (Real.pi : ℂ) * I * (γ p.1 - δ p.2))
  have hE1 : ∀ p, E p ≠ 1 := fun p hp => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hp
    have h : γ p.1 - δ p.2 = n :=
      mul_left_cancel₀ two_pi_I_ne_zero (hn.trans (mul_comm _ _))
    exact hne p.1 p.2 n (by linear_combination h)
  let F : C(ℝ × ℝ, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨E p - 1, sub_ne_zero.2 (hE1 p)⟩, by fun_prop⟩
  have : SimplyConnectedSpace (ℝ × ℝ) := SimplyConnectedSpace.ofContractible _
  obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts F (0, 0)
    (Complex.log (F (0, 0)).1) (Subtype.ext (Complex.exp_log (F (0, 0)).2))
  have hexp : ∀ p, Complex.exp (L p) = E p - 1 := fun p =>
    congrArg Subtype.val (congr_fun hL p)
  have hconst : ∀ (f : ℝ → ℂ) (g : ℝ → ℂ), Continuous f → Continuous g →
      (∀ t, Complex.exp (f t) = Complex.exp (g t)) → ∀ t t', f t - g t = f t' - g t' := by
    intro f g hf hg he t t'
    have hk : ∀ u, ∃ k : ℤ, f u - g u = k * (2 * Real.pi * I) := fun u =>
      Complex.exp_eq_one_iff.1 (by rw [Complex.exp_sub, he, div_self (Complex.exp_ne_zero _)])
    choose k hk using hk
    have hc : Continuous fun u => (k u : ℝ) := by
      have : (fun u => (k u : ℝ)) = fun u => ((f u - g u) / (2 * Real.pi * I)).re := by
        funext u
        rw [hk u, mul_div_cancel_right₀ _ two_pi_I_ne_zero]
        simp
      rw [this]
      fun_prop
    have hkc : Continuous k := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hc
    rw [hk t, hk t', PreconnectedSpace.constant inferInstance hkc (x := t) (y := t')]
  have hEabs : ∀ p : ℝ × ℝ, ‖E p‖ = Real.exp (-2 * Real.pi * ((γ p.1).im - (δ p.2).im)) :=
    fun p => by simp [E, Complex.norm_exp]
  -- the winding number at time zero
  have h0 : ∀ t, L (t + 1, 0) = L (t, 0) := by
    intro t
    have hslit : ∀ u, 1 - E (u, 0) ∈ slitPlane := fun u => by
      have h1 : ‖E (u, 0)‖ ≤ 1 := by
        rw [hEabs, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos])
          (sub_nonneg.2 (hlow u))
      refine Complex.mem_slitPlane_iff.2 (or_iff_not_imp_right.2 fun him => ?_)
      have h2 : (E (u, 0)).re ≤ 1 := (Complex.re_le_norm _).trans h1
      rcases h2.eq_or_lt with h | h
      · refine absurd (Complex.ext (by simpa using h) ?_) (hE1 (u, 0))
        simpa using him
      · simpa using h
    have hc : Continuous fun u => Complex.log (1 - E (u, 0)) :=
      (show Continuous fun u => 1 - E (u, 0) by fun_prop).clog hslit
    have h := hconst (fun u => L (u, 0)) (fun u => Complex.log (1 - E (u, 0)) + Real.pi * I)
      (by fun_prop) (hc.add continuous_const) (fun u => by
        rw [hexp, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit u)),
          Complex.exp_pi_mul_I]
        ring) (t + 1) t
    have hp : E (t + 1, 0) = E (t, 0) := by
      simp only [E, hper]
      rw [show 2 * (Real.pi : ℂ) * I * (γ t + 1 - δ 0) =
        2 * (Real.pi : ℂ) * I * (γ t - δ 0) + 2 * (Real.pi : ℂ) * I by ring, Complex.exp_add,
        Complex.exp_two_pi_mul_I, mul_one]
    simp only [hp] at h
    linear_combination h
  -- and at time one
  have h1 : ∀ t, L (t + 1, 1) = L (t, 1) + 2 * Real.pi * I := by
    intro t
    have hslit : ∀ u, 1 - (E (u, 1))⁻¹ ∈ slitPlane := fun u => by
      have h1 : ‖(E (u, 1))⁻¹‖ ≤ 1 := by
        rw [norm_inv, hEabs, ← Real.exp_neg, Real.exp_le_one_iff]
        nlinarith [Real.pi_pos, hhigh u]
      refine Complex.mem_slitPlane_iff.2 (or_iff_not_imp_right.2 fun him => ?_)
      have h2 : ((E (u, 1))⁻¹).re ≤ 1 := (Complex.re_le_norm _).trans h1
      rcases h2.eq_or_lt with h | h
      · refine absurd (inv_eq_one.1 (Complex.ext (by simpa using h) ?_)) (hE1 (u, 1))
        simpa only [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero, not_not] using him
      · simpa only [Complex.sub_re, Complex.one_re, sub_pos] using h
    have hc : Continuous fun u => Complex.log (1 - (E (u, 1))⁻¹) :=
      (show Continuous fun u => 1 - (E (u, 1))⁻¹ from
        continuous_const.sub ((show Continuous fun u => E (u, 1) by fun_prop).inv₀
          fun u => Complex.exp_ne_zero _)).clog hslit
    have h := hconst (fun u => L (u, 1))
      (fun u => 2 * (Real.pi : ℂ) * I * (γ u - δ 1) + Complex.log (1 - (E (u, 1))⁻¹))
      (by fun_prop) (Continuous.add (by fun_prop) hc) (fun u => by
        rw [hexp, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit u))]
        show E (u, 1) - 1 = E (u, 1) * (1 - (E (u, 1))⁻¹)
        rw [mul_sub, mul_one, mul_inv_cancel₀ (Complex.exp_ne_zero _)]) (t + 1) t
    have hp : E (t + 1, 1) = E (t, 1) := by
      simp only [E, hper]
      rw [show 2 * (Real.pi : ℂ) * I * (γ t + 1 - δ 1) =
        2 * (Real.pi : ℂ) * I * (γ t - δ 1) + 2 * (Real.pi : ℂ) * I by ring, Complex.exp_add,
        Complex.exp_two_pi_mul_I, mul_one]
    simp only [hp, hper] at h
    linear_combination h
  -- the two numbers agree
  have h := hconst (fun s => L ((0 : ℝ) + 1, s)) (fun s => L ((0 : ℝ), s)) (by fun_prop)
    (by fun_prop) (fun s => by
      simp only [hexp, E, hper]
      rw [show 2 * (Real.pi : ℂ) * I * (γ 0 + 1 - δ s) =
        2 * (Real.pi : ℂ) * I * (γ 0 - δ s) + 2 * (Real.pi : ℂ) * I by ring, Complex.exp_add,
        Complex.exp_two_pi_mul_I, mul_one]) 0 1
  simp only [h0, h1, sub_self, add_sub_cancel_left] at h
  exact two_pi_I_ne_zero h.symm

/-- A curve with period `v` and an arc that runs from one side of it to the other meet up to a
multiple of `v`. -/
theorem exists_eq_add_zsmul_of_periodic {γ δ : ℝ → ℂ} {v : ℂ} (hv : v ≠ 0) (hγ : Continuous γ)
    (hδ : Continuous δ) (hper : ∀ t, γ (t + 1) = γ t + v)
    (hlow : ∀ t, (δ 0 / v).im ≤ (γ t / v).im) (hhigh : ∀ t, (γ t / v).im ≤ (δ 1 / v).im) :
    ∃ (t s : ℝ) (n : ℤ), γ t = δ s + n * v := by
  obtain ⟨t, s, n, h⟩ := exists_eq_add_intCast_of_periodic (γ := fun t => γ t / v)
    (δ := fun s => δ s / v) (hγ.div_const v) (hδ.div_const v)
    (fun t => by simp only [hper, add_div, div_self hv]) hlow hhigh
  refine ⟨t, s, n, ?_⟩
  field_simp at h
  linear_combination h

/-- A continuous arc of the unit interval extends periodically, up to its increment. -/
theorem exists_periodic_extension {p : ℝ → ℂ} (hp : Continuous p) {v : ℂ} (hv : p 1 = p 0 + v) :
    ∃ γ : ℝ → ℂ, Continuous γ ∧ (∀ t, γ (t + 1) = γ t + v) ∧
      ∀ t, ∃ (n : ℤ), ∃ s ∈ Icc (0 : ℝ) 1, γ t = p s + n * v := by
  let q : ℝ → ℂ := fun s => p s - s * v
  have hq : Continuous fun t : ℝ => q (Int.fract t) :=
    ContinuousOn.comp_fract'' (by fun_prop : Continuous q).continuousOn (by simp [q, hv])
  refine ⟨fun t => q (Int.fract t) + t * v, hq.add (by fun_prop), fun t => ?_, fun t => ?_⟩
  · simp only [Int.fract_add_one]
    push_cast
    ring
  · refine ⟨⌊t⌋, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    have h : (t : ℂ) = (⌊t⌋ : ℂ) + ((Int.fract t : ℝ) : ℂ) := by
      exact_mod_cast (Int.floor_add_fract t).symm
    simp only [q]
    linear_combination v * h

/-- An open connected set of the punctured plane with a period holds, under the exponential map,
a periodic curve with that period. -/
theorem exists_periodic_lift {U : Set ℂ} (hUo : IsOpen U) (hUc : IsConnected U) (h0 : (0 : ℂ) ∉ U)
    {w : ℂ} {k : ℤ} (hk : Complex.exp w ^ k • U = U) :
    ∃ (γ : ℝ → ℂ) (m : ℤ), Continuous γ ∧
      (∀ t, γ (t + 1) = γ t + (k * w + m * (2 * Real.pi * I))) ∧
      ∀ t, Complex.exp (γ t) ∈ U := by
  obtain ⟨z, hz⟩ := hUc.nonempty
  have hz' : Complex.exp w ^ k * z ∈ U := hk.subset (smul_mem_smul_set hz)
  obtain ⟨c, hc⟩ := (hUo.isConnected_iff_isPathConnected.1 hUc).joinedIn z hz _ hz'
  have hne : ∀ s, c s ≠ 0 := fun s h => h0 (h ▸ hc s)
  let F : C(ℝ, {z : ℂ // z ≠ 0}) :=
    ⟨fun s => ⟨c (projIcc 0 1 zero_le_one s), hne _⟩, by fun_prop⟩
  have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible _
  obtain ⟨p, ⟨-, hp⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts F 0
    (Complex.log (F 0).1) (Subtype.ext (Complex.exp_log (F 0).2))
  have hexp : ∀ s, Complex.exp (p s) = c (projIcc 0 1 zero_le_one s) := fun s =>
    congrArg Subtype.val (congr_fun hp s)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, p 1 - p 0 - k * w = m * (2 * Real.pi * I) := by
    refine Complex.exp_eq_one_iff.1 ?_
    rw [Complex.exp_sub, Complex.exp_sub, hexp, hexp, Complex.exp_int_mul]
    simp only [projIcc_left, projIcc_right]
    rw [show (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1) = 1 from rfl,
      show (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1) = 0 from rfl, c.target, c.source]
    have hz0 : z ≠ 0 := fun h => h0 (h ▸ hz)
    field_simp
  obtain ⟨γ, hγ, hper, hval⟩ := exists_periodic_extension p.continuous
    (v := k * w + m * (2 * Real.pi * I)) (by linear_combination hm)
  refine ⟨γ, m, hγ, hper, fun t => ?_⟩
  obtain ⟨n, s, -, hs⟩ := hval t
  rw [hs, show p s + n * (k * w + m * (2 * Real.pi * I)) =
    p s + ((k * n : ℤ) * w + (n * m : ℤ) * (2 * Real.pi * I)) by push_cast; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul, hexp,
    Complex.exp_two_pi_mul_I, _root_.one_zpow, mul_one, mul_comm, zpow_mul]
  have hn : ∀ n : ℤ, (Complex.exp w ^ k) ^ n • U = U := fun n => by
    have hk' : Units.mk0 _ (zpow_ne_zero k (Complex.exp_ne_zero w)) ∈
        MulAction.stabilizer ℂˣ U := hk
    simpa [Units.smul_def] using zpow_mem hk' n
  exact (hn n).subset (smul_mem_smul_set (hc _))

/-- The period of a periodic curve in a permuted domain is primitive in the lattice. -/
theorem isCoprime_of_periodic_lift {U : Set ℂ} {w : ℂ} (hw : w.re ≠ 0) {k m : ℤ} (hk : k ≠ 0)
    (hkU : Complex.exp w ^ k • U = U)
    (hmin : ∀ i : ℤ, Complex.exp w ^ i • U = U → k ∣ i)
    (hU : ∀ i : ℤ, Complex.exp w ^ i • U = U ∨ Disjoint (Complex.exp w ^ i • U) U)
    {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hper : ∀ t, γ (t + 1) = γ t + (k * w + m * (2 * Real.pi * I)))
    (hin : ∀ t, Complex.exp (γ t) ∈ U) : IsCoprime k m := by
  set v : ℂ := k * w + m * (2 * Real.pi * I) with hvdef
  have hv : v ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp [hvdef, hk, hw] at this
  obtain ⟨k', hk'⟩ : (Int.gcd k m : ℤ) ∣ k := Int.gcd_dvd_left _ _
  obtain ⟨m', hm'⟩ : (Int.gcd k m : ℤ) ∣ m := Int.gcd_dvd_right _ _
  set d : ℤ := (Int.gcd k m : ℤ) with hd
  have hd0 : d ≠ 0 := fun h => hk (by rw [hk', h, zero_mul])
  set v' : ℂ := k' * w + m' * (2 * Real.pi * I) with hv'def
  have hvv : v = d * v' := by
    rw [hvdef, hv'def, hk', hm']; push_cast; ring
  have hh : ∀ u, ((u + v') / v).im = (u / v).im := fun u => by
    rw [add_div, Complex.add_im, hvv,
      div_mul_cancel_right₀ (fun h => hv (by rw [hvv, h, mul_zero])),
      ← Complex.ofReal_intCast, ← Complex.ofReal_inv, Complex.ofReal_im, add_zero]
  -- the heights of the curve are bounded and attained
  let φ : ℝ → ℝ := fun t => (γ t / v).im
  have hφ : Continuous φ := Complex.continuous_im.comp (hγ.div_const v)
  have hφp : Periodic φ 1 := fun t => by simp [φ, hper, add_div, div_self hv]
  obtain ⟨a, -, ha⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    hφ.continuousOn
  obtain ⟨b, -, hb⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    hφ.continuousOn
  have hfr : ∀ t, φ t = φ (Int.fract t) := fun t => by
    conv_lhs => rw [← Int.floor_add_fract t, add_comm]
    simpa using hφp.int_mul ⌊t⌋ (Int.fract t)
  have hab : ∀ t, φ a ≤ φ t ∧ φ t ≤ φ b := fun t => by
    rw [hfr t]
    exact ⟨ha ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      hb ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩⟩
  obtain ⟨t, s, n, hts⟩ := exists_eq_add_zsmul_of_periodic hv hγ
    (δ := fun s : ℝ => γ ((1 - s) * a + s * b) + v') (by fun_prop) hper
    (fun t => by simpa [hh] using (hab t).1) (fun t => by simpa [hh] using (hab t).2)
  have hUk' : Complex.exp w ^ k' • U = U := by
    rcases hU (k' + n * k) with h | h
    · have hn : Complex.exp w ^ (n * k) • U = U := by
        have hk' : Units.mk0 _ (zpow_ne_zero k (Complex.exp_ne_zero w)) ∈
            MulAction.stabilizer ℂˣ U := hkU
        rw [mul_comm, zpow_mul]
        simpa [Units.smul_def] using zpow_mem hk' n
      rwa [zpow_add₀ (Complex.exp_ne_zero w), mul_smul, hn] at h
    · refine absurd h (Set.not_disjoint_iff.2 ⟨Complex.exp (γ t), ?_, hin t⟩)
      rw [hts, show γ ((1 - s) * a + s * b) + v' + n * v =
        γ ((1 - s) * a + s * b) + ((k' + n * k : ℤ) * w + (m' + n * m : ℤ) * (2 * Real.pi * I)) by
          rw [hvdef, hv'def]; push_cast; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul,
        Complex.exp_two_pi_mul_I, _root_.one_zpow, mul_one]
      exact ⟨_, hin _, mul_comm _ _⟩
  have h1 : d = 1 := by
    obtain ⟨j, hj⟩ := hmin k' hUk'
    have hk0 : k' ≠ 0 := fun h => hk (by rw [hk', h, mul_zero])
    have hdj : d * j = 1 := by
      have h2 : k' * (d * j) = k' * 1 := by rw [mul_one]; nth_rw 2 [hj]; rw [hk']; ring
      exact mul_left_cancel₀ hk0 h2
    exact Int.eq_one_of_mul_eq_one_right (by rw [hd]; exact Int.natCast_nonneg _) hdj
  exact Int.isCoprime_iff_gcd_eq_one.2 (by rw [hd] at h1; exact_mod_cast h1)

/-- **Permuted domains have one period.**  Let `c` have modulus other than one and let `U` and
`V` be connected open subsets of the punctured plane, such that each translate of either by a
power of `c` equals or misses each translate of either.  If non-trivial powers of `c` fix `U` and
`V`, then the same powers fix both. -/
theorem zpow_smul_eq_self_iff_of_domains {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ ≠ 1) {U V : Set ℂ}
    (hUo : IsOpen U) (hVo : IsOpen V) (hUc : IsConnected U) (hVc : IsConnected V)
    (hU0 : (0 : ℂ) ∉ U) (hV0 : (0 : ℂ) ∉ V)
    (hUU : ∀ i : ℤ, c ^ i • U = U ∨ Disjoint (c ^ i • U) U)
    (hVV : ∀ i : ℤ, c ^ i • V = V ∨ Disjoint (c ^ i • V) V)
    (hVU : ∀ i : ℤ, c ^ i • V = U ∨ Disjoint (c ^ i • V) U)
    (hU : ∃ k : ℤ, k ≠ 0 ∧ c ^ k • U = U) (hV : ∃ l : ℤ, l ≠ 0 ∧ c ^ l • V = V) (n : ℤ) :
    c ^ n • U = U ↔ c ^ n • V = V := by
  obtain ⟨w, rfl⟩ : ∃ w, Complex.exp w = c := ⟨_, Complex.exp_log hc0⟩
  have hw : w.re ≠ 0 := fun h => hc (by rw [Complex.norm_exp, h, Real.exp_zero])
  -- periods of translates
  by_cases hsame : ∃ i : ℤ, Complex.exp w ^ i • V = U
  · obtain ⟨i, rfl⟩ := hsame
    rw [← mul_smul, mul_comm, mul_smul]
    exact smul_left_cancel_iff (Units.mk0 _ (zpow_ne_zero i (Complex.exp_ne_zero w)))
  push Not at hsame
  -- the least periods
  have hgen : ∀ W : Set ℂ, (∃ k : ℤ, k ≠ 0 ∧ Complex.exp w ^ k • W = W) →
      ∃ k : ℤ, 0 < k ∧ ∀ i : ℤ, Complex.exp w ^ i • W = W ↔ k ∣ i := by
    rintro W ⟨k, hk, hkW⟩
    let S : AddSubgroup ℤ := Subgroup.toAddSubgroup'
      ((MulAction.stabilizer ℂˣ W).comap (zpowersHom ℂˣ (Units.mk0 _ (Complex.exp_ne_zero w))))
    have hS : ∀ i : ℤ, i ∈ S ↔ Complex.exp w ^ i • W = W := fun i => by
      show zpowersHom ℂˣ _ (Multiplicative.ofAdd i) • W = W ↔ _
      simp [Units.smul_def]
    obtain ⟨g, hg⟩ := Int.subgroup_cyclic S
    have hmem : ∀ i : ℤ, Complex.exp w ^ i • W = W ↔ g ∣ i := fun i => by
      rw [← hS, hg, ← AddSubgroup.zmultiples_eq_closure, Int.mem_zmultiples_iff]
    have hg0 : g ≠ 0 := fun h => hk (by simpa [h] using (hmem k).1 hkW)
    exact ⟨|g|, abs_pos.2 hg0, fun i => by rw [hmem, abs_dvd]⟩
  obtain ⟨k, hk0, hk⟩ := hgen U hU
  obtain ⟨l, hl0, hl⟩ := hgen V hV
  obtain ⟨γ, m, hγ, hγp, hγU⟩ := exists_periodic_lift hUo hUc hU0 ((hk k).2 dvd_rfl)
  obtain ⟨η, m', hη, hηp, hηV⟩ := exists_periodic_lift hVo hVc hV0 ((hl l).2 dvd_rfl)
  have hkm := isCoprime_of_periodic_lift hw hk0.ne' ((hk k).2 dvd_rfl) (fun i => (hk i).1) hUU
    hγ hγp hγU
  have hlm := isCoprime_of_periodic_lift hw hl0.ne' ((hl l).2 dvd_rfl) (fun i => (hl i).1) hVV
    hη hηp hηV
  -- the two directions are the same
  have hpar : k * m' = l * m := by
    by_contra hne
    set v : ℂ := k * w + m * (2 * Real.pi * I) with hvdef
    set u : ℂ := l * w + m' * (2 * Real.pi * I) with hudef
    have hv : v ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp [hvdef, hk0.ne', hw] at this
    have hh : (u / v).im ≠ 0 := fun h => by
      have hr : u = ((u / v).re : ℂ) * v := by
        conv_lhs => rw [← div_mul_cancel₀ u hv]
        congr 1
        exact Complex.ext rfl (by simpa using h)
      have hre := congrArg Complex.re hr
      have him := congrArg Complex.im hr
      simp [hudef, hvdef] at hre him
      apply hne
      have h2 : ((k : ℝ) * m') * (w.re * (2 * Real.pi)) = ((l : ℝ) * m) * (w.re * (2 * Real.pi)) := by
        linear_combination ((k : ℝ) * w.re) * him - ((k : ℝ) * w.im + m * (2 * Real.pi)) * hre
      exact_mod_cast mul_right_cancel₀ (mul_ne_zero hw (by positivity)) h2
    let φ : ℝ → ℝ := fun t => (γ t / v).im
    have hφ : Continuous φ := Complex.continuous_im.comp (hγ.div_const v)
    obtain ⟨M, hM⟩ : ∃ M, ∀ t, |φ t| ≤ M := by
      have hφp : Periodic φ 1 := fun t => by simp [φ, hγp, add_div, div_self hv]
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
        hφ.continuousOn
      refine ⟨M, fun t => ?_⟩
      conv_lhs => rw [← Int.floor_add_fract t, add_comm]
      have hp := hφp.int_mul ⌊t⌋ (Int.fract t)
      rw [mul_one] at hp
      rw [hp]
      simpa using hM _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have hηn : ∀ j : ℤ, η (j : ℝ) = η 0 + j * u := fun j => by
      induction j with
      | zero => simp
      | succ i ih => push_cast at ih ⊢; rw [hηp, ih]; ring
      | pred i ih =>
        push_cast at ih ⊢
        have := hηp (-(i : ℝ) - 1)
        rw [sub_add_cancel, ih] at this
        linear_combination -this
    have hline : ∀ j : ℤ, (η (j : ℝ) / v).im = (η 0 / v).im + j * (u / v).im := fun j => by
      rw [hηn, add_div, Complex.add_im, mul_div_assoc, ← Complex.ofReal_intCast,
        Complex.im_ofReal_mul]
    obtain ⟨A, hA⟩ : ∃ A : ℤ, (η (A : ℝ) / v).im ≤ -M := by
      obtain ⟨j, hj⟩ := exists_nat_gt (|(η 0 / v).im + M| / |(u / v).im|)
      rw [div_lt_iff₀ (abs_pos.2 hh)] at hj
      have := le_abs_self ((η 0 / v).im + M)
      rcases lt_or_gt_of_ne hh with h | h
      · exact ⟨j, by rw [hline, abs_of_neg h] at *; push_cast; nlinarith⟩
      · exact ⟨-j, by rw [hline, abs_of_pos h] at *; push_cast; nlinarith⟩
    obtain ⟨B, hB⟩ : ∃ B : ℤ, M ≤ (η (B : ℝ) / v).im := by
      obtain ⟨j, hj⟩ := exists_nat_gt (|M - (η 0 / v).im| / |(u / v).im|)
      rw [div_lt_iff₀ (abs_pos.2 hh)] at hj
      have := le_abs_self (M - (η 0 / v).im)
      rcases lt_or_gt_of_ne hh with h | h
      · exact ⟨-j, by rw [hline, abs_of_neg h] at *; push_cast; nlinarith⟩
      · exact ⟨j, by rw [hline, abs_of_pos h] at *; push_cast; nlinarith⟩
    obtain ⟨t, s, j, hts⟩ := exists_eq_add_zsmul_of_periodic hv hγ
      (δ := fun s : ℝ => η ((1 - s) * A + s * B)) (by fun_prop) hγp
      (fun t => by simpa using hA.trans (abs_le.1 (hM t)).1)
      (fun t => by simpa using (abs_le.1 (hM t)).2.trans hB)
    refine Set.not_disjoint_iff.2 ⟨Complex.exp (γ t), ?_, hγU t⟩
      ((hVU (j * k)).resolve_left (hsame _))
    rw [hts, hvdef, show η ((1 - s) * A + s * B) + j * (k * w + m * (2 * Real.pi * I)) =
      η ((1 - s) * A + s * B) + ((j * k : ℤ) * w + (j * m : ℤ) * (2 * Real.pi * I)) by
        push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul,
      Complex.exp_two_pi_mul_I, _root_.one_zpow, mul_one]
    exact ⟨_, hηV _, mul_comm _ _⟩
  have hkl : k = l :=
    Int.dvd_antisymm hk0.le hl0.le (hkm.dvd_of_dvd_mul_right ⟨m', hpar.symm⟩)
      (hlm.dvd_of_dvd_mul_right ⟨m, hpar⟩)
  rw [hk, hl, hkl]

/-- **Permuted domains of the sphere have one period.**  Let `r` be conjugate to the
multiplication by `c`, of modulus other than one, by a homeomorphism `φ` of the sphere, and let
`U` and `V` be connected open sets without its two fixed points, each translate of either by a
power of `r` being equal to or disjoint from each translate of either.  If non-trivial powers of
`r` fix `U` and `V`, then the same powers fix both. -/
theorem zpow_smul_eq_self_iff_of_domains_sphere {G : Type*} [Group G]
    [MulAction G (OnePoint ℂ)] {r : G} (φ : OnePoint ℂ ≃ₜ OnePoint ℂ) {c : ℂ} (hc0 : c ≠ 0)
    (hc : ‖c‖ ≠ 1) (hφ : ∀ z : ℂ, r • φ z = φ ((c * z : ℂ) : OnePoint ℂ))
    {U V : Set (OnePoint ℂ)} (hUo : IsOpen U) (hVo : IsOpen V) (hUc : IsConnected U)
    (hVc : IsConnected V) (hU0 : φ (0 : ℂ) ∉ U) (hV0 : φ (0 : ℂ) ∉ V) (hUi : φ ∞ ∉ U)
    (hVi : φ ∞ ∉ V) (hUU : ∀ i : ℤ, r ^ i • U = U ∨ Disjoint (r ^ i • U) U)
    (hVV : ∀ i : ℤ, r ^ i • V = V ∨ Disjoint (r ^ i • V) V)
    (hVU : ∀ i : ℤ, r ^ i • V = U ∨ Disjoint (r ^ i • V) U)
    (hU : ∃ k : ℤ, k ≠ 0 ∧ r ^ k • U = U) (hV : ∃ l : ℤ, l ≠ 0 ∧ r ^ l • V = V) (n : ℤ) :
    r ^ n • U = U ↔ r ^ n • V = V := by
  let ψ : ℂ → OnePoint ℂ := fun z => φ z
  have hψ : IsOpenEmbedding ψ := φ.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have hrange : ∀ p, p ≠ φ ∞ → ∃ z, ψ z = p := fun p hp => by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 fun e : φ.symm p = ∞ =>
      hp (by rw [← φ.apply_symm_apply p, e])
    exact ⟨z, by simp only [ψ, hz, φ.apply_symm_apply]⟩
  have hiter : ∀ (i : ℤ) (z : ℂ), r ^ i • ψ z = ψ (c ^ i * z) := fun i => by
    induction i with
    | zero => simp
    | succ j ih =>
      intro z
      rw [zpow_add_one, mul_smul, hφ, ih, zpow_add_one₀ hc0, mul_assoc]
    | pred j ih =>
      intro z
      have h := hφ (c⁻¹ * z)
      rw [mul_inv_cancel_left₀ hc0] at h
      rw [zpow_sub_one, mul_smul, show r⁻¹ • ψ z = ψ (c⁻¹ * z) from inv_smul_eq_iff.2 h.symm,
        ih, zpow_sub_one₀ hc0, mul_assoc]
  have himage : ∀ (i : ℤ) (A : Set ℂ), ψ '' (c ^ i • A) = r ^ i • ψ '' A := fun i A => by
    rw [← image_smul, ← image_smul, image_image, image_image]
    exact image_congr fun z _ => (hiter i z).symm
  have hpull : ∀ W : Set (OnePoint ℂ), φ ∞ ∉ W → ψ '' (ψ ⁻¹' W) = W := fun W hW =>
    image_preimage_eq_of_subset fun p hp => hrange p fun e => hW (e ▸ hp)
  have hconn : ∀ W : Set (OnePoint ℂ), φ ∞ ∉ W → IsConnected W → IsConnected (ψ ⁻¹' W) :=
    fun W hW hWc => ⟨(hWc.nonempty).elim fun p hp => (hrange p fun e => hW (e ▸ hp)).elim
      fun z hz => ⟨z, show ψ z ∈ W from hz ▸ hp⟩,
      hψ.isInducing.isPreconnected_image.1 ((hpull W hW).symm ▸ hWc.isPreconnected)⟩
  have htr : ∀ (i : ℤ) (A B : Set (OnePoint ℂ)), φ ∞ ∉ A → φ ∞ ∉ B →
      (c ^ i • ψ ⁻¹' A = ψ ⁻¹' B ↔ r ^ i • A = B) ∧
      (Disjoint (r ^ i • A) B → Disjoint (c ^ i • ψ ⁻¹' A) (ψ ⁻¹' B)) := fun i A B hA hB => by
    constructor
    · rw [← hψ.injective.image_injective.eq_iff, himage, hpull A hA, hpull B hB]
    · intro h
      rw [← disjoint_image_iff hψ.injective, himage, hpull A hA, hpull B hB]
      exact h
  rw [← (htr n U U hUi hUi).1, ← (htr n V V hVi hVi).1]
  exact zpow_smul_eq_self_iff_of_domains hc0 hc (hUo.preimage hψ.continuous)
    (hVo.preimage hψ.continuous) (hconn U hUi hUc) (hconn V hVi hVc) hU0 hV0
    (fun i => (hUU i).imp (htr i U U hUi hUi).1.2 (htr i U U hUi hUi).2)
    (fun i => (hVV i).imp (htr i V V hVi hVi).1.2 (htr i V V hVi hVi).2)
    (fun i => (hVU i).imp (htr i V U hVi hUi).1.2 (htr i V U hVi hUi).2)
    (hU.imp fun k hk => ⟨hk.1, (htr k U U hUi hUi).1.2 hk.2⟩)
    (hV.imp fun l hl => ⟨hl.1, (htr l V V hVi hVi).1.2 hl.2⟩) n

end Kleinian.Gluing
