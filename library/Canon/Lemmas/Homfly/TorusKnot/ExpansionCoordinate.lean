/-
Coefficients of differentials in the coordinate `ζ = s V^(-f)` at the origin.
-/
import Canon.Lemmas.Homfly.TorusKnot.Structure
import Canon.Lemmas.TopologicalRecursion.CoordinateTest

/-!
# The coordinate of the expansion

`zetaCoeff f lam u m` is the coefficient of `ζ^(m-1) dζ` of the differential `u ds` at `0`, for an
integer `m`, so the coefficient of `ζ^m` of the function `u s / (1 - f θ log V)`.

## Main results

* `Homfly.TorusKnot.zetaCoeff_mul`: the product rule with poles.
* `Homfly.TorusKnot.eventually_eq_zero_of_zetaCoeff_eq_zero`: the coefficients determine the germ.
* `Homfly.TorusKnot.exists_analyticAt_of_zetaCoeff_nonpos`: no exponents `≤ 0`, no pole.
* `Homfly.TorusKnot.zetaCoeff_vLog`: the expansion of `log V`.
* `Homfly.TorusKnot.deriv_coordTest_eq`: a polynomial in `1 / s` with the singular part of the
  annulus is the bidifferential at the test function.
-/

noncomputable section

namespace Homfly.TorusKnot

open Filter TopologicalRecursion
open scoped Topology

/-- The coordinate `ζ = s V^(-f)`. -/
def zetaCoord (f lam s : ℂ) : ℂ :=
  s * vPow lam (-f) s

/-- The coefficient of the differential `u ds` at the exponent `m` of `ζ`. -/
def zetaCoeff (f lam : ℂ) (u : ℂ → ℂ) (m : ℤ) : ℂ :=
  residue (fun s => u s * (s ^ m)⁻¹ * vPow lam (f * m) s) 0

variable {f lam : ℂ} {u v : ℂ → ℂ}

/-- The branch of `log V` vanishes at `0`. -/
theorem vLog_zero (lam : ℂ) : vLog lam 0 = 0 := by
  simp [vLog]

/-- The coordinate is analytic. -/
theorem analyticAt_zetaCoord (f lam : ℂ) : AnalyticAt ℂ (zetaCoord f lam) 0 :=
  analyticAt_id.mul (analyticAt_vPow lam (-f))

/-- The coordinate fixes `0`. -/
theorem zetaCoord_zero (f lam : ℂ) : zetaCoord f lam 0 = 0 :=
  zero_mul _

/-- The derivative of the coordinate. -/
theorem eventually_deriv_zetaCoord (f lam : ℂ) :
    ∀ᶠ s in 𝓝 0, deriv (zetaCoord f lam) s = vPow lam (-f) s * kern f lam s := by
  filter_upwards [eventually_hasDerivAt_vLog lam] with s hs
  have h : HasDerivAt (zetaCoord f lam) (1 * vPow lam (-f) s +
      s * (vPow lam (-f) s * (-f * (-1 / (1 - s) + lam / (1 - lam * s))))) s :=
    (hasDerivAt_id s).fun_mul ((hs.const_mul (-f)).cexp)
  rw [h.deriv, kern, logDerivV]
  ring

/-- The coordinate has derivative `1` at `0`. -/
theorem deriv_zetaCoord_zero (f lam : ℂ) : deriv (zetaCoord f lam) 0 = 1 := by
  rw [(eventually_deriv_zetaCoord f lam).self_of_nhds]
  simp [vPow, vLog_zero, kern, logDerivV]

/-- Near `0` the ratio of the coordinate and its derivative is `s / (1 - f θ log V)`. -/
theorem eventually_zetaCoord_div_deriv (f lam : ℂ) :
    ∀ᶠ s in 𝓝 0, zetaCoord f lam s / deriv (zetaCoord f lam) s = s / kern f lam s := by
  filter_upwards [eventually_deriv_zetaCoord f lam] with s hs
  rw [hs, zetaCoord, mul_comm s, mul_div_mul_left _ _ (show vPow lam (-f) s ≠ 0 from
    Complex.exp_ne_zero _)]

/-- At natural exponents the coefficient is that of the coordinate. -/
theorem coordCoeff_zetaCoord (f lam : ℂ) (u : ℂ → ℂ) (n : ℕ) :
    coordCoeff (zetaCoord f lam) u n = zetaCoeff f lam u n := by
  refine congrArg (residue · 0) (funext fun s => ?_)
  rw [zetaCoord, mul_pow, zpow_natCast, div_eq_mul_inv, mul_inv, mul_assoc, vPow, vPow,
    ← Complex.exp_nat_mul, ← Complex.exp_neg]
  push_cast
  ring_nf

/-- The integrand of a coefficient is meromorphic. -/
theorem meromorphicAt_zetaCoeff_integrand (hu : MeromorphicAt u 0) (m : ℤ) :
    MeromorphicAt (fun s => u s * (s ^ m)⁻¹ * vPow lam (f * m) s) 0 :=
  (hu.fun_mul ((MeromorphicAt.id 0).zpow m).inv).fun_mul (analyticAt_vPow _ _).meromorphicAt

/-- Coefficients of a sum. -/
theorem zetaCoeff_add (hu : MeromorphicAt u 0) (hv : MeromorphicAt v 0) (m : ℤ) :
    zetaCoeff f lam (fun s => u s + v s) m = zetaCoeff f lam u m + zetaCoeff f lam v m := by
  simp only [zetaCoeff, add_mul]
  exact residue_add (meromorphicAt_zetaCoeff_integrand hu m)
    (meromorphicAt_zetaCoeff_integrand hv m)

/-- Coefficients of a difference. -/
theorem zetaCoeff_sub (hu : MeromorphicAt u 0) (hv : MeromorphicAt v 0) (m : ℤ) :
    zetaCoeff f lam (fun s => u s - v s) m = zetaCoeff f lam u m - zetaCoeff f lam v m := by
  simp only [zetaCoeff, sub_mul]
  exact residue_sub (meromorphicAt_zetaCoeff_integrand hu m)
    (meromorphicAt_zetaCoeff_integrand hv m)

/-- Coefficients of a multiple. -/
theorem zetaCoeff_const_mul (hu : MeromorphicAt u 0) (c : ℂ) (m : ℤ) :
    zetaCoeff f lam (fun s => c * u s) m = c * zetaCoeff f lam u m := by
  simp only [zetaCoeff, mul_assoc c]
  exact residue_const_mul (meromorphicAt_zetaCoeff_integrand hu m) c

/-- Coefficients of a finite sum. -/
theorem zetaCoeff_sum {ι : Type*} (S : Finset ι) {F : ι → ℂ → ℂ}
    (hF : ∀ i ∈ S, MeromorphicAt (F i) 0) (m : ℤ) :
    zetaCoeff f lam (fun s => ∑ i ∈ S, F i s) m = ∑ i ∈ S, zetaCoeff f lam (F i) m := by
  simp only [zetaCoeff, Finset.sum_mul]
  exact residue_sum _ fun i hi => meromorphicAt_zetaCoeff_integrand (hF i hi) m

/-- The coefficients depend only on the punctured germ. -/
theorem zetaCoeff_congr (h : u =ᶠ[𝓝[≠] 0] v) (m : ℤ) :
    zetaCoeff f lam u m = zetaCoeff f lam v m :=
  residue_congr (h.mono fun s hs => by simp only [hs])

/-- A power of the coordinate shifts the exponents. -/
theorem zetaCoeff_mul_pow (u : ℂ → ℂ) (n : ℕ) (m : ℤ) :
    zetaCoeff f lam (fun s => u s * zetaCoord f lam s ^ n) m = zetaCoeff f lam u (m - n) := by
  refine residue_congr ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  simp only [zetaCoord, mul_pow, vPow, ← Complex.exp_nat_mul]
  rw [zpow_sub₀ hs, inv_div, zpow_natCast,
    show f * ((m - n : ℤ) : ℂ) * vLog lam s = (n : ℂ) * (-f * vLog lam s) + f * m * vLog lam s by
      push_cast; ring, Complex.exp_add]
  ring

/-- **No exponents `≤ 0`, no pole.** -/
theorem exists_analyticAt_of_zetaCoeff_nonpos (hu : MeromorphicAt u 0)
    (h : ∀ m : ℤ, m ≤ 0 → zetaCoeff f lam u m = 0) :
    ∃ W, AnalyticAt ℂ W 0 ∧ u =ᶠ[𝓝[≠] 0] W := by
  set ρ := zetaCoord f lam with hρdef
  have hρ : AnalyticAt ℂ ρ 0 := analyticAt_zetaCoord f lam
  have hd : AnalyticAt ℂ (dslope ρ 0) 0 := analyticAt_dslope_self hρ
  have hd0 : dslope ρ 0 0 = 1 := by rw [dslope_same, hρdef, deriv_zetaCoord_zero]
  have hρeq : ∀ s, ρ s = s * dslope ρ 0 s := fun s => by
    simpa [hρdef, zetaCoord_zero] using (sub_smul_dslope ρ 0 s).symm
  have key : ∀ n : ℕ, (∃ W, AnalyticAt ℂ W 0 ∧ (fun s => u s * ρ s ^ n) =ᶠ[𝓝[≠] 0] W) →
      ∃ W, AnalyticAt ℂ W 0 ∧ u =ᶠ[𝓝[≠] 0] W := by
    intro n
    induction n with
    | zero => exact fun ⟨W, hW, he⟩ => ⟨W, hW, he.mono fun s hs => by simpa using hs⟩
    | succ n ih =>
      rintro ⟨W, hW, he⟩
      refine ih ⟨fun s => dslope W 0 s / dslope ρ 0 s,
        (analyticAt_dslope_self hW).fun_div hd (by rw [hd0]; exact one_ne_zero), ?_⟩
      have hW0 : W 0 = 0 := by
        have hh := h (((1 : ℕ) : ℤ) - (n + 1 : ℕ)) (by omega)
        rw [← zetaCoeff_mul_pow, ← hρdef, zetaCoeff_congr he, ← coordCoeff_zetaCoord, ← hρdef,
          coordCoeff] at hh
        have hr : residue (fun s => W s / ρ s ^ 1) 0 = W 0 := by
          rw [residue_congr (g := fun s => W s / dslope ρ 0 s / (s - 0))
            (Eventually.of_forall fun s => by
              beta_reduce
              rw [hρeq s, sub_zero, pow_one, div_div, mul_comm s]),
            residue_div_sub (hW.fun_div hd (by rw [hd0]; exact one_ne_zero)), hd0, div_one]
        exact hr.symm.trans hh
      filter_upwards [he, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hd.continuousAt.eventually_ne
          (show dslope ρ 0 0 ≠ 0 by rw [hd0]; exact one_ne_zero))] with s hs (hs0 : s ≠ 0) hds
      have hWs : W s = s * dslope W 0 s := by simpa [hW0] using (sub_smul_dslope W 0 s).symm
      rw [pow_succ, ← mul_assoc, hWs, hρeq s] at hs
      rw [hρeq s, eq_div_iff hds]
      exact mul_left_cancel₀ hs0 (by linear_combination hs)
  obtain ⟨n, hn⟩ := hu
  simp only [sub_zero, smul_eq_mul] at hn
  refine key n ⟨fun s => s ^ n * u s * vPow lam (-f) s ^ n,
    hn.mul ((analyticAt_vPow lam (-f)).pow n), Eventually.of_forall fun s => ?_⟩
  simp only [hρdef, zetaCoord, mul_pow]
  ring

/-- The germ with its coordinate series zero. -/
theorem eventually_eq_zero_of_zetaCoeff_eq_zero (hu : MeromorphicAt u 0)
    (h : ∀ m : ℤ, zetaCoeff f lam u m = 0) : u =ᶠ[𝓝[≠] 0] 0 := by
  obtain ⟨W, hW, he⟩ := exists_analyticAt_of_zetaCoeff_nonpos hu fun m _ => h m
  have hW0 := eventually_eq_zero_of_coordSeries_eq_zero (analyticAt_zetaCoord f lam)
    (zetaCoord_zero f lam) (by rw [deriv_zetaCoord_zero]; exact one_ne_zero) hW
    (PowerSeries.ext fun n => by
      rw [coordSeries, PowerSeries.coeff_mk, map_zero, coordCoeff_zetaCoord,
        ← zetaCoeff_congr he, h])
  filter_upwards [he, mem_nhdsWithin_of_mem_nhds hW0] with s h1 h2
  rw [h1, h2]
  rfl

/-- **The product rule**: the coefficients of `u v s / (1 - f θ log V)` for differentials with
exponents `≥ -N`. -/
theorem zetaCoeff_mul (hu : MeromorphicAt u 0) (hv : MeromorphicAt v 0) (N : ℕ)
    (hu0 : ∀ i : ℤ, i < -(N : ℤ) → zetaCoeff f lam u i = 0)
    (hv0 : ∀ i : ℤ, i < -(N : ℤ) → zetaCoeff f lam v i = 0) (m : ℤ) :
    zetaCoeff f lam (fun s => u s * v s * (s / kern f lam s)) m =
      ∑ i ∈ Finset.Icc (-(N : ℤ)) (m + N), zetaCoeff f lam u i * zetaCoeff f lam v (m - i) := by
  set ρ := zetaCoord f lam with hρdef
  have hρ : AnalyticAt ℂ ρ 0 := analyticAt_zetaCoord f lam
  have hρ1 : deriv ρ 0 ≠ 0 := by rw [hρdef, deriv_zetaCoord_zero]; exact one_ne_zero
  have hshift : ∀ {w : ℂ → ℂ}, MeromorphicAt w 0 →
      (∀ i : ℤ, i < -(N : ℤ) → zetaCoeff f lam w i = 0) →
      ∃ W, AnalyticAt ℂ W 0 ∧ (fun s => w s * ρ s ^ (N + 1)) =ᶠ[𝓝[≠] 0] W ∧
        ∀ k : ℕ, coordCoeff ρ W k = zetaCoeff f lam w (k - (N + 1 : ℕ)) := by
    intro w hw hw0
    obtain ⟨W, hW, he⟩ := exists_analyticAt_of_zetaCoeff_nonpos (f := f) (lam := lam)
      (hw.fun_mul (hρ.meromorphicAt.fun_pow (N + 1))) fun i hi => by
      rw [zetaCoeff_mul_pow]
      exact hw0 _ (by omega)
    exact ⟨W, hW, he, fun k => by
      rw [coordCoeff_zetaCoord, ← zetaCoeff_congr he, zetaCoeff_mul_pow]⟩
  obtain ⟨U, hU, hUe, hUc⟩ := hshift hu hu0
  obtain ⟨V, hV, hVe, hVc⟩ := hshift hv hv0
  have hprod : MeromorphicAt (fun s => u s * v s * (s / kern f lam s)) 0 :=
    (hu.fun_mul hv).fun_mul ((MeromorphicAt.id 0).fun_div (meromorphicAt_kern f lam 0))
  have he : (fun s => u s * v s * (s / kern f lam s) * ρ s ^ (2 * (N + 1))) =ᶠ[𝓝[≠] 0]
      fun s => U s * V s * (ρ s / deriv ρ s) := by
    filter_upwards [hUe, hVe, mem_nhdsWithin_of_mem_nhds (eventually_zetaCoord_div_deriv f lam)]
      with s h1 h2 h3
    rw [← h1, ← h2, h3, two_mul, pow_add]
    ring
  have hzero : ∀ k : ℕ, k = 0 → coordCoeff ρ U k = 0 ∧ coordCoeff ρ V k = 0 := fun k hk => by
    subst hk
    exact ⟨(hUc 0).trans (hu0 _ (by omega)), (hVc 0).trans (hv0 _ (by omega))⟩
  by_cases hm : m + 2 * (N : ℤ) + 2 < 0
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hz : MeromorphicAt (fun s => u s * v s * (s / kern f lam s) *
        ρ s ^ (2 * (N + 1))) 0 := hprod.fun_mul (hρ.meromorphicAt.fun_pow _)
    rw [show m = (m + (2 * (N + 1) : ℕ)) - (2 * (N + 1) : ℕ) by omega, ← zetaCoeff_mul_pow,
      zetaCoeff_congr he]
    refine residue_eq_zero_of_analyticAt ?_
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m + (2 * (N + 1) : ℕ) = -(k : ℤ) :=
      ⟨(-(m + (2 * (N + 1) : ℕ))).toNat, by omega⟩
    simp only [hk, zpow_neg, inv_inv, zpow_natCast]
    exact ((((hU.fun_mul hV).fun_mul (hρ.fun_div hρ.deriv hρ1)).fun_mul
      (analyticAt_id.pow k)).fun_mul (analyticAt_vPow _ _))
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = (k : ℤ) - (2 * (N + 1) : ℕ) :=
    ⟨(m + 2 * (N + 1)).toNat, by omega⟩
  have h := congrArg (PowerSeries.coeff k)
    (coordSeries_mul hρ (zetaCoord_zero f lam) hρ1 hU hV)
  rw [coordSeries, PowerSeries.coeff_mk, coordCoeff_zetaCoord, ← zetaCoeff_congr he,
    zetaCoeff_mul_pow, PowerSeries.coeff_mul] at h
  simp only [coordSeries, PowerSeries.coeff_mk] at h
  rw [hk, h]
  refine Finset.sum_bij_ne_zero (fun x _ _ => (x.1 : ℤ) - (N + 1 : ℕ)) (fun x hx hne => ?_)
    (fun x hx hne y hy hne' e => ?_) (fun i hi hne => ?_) (fun x hx hne => ?_)
  · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h1 : x.1 ≠ 0 := fun e => hne (by rw [(hzero _ e).1, zero_mul])
    have h2 : x.2 ≠ 0 := fun e => hne (by rw [(hzero _ e).2, mul_zero])
    rw [Finset.mem_Icc]
    omega
  · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
    exact Prod.ext (by omega) (by omega)
  · rw [Finset.mem_Icc] at hi
    refine ⟨((i + (N + 1 : ℕ)).toNat, k - (i + (N + 1 : ℕ)).toNat),
      Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega), ?_, by simp only; omega⟩
    rw [hUc, hVc]
    convert hne using 3 <;> omega
  · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hUc, hVc]
    congr 2
    omega

/-- **The expansion of `log V`.** -/
theorem zetaCoeff_vLog (f lam : ℂ) (m : ℤ) :
    (f * m) * zetaCoeff f lam (fun s => vLog lam s * (kern f lam s / s)) m =
      residue (fun s => vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 -
        if m = 0 then 1 else 0 := by
  set K := fun s => kern f lam s / s * (s ^ m)⁻¹ * vPow lam (f * m) s with hK
  have hKm : MeromorphicAt K 0 :=
    (((meromorphicAt_kern f lam 0).div (MeromorphicAt.id 0)).mul
      ((MeromorphicAt.id 0).zpow m).inv).mul (analyticAt_vPow _ _).meromorphicAt
  have hD := residue_opD_mul (f := f) (lam := lam) (analyticAt_vLog lam).meromorphicAt m
  have hT := residue_polyOp_opT_mul (f := f) (lam := lam) (g := fun _ => 1)
    (MeromorphicAt.const 1 0) (Polynomial.C 1) m
  have hpoly : ∀ s, polyOp f lam (Polynomial.C 1) (opT f lam fun _ => 1) s = 1 / kern f lam s :=
    fun s => by rw [polyOp_C, one_mul]; rfl
  simp only [hpoly, Polynomial.eval_C, one_mul] at hT
  have hone : residue (fun s => K s) 0 = if m = 0 then 1 else 0 := by
    have hd : residue (deriv fun s : ℂ => s ^ (-m) * vPow lam (f * m) s) 0 = 0 :=
      residue_deriv (((MeromorphicAt.id (0 : ℂ)).zpow (-m)).mul
        (analyticAt_vPow lam (f * m)).meromorphicAt)
    have he : deriv (fun s : ℂ => s ^ (-m) * vPow lam (f * m) s) =ᶠ[𝓝[≠] 0]
        fun s => -(m : ℂ) * K s := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_hasDerivAt_vLog lam)] with s (hs0 : s ≠ 0) hv
      have hEd := (hasDerivAt_zpow (-m) s (Or.inl hs0)).fun_mul ((hv.const_mul (f * m)).cexp)
      simp only [vPow, hK]
      rw [hEd.deriv, kern, logDerivV]
      simp only [zpow_sub_one₀ hs0, zpow_neg, Int.cast_neg]
      field_simp
      ring
    rw [residue_congr he, residue_const_mul hKm, mul_eq_zero] at hd
    rcases hd with hd | hd
    · obtain rfl : m = 0 := by simpa using hd
      rw [if_pos rfl]
      have hk0 : AnalyticAt ℂ (fun s => kern f lam s * vPow lam (f * (0 : ℤ)) s) 0 :=
        (analyticAt_kern (by simp) (by simp)).fun_mul (analyticAt_vPow _ _)
      rw [residue_congr (g := fun s => kern f lam s * vPow lam (f * (0 : ℤ)) s / (s - 0))
        (Eventually.of_forall fun s => by simp [hK]; ring), residue_div_sub hk0]
      simp [kern, logDerivV, vPow]
    · rcases eq_or_ne m 0 with rfl | hm
      · exfalso
        have hk0 : AnalyticAt ℂ (fun s => kern f lam s * vPow lam (f * (0 : ℤ)) s) 0 :=
          (analyticAt_kern (by simp) (by simp)).fun_mul (analyticAt_vPow _ _)
        rw [residue_congr (g := fun s => kern f lam s * vPow lam (f * (0 : ℤ)) s / (s - 0))
          (Eventually.of_forall fun s => by simp [hK]; ring), residue_div_sub hk0] at hd
        simp [kern, logDerivV, vPow] at hd
      · rw [if_neg hm]
        exact hd
  have hmD : MeromorphicAt (fun s => opD f lam (vLog lam) s * K s) 0 :=
    (meromorphicAt_opD (analyticAt_vLog lam).meromorphicAt).fun_mul hKm
  have hmT : MeromorphicAt (fun s => 1 / kern f lam s * K s) 0 :=
    ((MeromorphicAt.const 1 0).fun_div (meromorphicAt_kern f lam 0)).fun_mul hKm
  have he : (fun s => f * (opD f lam (vLog lam) s * K s)) =ᶠ[𝓝[≠] 0]
      fun s => 1 / kern f lam s * K s - K s := by
    filter_upwards [eventually_isRegularPoint f lam 0,
      nhdsWithin_le_nhds (eventually_mul_deriv_vLog lam)] with s hr hs
    rw [opD, hs, show 1 / kern f lam s * K s - K s = (1 - kern f lam s) / kern f lam s * K s by
      rw [sub_div, div_self hr.2.2.2]; ring, kern]
    ring
  have h1 := residue_congr he
  rw [residue_const_mul hmD, residue_sub hmT hKm, hone] at h1
  rw [hD] at h1
  rw [show zetaCoeff f lam (fun s => vLog lam s * (kern f lam s / s)) m =
    residue (fun s => vLog lam s * K s) 0 from
      congrArg (residue · 0) (funext fun s => by simp only [hK]; ring)]
  linear_combination h1 + hT

/-- The singular part of the bidifferential at the test function of `ζ^k`. -/
theorem zetaCoeff_deriv_coordTest (f lam : ℂ) {k : ℕ} {m : ℤ} (hm : m ≤ 0) :
    zetaCoeff f lam (deriv (coordTest (zetaCoord f lam) k)) m =
      if m = -(k : ℤ) then (k : ℂ) else 0 := by
  set ρ := zetaCoord f lam with hρdef
  have hρ : AnalyticAt ℂ ρ 0 := analyticAt_zetaCoord f lam
  have hρ1 : deriv ρ 0 ≠ 0 := by rw [hρdef, deriv_zetaCoord_zero]; exact one_ne_zero
  obtain ⟨h, hh, he⟩ := exists_eq_principalPart_add
    (show MeromorphicAt (fun s => (ρ s ^ k)⁻¹) 0 from (hρ.meromorphicAt.fun_pow k).fun_inv)
  have he' : coordTest ρ k =ᶠ[𝓝[≠] 0] fun s => h s - (ρ s ^ k)⁻¹ := by
    filter_upwards [he] with s hs
    rw [coordTest, hs]
    ring
  have hρne : ∀ᶠ s in 𝓝[≠] 0, ρ s ≠ 0 := by
    have h' : HasDerivAt ρ (deriv ρ 0) 0 := hρ.differentiableAt.hasDerivAt
    simpa [hρdef, zetaCoord_zero] using h'.eventually_ne hρ1
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
  set g : ℂ → ℂ := fun x => (k : ℂ) * x ^ n / x ^ (k + 1) with hg
  have hgm : MeromorphicAt g 0 :=
    ((MeromorphicAt.const _ 0).fun_mul ((MeromorphicAt.id 0).fun_pow n)).fun_div
      ((MeromorphicAt.id 0).fun_pow _)
  have hgρ : MeromorphicAt (fun s => g (ρ s) * deriv ρ s) 0 := by
    have h := MeromorphicAt.comp_analyticAt (f := g) (g := ρ) (x := 0)
      (by rwa [hρdef, zetaCoord_zero]) hρ
    exact h.mul hρ.deriv.meromorphicAt
  have hh' : AnalyticAt ℂ (fun s => deriv h s * ρ s ^ n) 0 := hh.deriv.fun_mul (hρ.fun_pow n)
  rw [zetaCoeff_congr (Filter.EventuallyEq.nhdsNE_deriv he'), zetaCoeff,
    residue_congr (g := fun s => deriv h s * ρ s ^ n + g (ρ s) * deriv ρ s) ?_,
    residue_add hh'.meromorphicAt hgρ, residue_eq_zero_of_analyticAt hh', zero_add,
    residue_comp_mul_deriv hρ (zetaCoord_zero f lam) hρ1 hgm]
  · rcases lt_trichotomy n k with hnk | rfl | hnk
    · rw [if_neg (by omega), residue_congr (g := fun x => (k : ℂ) * ((x - 0) ^ (k + 1 - n))⁻¹) ?_,
        residue_const_mul (show MeromorphicAt (fun x : ℂ => ((x - 0) ^ (k + 1 - n))⁻¹) 0 from
          (((MeromorphicAt.id 0).sub (MeromorphicAt.const _ 0)).pow _).inv),
        residue_pow_inv, if_neg (by omega), mul_zero]
      filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
      simp only [hg, sub_zero]
      rw [pow_sub₀ _ hx (by omega)]
      field_simp
    · rw [if_pos rfl, residue_congr (g := fun x => (n : ℂ) / (x - 0)) ?_,
        residue_div_sub analyticAt_const]
      filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
      simp only [hg, sub_zero, pow_succ]
      field_simp
    · rw [if_neg (by omega)]
      rw [residue_congr (g := fun x => (k : ℂ) * x ^ (n - (k + 1))) ?_,
        residue_eq_zero_of_analyticAt (by fun_prop)]
      filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
      rw [hg, pow_sub₀ _ hx (by omega)]
      ring
  · filter_upwards [hh.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hρ.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, hρne,
      self_mem_nhdsWithin] with s h1 h2 h3 (h4 : s ≠ 0)
    rw [(h1.differentiableAt.hasDerivAt.fun_sub
      ((h2.differentiableAt.hasDerivAt.fun_pow k).fun_inv (pow_ne_zero _ h3))).deriv]
    have hv : vPow lam (f * ((-(n : ℤ) : ℤ) : ℂ)) s = vPow lam (-f) s ^ n := by
      rw [vPow, vPow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [hv, zpow_neg, inv_inv, zpow_natCast, show s ^ n = s ^ n from rfl, hg]
    have hp : ρ s ^ n = s ^ n * vPow lam (-f) s ^ n := by rw [hρdef, zetaCoord, mul_pow]
    beta_reduce
    rw [hp, mul_assoc]
    rcases k with _ | j
    · simp
    rw [Nat.add_sub_cancel, ← hp, pow_succ (ρ s) (j + 1), pow_succ (ρ s) j]
    field_simp
    ring

/-- **The annulus**: a polynomial in `1 / s` with the singular part of the bidifferential at the
test function of `ζ^k` is that bidifferential. -/
theorem deriv_coordTest_eq (f lam : ℂ) {k : ℕ} (b : Polynomial ℂ)
    (h : ∀ m : ℤ, m ≤ 0 → zetaCoeff f lam (fun s => b.eval s⁻¹ / s) m =
      if m = -(k : ℤ) then (k : ℂ) else 0) {s : ℂ} (hs : s ≠ 0) :
    deriv (coordTest (zetaCoord f lam) k) s = b.eval s⁻¹ / s := by
  set ρ := zetaCoord f lam with hρdef
  have hρ : AnalyticAt ℂ ρ 0 := analyticAt_zetaCoord f lam
  have hf : MeromorphicAt (fun s => (ρ s ^ k)⁻¹) 0 := (hρ.meromorphicAt.fun_pow k).fun_inv
  obtain ⟨N, hN⟩ := exists_residue_mul_pow_eq_zero hf
  set r : ℕ → ℂ := fun i => residue (fun z => (ρ z ^ k)⁻¹ * (z - 0) ^ i) 0
  have hd : ∀ p : ℂ, p ≠ 0 → deriv (coordTest ρ k) p =
      ∑ i ∈ Finset.range N, (i + 1 : ℕ) * r i * p⁻¹ ^ (i + 2) := by
    intro p hp
    have he : coordTest ρ k = fun z => -∑ i ∈ Finset.range N, r i * z⁻¹ ^ (i + 1) := by
      funext z
      rw [coordTest, principalPart_eq_sum hN]
      simp [r, div_eq_mul_inv, inv_pow]
    have h1 := (HasDerivAt.fun_sum (u := Finset.range N) fun i _ =>
      (((hasDerivAt_inv hp).fun_pow (i + 1)).const_mul (r i))).neg
    rw [he]
    refine h1.deriv.trans ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_cancel, inv_pow p (i + 2), pow_add p i 2, mul_inv, inv_pow]
    ring
  set D : ℂ → ℂ := fun p => (∑ i ∈ Finset.range N, (i + 1 : ℕ) * r i * p⁻¹ ^ (i + 2)) -
    b.eval p⁻¹ / p with hD
  have hDan : ∀ p ∉ ({0} : Finset ℂ), AnalyticAt ℂ D p := fun p hp => by
    have hp0 : p ≠ 0 := by simpa using hp
    have hi : AnalyticAt ℂ (fun z : ℂ => z⁻¹) p := analyticAt_inv hp0
    simp only [hD, Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.fun_mul (hi.fun_pow _)).fun_sub
      ((Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.fun_mul (hi.fun_pow _)).fun_div
        analyticAt_id hp0)
  have hbm : MeromorphicAt (fun p : ℂ => b.eval p⁻¹ / p) 0 := by
    simp only [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact (MeromorphicAt.fun_sum fun i _ => (MeromorphicAt.const _ 0).fun_mul
      ((MeromorphicAt.id 0).fun_inv.fun_pow i)).fun_div (MeromorphicAt.id 0)
  have hsm : MeromorphicAt
      (fun p : ℂ => ∑ i ∈ Finset.range N, (i + 1 : ℕ) * r i * p⁻¹ ^ (i + 2)) 0 :=
    MeromorphicAt.fun_sum fun i _ =>
      (MeromorphicAt.const _ 0).fun_mul ((MeromorphicAt.id 0).fun_inv.fun_pow _)
  have hDe : D =ᶠ[𝓝[≠] 0] fun p => deriv (coordTest ρ k) p - b.eval p⁻¹ / p := by
    filter_upwards [self_mem_nhdsWithin] with p (hp : p ≠ 0)
    rw [hd p hp]
  have hem : MeromorphicAt (deriv (coordTest ρ k)) 0 :=
    hsm.congr (by filter_upwards [self_mem_nhdsWithin] with p (hp : p ≠ 0) using (hd p hp).symm)
  have hcoef : ∀ m : ℤ, m ≤ 0 → zetaCoeff f lam D m = 0 := fun m hm => by
    rw [zetaCoeff_congr hDe, zetaCoeff_sub hem hbm, zetaCoeff_deriv_coordTest f lam hm, h m hm,
      sub_self]
  obtain ⟨W, hW, hWe⟩ := exists_analyticAt_of_zetaCoeff_nonpos (hsm.fun_sub hbm) hcoef
  have hlim : Tendsto D (cocompact ℂ) (𝓝 0) := by
    have hi : Tendsto (fun p : ℂ => p⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    have h1 : Tendsto (fun p : ℂ => ∑ i ∈ Finset.range N, (i + 1 : ℕ) * r i * p⁻¹ ^ (i + 2))
        (cocompact ℂ) (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := Finset.range N)]
      refine tendsto_finsetSum _ fun i _ => ?_
      simpa using (hi.pow (i + 2)).const_mul (((i + 1 : ℕ) : ℂ) * r i)
    have h2 := (((show Continuous fun x => b.eval x by
      simp only [Polynomial.eval_eq_sum, Polynomial.sum_def]; fun_prop).tendsto 0).comp hi).mul hi
    rw [mul_zero] at h2
    simpa [hD, div_eq_mul_inv] using h1.sub h2
  have hz : D s = 0 := by
    rw [eq_sum_residue_div_sub hDan (fun a ha => by
      rw [Finset.mem_singleton] at ha
      subst ha
      exact hsm.fun_sub hbm) hlim (by simpa using hs), Finset.sum_singleton,
      residue_congr (g := fun z => W z / (s - z)) ((show D =ᶠ[𝓝[≠] 0] W from hWe).mono
        fun z hz => by simp only [hz])]
    exact residue_eq_zero_of_analyticAt
      (hW.fun_div (analyticAt_const.fun_sub analyticAt_id) (sub_ne_zero.2 hs))
  rw [hd s hs]
  exact sub_eq_zero.1 hz

end Homfly.TorusKnot
