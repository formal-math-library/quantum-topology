/-
The residue terms of the surgery sum of a Seifert manifold at weights off the walls.
-/
import Canon.Lemmas.ChernSimons.ExpKernelResidue
import Canon.Lemmas.FurtherTheory.SeifertWalls
import Mathlib.Analysis.Analytic.Constructions

/-!
# Residues in one variable after another

The residue in one variable after another depends on the germ alone.  At a point of the lattice
where `f` is analytic it is, for `h (β) = f (β) / ∏ (1 - exp (-2πi β_i))`, the value of `f` over
`(2πi)^r`, and so is the limit of `∏ (β_i - n_i) h (β)`.

## Main results

* `FurtherTheory.two_pi_I_pow_mul_iteratedResidue`
* `FurtherTheory.tendsto_prod_sub_mul_div_expKernel`
* `FurtherTheory.analyticAt_seifertWeightFunction`
-/

noncomputable section

open Complex Filter Finset Topology
open scoped Real

namespace FurtherTheory

open ChernSimons

variable {r : ℕ}

/-- A property of the tuples near a point holds for the heads near its head, for each tail near its
tail. -/
theorem eventually_cons {a : Fin (r + 1) → ℂ} {s : (Fin (r + 1) → ℂ) → Prop}
    (h : ∀ᶠ β in 𝓝 a, s β) :
    ∀ᶠ β in 𝓝 (Fin.tail a), ∀ᶠ z in 𝓝 (a 0), s (Fin.cons z β) := by
  have hc : Continuous fun y : (Fin r → ℂ) × ℂ => (Fin.cons y.2 y.1 : Fin (r + 1) → ℂ) :=
    continuous_pi (Fin.cases (by simpa using continuous_snd) fun i => by
      simp only [Fin.cons_succ]; fun_prop)
  have ht := hc.tendsto (Fin.tail a, a 0)
  rw [show (Fin.cons (a 0) (Fin.tail a) : Fin (r + 1) → ℂ) = a from Fin.cons_self_tail a] at ht
  exact (ht.eventually h).curry_nhds

/-- The residue in one variable after another depends on the germ alone. -/
theorem iteratedResidue_congr {f g : (Fin r → ℂ) → ℂ} {a : Fin r → ℂ} (h : f =ᶠ[𝓝 a] g) :
    iteratedResidue f a = iteratedResidue g a := by
  induction r with
  | zero => exact h.self_of_nhds
  | succ r ih =>
    exact ih ((eventually_cons h).mono fun β hβ =>
      TopologicalRecursion.residue_congr (hβ.filter_mono nhdsWithin_le_nhds))

/-- At a point of the lattice where `f` is analytic the residue is the value over `(2πi)^r`. -/
theorem two_pi_I_pow_mul_iteratedResidue {f : (Fin r → ℂ) → ℂ} (m : Fin r → ℤ)
    (hf : AnalyticAt ℂ f fun i => (m i : ℂ)) :
    (2 * π * I) ^ r * iteratedResidue (fun β => f β / ∏ i, (1 - exp (-(2 * π * I) * β i)))
      (fun i => (m i : ℂ)) = f fun i => (m i : ℂ) := by
  induction r with
  | zero => simp [iteratedResidue]
  | succ r ih =>
    set a : Fin (r + 1) → ℂ := fun i => (m i : ℂ) with ha
    have hcont : ∀ β : Fin r → ℂ, AnalyticAt ℂ (fun β : Fin r → ℂ =>
        (Fin.cons (m 0 : ℂ) β : Fin (r + 1) → ℂ)) β := fun β =>
      analyticAt_pi_iff.2 (Fin.cases (by simpa using analyticAt_const) fun i =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) i).analyticAt β)
    have hhead : ∀ (β : Fin r → ℂ) (z : ℂ), AnalyticAt ℂ (fun z : ℂ =>
        (Fin.cons z β : Fin (r + 1) → ℂ)) z := fun β z =>
      analyticAt_pi_iff.2 (Fin.cases analyticAt_id fun i => analyticAt_const)
    have htail : (Fin.cons (m 0 : ℂ) (Fin.tail a) : Fin (r + 1) → ℂ) = a := Fin.cons_self_tail a
    have hg : AnalyticAt ℂ (fun β : Fin r → ℂ => f (Fin.cons (m 0 : ℂ) β)) (Fin.tail a) :=
      AnalyticAt.comp (g := f) (by rw [htail]; exact hf) (hcont _)
    have hstep : (fun β : Fin r → ℂ => TopologicalRecursion.residue (fun z : ℂ =>
        f (Fin.cons z β) / ∏ i, (1 - exp (-(2 * π * I) * (Fin.cons z β : Fin (r + 1) → ℂ) i)))
          (a 0)) =ᶠ[𝓝 (Fin.tail a)] fun β =>
        (2 * π * I)⁻¹ * f (Fin.cons (m 0 : ℂ) β) / ∏ i, (1 - exp (-(2 * π * I) * β i)) := by
      refine (eventually_cons hf.eventually_analyticAt).mono fun β hβ => ?_
      have hz := two_pi_I_mul_residue_expKernel (δ := 0) (a := (m 0 : ℂ)) (m 0) (sub_zero _)
        ((AnalyticAt.comp (g := f) (f := fun z : ℂ => (Fin.cons z β : Fin (r + 1) → ℂ))
          hβ.self_of_nhds (hhead β _)).div_const (c := ∏ i, (1 - exp (-(2 * π * I) * β i))))
      simp only [sub_zero, Function.comp_apply] at hz
      dsimp only
      rw [mul_div_assoc, ← hz, inv_mul_cancel_left₀ two_pi_I_ne_zero]
      refine congrArg₂ _ (funext fun z => ?_) rfl
      rw [Fin.prod_univ_succ, Fin.cons_zero, div_div, mul_comm (∏ i, _)]
      simp only [Fin.cons_succ]
    have h := ih (fun i => m i.succ) (f := fun β => (2 * π * I)⁻¹ * f (Fin.cons (m 0 : ℂ) β))
      (analyticAt_const.mul hg)
    rw [iteratedResidue, iteratedResidue_congr hstep]
    change (2 * π * I) ^ (r + 1) * iteratedResidue _ (fun i => (m i.succ : ℂ)) = _
    rw [pow_succ', mul_assoc, h, mul_inv_cancel_left₀ two_pi_I_ne_zero]
    exact congrArg f htail

/-- There the limit of the product of the `β_i - n_i` and the quotient is the same value. -/
theorem tendsto_prod_sub_mul_div_expKernel {f : (Fin r → ℂ) → ℂ} (m : Fin r → ℤ)
    (hf : ContinuousAt f fun i => (m i : ℂ)) :
    Tendsto (fun β => (∏ i, (β i - (m i : ℂ))) * (f β / ∏ i, (1 - exp (-(2 * π * I) * β i))))
      (𝓝[{β | ∀ i, β i ≠ (m i : ℂ)}] fun i => (m i : ℂ))
      (𝓝 (f (fun i => (m i : ℂ)) / (2 * π * I) ^ r)) := by
  have hpole : ∀ m : ℤ, Tendsto (fun z : ℂ => (z - m) / (1 - exp (-(2 * π * I) * z))) (𝓝[≠] (m : ℂ))
      (𝓝 (2 * π * I)⁻¹) := fun m => by
    have hexp : exp (-(2 * π * I) * m) = 1 := exp_eq_one_iff.2 ⟨-m, by push_cast; ring⟩
    have hd : HasDerivAt (fun z : ℂ => 1 - exp (-(2 * π * I) * z)) (2 * π * I) m := by
      have h := ((hasDerivAt_id (m : ℂ)).const_mul (-(2 * π * I))).cexp.const_sub 1
      simp only [id_eq, mul_one, hexp, one_mul, neg_neg] at h
      exact h
    refine (hd.tendsto_slope.inv₀ two_pi_I_ne_zero).congr fun z => ?_
    rw [slope_def_field, hexp, sub_self, sub_zero, inv_div]
  have hprod : Tendsto (fun β : Fin r → ℂ => ∏ i, (β i - m i) / (1 - exp (-(2 * π * I) * β i)))
      (𝓝[{β | ∀ i, β i ≠ (m i : ℂ)}] fun i => (m i : ℂ)) (𝓝 (∏ _i : Fin r, (2 * π * I)⁻¹)) := by
    refine tendsto_finsetProd _ fun i _ => (hpole (m i)).comp
      (tendsto_nhdsWithin_iff.2
        ⟨(continuous_apply i).continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with β hβ using hβ i
  rw [prod_const, card_univ, Fintype.card_fin, inv_pow] at hprod
  rw [div_eq_mul_inv]
  refine ((hf.tendsto.mono_left nhdsWithin_le_nhds).mul hprod).congr fun β => ?_
  rw [prod_div_distrib]
  ring

variable {n N : ℕ}

/-- Off the walls `f (β, x)` is analytic in `β`. -/
theorem analyticAt_seifertWeightFunction {k : ℕ} (hl : 0 < k + N) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (x : Fin N → ℂ) {m : Fin N → ℤ} (hm : (fun i => (m i : ℝ)) ∉ seifertWalls N (k + N)) :
    AnalyticAt ℂ (fun β => seifertWeightFunction k p q β x) fun i => (m i : ℂ) := by
  have hne : ∀ i, ∀ j ∈ Ioi i, exp (π * I / ((k + N : ℕ) : ℂ) * ((m i : ℂ) - (m j : ℂ))) -
      exp (-(π * I / ((k + N : ℕ) : ℂ) * ((m i : ℂ) - (m j : ℂ)))) ≠ 0 := fun i j hij h => by
    obtain ⟨t, ht⟩ := exp_eq_exp_iff_exists_int.1 (sub_eq_zero.1 h)
    refine hm ((mem_seifertWalls_iff hl _).2 ⟨i, j, (mem_Ioi.1 hij).ne, t, ?_⟩)
    have hl' : ((k + N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
    have : (2 * π * I : ℂ) * ((m i : ℂ) - (m j : ℂ)) = (2 * π * I) * (((k + N : ℕ) : ℂ) * t) := by
      field_simp at ht
      linear_combination (π * I) * ht
    have := mul_left_cancel₀ two_pi_I_ne_zero this
    exact_mod_cast this
  have hc : ∀ i, AnalyticAt ℂ (fun β : Fin N → ℂ => β i) fun i => (m i : ℂ) := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt _
  have hs : ∀ i j, AnalyticAt ℂ (fun β : Fin N → ℂ => π * I / ((k + N : ℕ) : ℂ) * (β i - β j))
      fun i => (m i : ℂ) := fun i j => analyticAt_const.mul ((hc i).sub (hc j))
  unfold seifertWeightFunction
  refine AnalyticAt.div (AnalyticAt.mul ?_ ?_) ?_ ?_
  · exact ((analyticAt_const.mul
      (Finset.analyticAt_fun_sum _ fun i _ => (hc i).pow 2)).neg.div_const
      (c := ((k + N : ℕ) : ℂ) * ((∏ m, p m : ℕ) : ℂ))).cexp
  · exact (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ =>
      (hc i).mul analyticAt_const)).cexp
  · refine Finset.analyticAt_fun_prod _ fun i _ => Finset.analyticAt_fun_prod _ fun j hj => ?_
    exact AnalyticAt.fun_zpow ((hs i j).cexp.sub (hs i j).neg.cexp) (hne i j hj)
  · exact prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj => zpow_ne_zero _ (hne i j hj)

end FurtherTheory

end
