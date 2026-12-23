import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Curves of bounded variation over a ray

A curve in a vector space has bounded variation if its coordinates have.  The logarithm of the
parameter of a curve over a ray is unbounded, so it is not bounded by a function of bounded
variation up to squares of the steps of the curve.

## Main results

* `FurtherProofs.SeidelSmith.boundedVariationOn_of_repr`
* `FurtherProofs.SeidelSmith.false_of_sub_le`
-/

open Set Filter Topology Function

namespace FurtherProofs.SeidelSmith

/-- A family of functions has bounded variation if each of them has. -/
theorem boundedVariationOn_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] {f : ℝ → ∀ i, X i} {s : Set ℝ}
    (h : ∀ i, BoundedVariationOn (fun r => f r i) s) : BoundedVariationOn f s := by
  refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun i (_ : i ∈ Finset.univ) => h i)
    (iSup_le fun ⟨n, u, hu, hus⟩ => ?_)
  calc ∑ k ∈ Finset.range n, edist (f (u (k + 1))) (f (u k))
      ≤ ∑ k ∈ Finset.range n, ∑ i, edist (f (u (k + 1)) i) (f (u k) i) :=
        Finset.sum_le_sum fun k _ => edist_pi_le_iff.2 fun i =>
          Finset.single_le_sum (f := fun i => edist (f (u (k + 1)) i) (f (u k) i))
            (fun _ _ => zero_le) (Finset.mem_univ i)
    _ = ∑ i, ∑ k ∈ Finset.range n, edist (f (u (k + 1)) i) (f (u k) i) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => eVariationOn.sum_le (f := fun r => f r i) hu hus

/-- A curve in a vector space has bounded variation if its coordinates have. -/
theorem boundedVariationOn_of_repr {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Finite ι] (e : Module.Basis ι ℝ V) {f : ℝ → V} {s : Set ℝ}
    (h : ∀ i, BoundedVariationOn (fun r => e.repr (f r) i) s) : BoundedVariationOn f s := by
  have := Fintype.ofFinite ι
  have hf : f = e.equivFunL.symm ∘ fun r i => e.repr (f r) i :=
    funext fun r => (e.equivFunL.symm_apply_apply (f r)).symm
  rw [hf]
  exact (ContinuousLinearMap.lipschitz (e.equivFunL.symm : (ι → ℝ) →L[ℝ] V)).lipschitzOnWith
    |>.comp_boundedVariationOn (mapsTo_univ _ _) (boundedVariationOn_pi h)

/-- The steps of a function along a monotone sequence add up to at most its variation. -/
theorem sum_dist_le_of_boundedVariationOn {X : Type*} [PseudoMetricSpace X] {f : ℝ → X} {s : Set ℝ}
    (h : BoundedVariationOn f s) {n : ℕ} {u : ℕ → ℝ} (hu : MonotoneOn u (Iic n))
    (hus : ∀ i ≤ n, u i ∈ s) :
    ∑ i ∈ Finset.range n, dist (f (u i)) (f (u (i + 1))) ≤ (eVariationOn f s).toReal := by
  have := eVariationOn.sum_le_of_monotoneOn_Iic (f := f) hu hus
  refine (ENNReal.ofReal_le_iff_le_toReal h).1 ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg]
  simpa only [edist_dist, dist_comm] using this

/-- A curve over a ray whose parameter grows by at most `C (1 + r)` times the step of a function of
bounded variation, up to squares of its own steps, does not exist. -/
theorem false_of_sub_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {b : ℝ → X}
    {s : ℝ → Y} {r₀ C : ℝ} (h0 : 0 ≤ r₀) (hb : BoundedVariationOn b (Ici r₀))
    (hs : ∀ R, BoundedVariationOn s (Icc r₀ R)) (hc : ContinuousOn s (Ici r₀))
    (h : ∀ R, ∃ C', ∀ r ∈ Icc r₀ R, ∀ r' ∈ Icc r₀ R, r ≤ r' →
      r' - r ≤ C * (1 + r) * dist (b r) (b r') + C' * dist (s r) (s r') ^ 2) : False := by
  set V := (eVariationOn b (Ici r₀)).toReal
  obtain ⟨R, hR, hR₀⟩ := (((Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1
    tendsto_id)).eventually_gt_atTop (Real.log (1 + r₀) + (|C| * V + 1))).and
      (eventually_ge_atTop r₀)).exists
  obtain ⟨C', hC'⟩ := h R
  set V' := (eVariationOn s (Icc r₀ R)).toReal
  have hV' : 0 ≤ V' := ENNReal.toReal_nonneg
  -- short steps
  have hε : 0 < 1 / ((|C'| + 1) * (V' + 1)) := by positivity
  obtain ⟨δ, hδ, hs'⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_Icc (a := r₀) (b := R)).uniformContinuousOn_of_continuous
      (hc.mono Icc_subset_Ici_self)) _ hε
  obtain ⟨n, hn⟩ := exists_nat_gt ((R - r₀) / δ)
  have hn0 : (0 : ℝ) < n := (div_nonneg (sub_nonneg.2 hR₀) hδ.le).trans_lt hn
  set q := (R - r₀) / n with hq
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.2 hR₀) hn0.le
  have hqδ : q ≤ δ := by
    rw [hq, div_le_iff₀ hn0, mul_comm]
    exact ((div_lt_iff₀ hδ).1 hn).le
  set u : ℕ → ℝ := fun i => r₀ + i * q with hu
  have hu0 : u 0 = r₀ := by simp [hu]
  have hun : u n = R := by
    simp only [hu, hq]
    field_simp
    ring
  have hmono : Monotone u := fun i j hij => by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    simp only [hu]
    gcongr
  have hmem : ∀ i ≤ n, u i ∈ Icc r₀ R := fun i hi =>
    ⟨hu0 ▸ hmono (Nat.zero_le i), hun ▸ hmono hi⟩
  have hstep : ∀ i ∈ Finset.range n, Real.log (1 + u (i + 1)) - Real.log (1 + u i) ≤
      |C| * dist (b (u i)) (b (u (i + 1))) + 1 / (V' + 1) * dist (s (u i)) (s (u (i + 1))) := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    have h1 := hmem i hi.le
    have h2 := hmem (i + 1) hi
    have hpos : 0 < 1 + u i := by linarith [h1.1]
    have hpos' : 0 < 1 + u (i + 1) := by linarith [h2.1]
    have hle : u i ≤ u (i + 1) := hmono i.le_succ
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos' hpos)
    rw [Real.log_div hpos'.ne' hpos.ne', div_sub_one hpos.ne', le_div_iff₀ hpos] at hlog
    have hd := hs' _ h1 _ h2 (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
      simp only [hu]
      push_cast
      linarith)
    set d := dist (b (u i)) (b (u (i + 1)))
    set e := dist (s (u i)) (s (u (i + 1)))
    have hd0 : 0 ≤ d := dist_nonneg
    have he0 : 0 ≤ e := dist_nonneg
    have h3 := hC' _ h1 _ h2 hle
    have h4 : C * (1 + u i) * d ≤ |C| * d * (1 + u i) := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hd0) hpos.le
    have h5 : |C'| * e ≤ 1 / (V' + 1) := by
      rw [le_div_iff₀ (by linarith)]
      rw [le_div_iff₀ (by positivity)] at hd
      nlinarith [mul_nonneg he0 (by linarith : 0 ≤ V' + 1)]
    have h6 : C' * e ^ 2 ≤ 1 / (V' + 1) * e * (1 + u i) := by
      calc C' * e ^ 2 ≤ |C'| * e * e := by
            rw [pow_two, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C') he0) he0
        _ ≤ 1 / (V' + 1) * e := mul_le_mul_of_nonneg_right h5 he0
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [h1.1])
    nlinarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub fun i => Real.log (1 + u i), hu0, hun, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have h1 := sum_dist_le_of_boundedVariationOn hb (n := n) (hmono.monotoneOn _)
    fun i hi => (hmem i hi).1
  have h2 := sum_dist_le_of_boundedVariationOn (hs R) (n := n) (hmono.monotoneOn _) hmem
  have h3 : 1 / (V' + 1) * V' ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one (by linarith)]
    linarith
  have h4 := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / (V' + 1) by positivity)
  simp only [comp_apply, id] at hR
  linarith

end FurtherProofs.SeidelSmith
