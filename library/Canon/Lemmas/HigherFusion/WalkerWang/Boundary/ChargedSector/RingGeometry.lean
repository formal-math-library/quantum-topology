/-
The square rings of the boundary plane.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.ConeGeometry
import Mathlib.Algebra.Order.Round
import Mathlib.Order.Interval.Finset.Defs

/-!
# Square rings in the boundary plane

The edge sites along the first axis in the boundary plane are sorted into rings by the larger of
the absolute values of the two coordinates. Every cone meets all rings but finitely many.

## Main definitions

* `HigherFusion.WalkerWang.ringSite`, `HigherFusion.WalkerWang.ringSites`: the sites of the rings.

## Main results

* `HigherFusion.WalkerWang.Cone.exists_forall_mem_sites`
* `HigherFusion.WalkerWang.Cone.exists_ringSite_mem`
-/

open Quantum.Lattice

namespace HigherFusion.WalkerWang

/-- The edge along the first axis at the point `c` of the boundary plane. -/
abbrev ringSite (c : ℤ × ℤ) : Site := Sum.inl (Sum.inl ((c.1, c.2, 0), 0))

/-- The ring of a site: the larger absolute value of its first two coordinates. -/
def ringIndex (s : Site) : ℕ := max (basePoint s).1.natAbs (basePoint s).2.1.natAbs

/-- Different points have different edges. -/
theorem ringSite_injective : Function.Injective ringSite := fun c c' h => by
  simp only [ringSite, Sum.inl.injEq, Prod.mk.injEq, and_true] at h
  exact Prod.ext h.1 h.2

/-- The chosen site of the `n`th ring: that on the first axis. -/
abbrev hubSite (n : ℕ) : Site := ringSite ((n : ℤ), 0)

/-- The edge sites of the `n`th ring. -/
noncomputable def ringSites (n : ℕ) : Finset Site :=
  (((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).image ringSite).filter
    fun s => ringIndex s = n

/-- A ring consists of the edge sites of its index. -/
theorem mem_ringSites {n : ℕ} {c : ℤ × ℤ} : ringSite c ∈ ringSites n ↔ ringIndex (ringSite c) = n := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2
    ⟨Finset.mem_image_of_mem _ ?_, h⟩⟩
  simp only [ringIndex, basePoint] at h
  simp only [Finset.mem_product, Finset.mem_Icc]
  omega

/-- The index of the chosen site. -/
theorem ringIndex_hubSite (n : ℕ) : ringIndex (hubSite n) = n := by
  simp [ringIndex, basePoint]

/-- The sites of a ring have its index. -/
theorem ringIndex_eq_of_mem {n : ℕ} {s : Site} (h : s ∈ ringSites n) : ringIndex s = n :=
  (Finset.mem_filter.1 h).2

namespace Cone

variable {θ₀ : ℝ}

/-- Far out along the middle direction everything near that ray lies in the cone. -/
theorem exists_forall_mem_sites (C : Cone θ₀) : ∃ R : ℝ, ∀ r ≥ R, ∀ s : Site,
    |((basePoint s).1 : ℝ) - (C.apex.1 + r * Real.cos ((C.start + C.finish) / 2))| +
      |((basePoint s).2.1 : ℝ) - (C.apex.2 + r * Real.sin ((C.start + C.finish) / 2))| ≤ 1 →
      s ∈ C.sites := by
  set m : ℝ := (C.start + C.finish) / 2 with hm
  have hal : 0 < (C.finish - C.start) / 2 := by linarith [C.start_lt_finish]
  obtain ⟨δ, hδ, harg⟩ :=
    Metric.continuousAt_iff.1 (Complex.continuousAt_arg Complex.one_mem_slitPlane) _ hal
  refine ⟨1 / δ + 2, fun r hr s hs => ?_⟩
  have hδ' : 0 < 1 / δ := by positivity
  have hr0 : 0 < r := by linarith
  have hrδ : 1 / r < δ := (div_lt_comm₀ hr0 hδ).2 (by linarith)
  set z : ℂ := ⟨(basePoint s).1 - C.apex.1, (basePoint s).2.1 - C.apex.2⟩ with hz
  set e : ℂ := (r : ℂ) * Complex.exp (m * Complex.I) with he
  have hne : e ≠ 0 := mul_ne_zero (by exact_mod_cast hr0.ne') (Complex.exp_ne_zero _)
  have hnorm : ‖e‖ = r := by
    rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr0.le]
  set u : ℂ := z / e with hu
  have hd : ‖z - e‖ ≤ 1 := by
    refine ((Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_).trans hs
    simp only [hz, he, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_sub]
  have hu1 : ‖u - 1‖ ≤ 1 / r := by
    rw [hu, div_sub_one hne, norm_div, hnorm]
    exact div_le_div_of_nonneg_right hd hr0.le
  have ha := harg (x := u) (by rw [dist_eq_norm]; linarith)
  rw [dist_eq_norm, Complex.arg_one, sub_zero, Real.norm_eq_abs, abs_lt] at ha
  have hu0 : u ≠ 0 := fun h => by
    rw [h, zero_sub, norm_neg, norm_one, le_div_iff₀ hr0] at hu1
    linarith
  have hzu : z = ((r * ‖u‖ : ℝ) : ℂ) * Complex.exp (((m + u.arg : ℝ) : ℂ) * Complex.I) := by
    rw [← div_mul_cancel₀ z hne, ← hu]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
    rw [he]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  refine ⟨m + u.arg, ⟨by linarith [ha.1], by linarith [ha.2]⟩, r * ‖u‖,
    mul_pos hr0 (norm_pos_iff.2 hu0), ?_, ?_⟩
  · have := congrArg Complex.re hzu
    simp only [hz, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
    linarith
  · have := congrArg Complex.im hzu
    simp only [hz, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at this
    linarith

/-- Every cone meets all rings from some one on. -/
theorem exists_ringSite_mem (C : Cone θ₀) :
    ∃ N, ∀ n ≥ N, ∃ c : ℤ × ℤ, ringIndex (ringSite c) = n ∧ ringSite c ∈ C.sites := by
  obtain ⟨R, hR⟩ := C.exists_forall_mem_sites
  set m : ℝ := (C.start + C.finish) / 2
  set f : ℝ → ℝ := fun r =>
    max |C.apex.1 + r * Real.cos m| |C.apex.2 + r * Real.sin m| with hf
  obtain ⟨N, hN⟩ := exists_nat_gt (f R)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : f R ≤ n := hN.le.trans (by exact_mod_cast hn)
  set r₁ : ℝ := max R (2 * ((n : ℝ) + |C.apex.1| + |C.apex.2|)) with hr₁
  have h₁ : (n : ℝ) ≤ f r₁ := by
    have hpos : 0 ≤ r₁ := le_trans (by positivity) (le_max_right _ _)
    have hle : 2 * ((n : ℝ) + |C.apex.1| + |C.apex.2|) ≤ r₁ := le_max_right _ _
    have hsq := Real.sin_sq_add_cos_sq m
    have hhalf : 1 ≤ |Real.cos m| + |Real.sin m| := by
      nlinarith [sq_abs (Real.cos m), sq_abs (Real.sin m), abs_nonneg (Real.cos m),
        abs_nonneg (Real.sin m)]
    have e1 : r₁ * |Real.cos m| ≤ |C.apex.1 + r₁ * Real.cos m| + |C.apex.1| := by
      have := abs_sub (C.apex.1 + r₁ * Real.cos m) C.apex.1
      rwa [add_sub_cancel_left, abs_mul, abs_of_nonneg hpos] at this
    have e2 : r₁ * |Real.sin m| ≤ |C.apex.2 + r₁ * Real.sin m| + |C.apex.2| := by
      have := abs_sub (C.apex.2 + r₁ * Real.sin m) C.apex.2
      rwa [add_sub_cancel_left, abs_mul, abs_of_nonneg hpos] at this
    have e3 : r₁ ≤ r₁ * |Real.cos m| + r₁ * |Real.sin m| := by
      rw [← mul_add]
      exact le_mul_of_one_le_right hpos hhalf
    have e4 : |C.apex.1 + r₁ * Real.cos m| ≤ f r₁ := le_max_left _ _
    have e5 : |C.apex.2 + r₁ * Real.sin m| ≤ f r₁ := le_max_right _ _
    linarith [abs_nonneg C.apex.1, abs_nonneg C.apex.2]
  have hcont : Continuous f := by rw [hf]; fun_prop
  obtain ⟨r, ⟨hr, -⟩, hfr⟩ :=
    intermediate_value_Icc (le_max_left R _) hcont.continuousOn ⟨hn', h₁⟩
  set p := C.apex.1 + r * Real.cos m
  set q := C.apex.2 + r * Real.sin m
  have hfr' : max |p| |q| = n := hfr
  have key : ∀ v : ℝ, |v| ≤ n → (round v).natAbs ≤ n ∧ (|v| = n → (round v).natAbs = n) := by
    intro v hv
    obtain ⟨ha, hb⟩ := abs_le.1 hv
    have h1 : -(n : ℤ) ≤ round v := by
      rw [round_eq, Int.le_floor]
      push_cast
      linarith
    have h2 : round v ≤ n := by
      rw [round_eq, ← Int.lt_add_one_iff, Int.floor_lt]
      push_cast
      linarith
    refine ⟨by omega, fun hv' => ?_⟩
    rcases (abs_eq (Nat.cast_nonneg n)).1 hv' with h | h
    · rw [h, round_natCast]
      simp
    · rw [h, show (-(n : ℝ)) = (((-(n : ℤ)) : ℤ) : ℝ) by push_cast; rfl, round_intCast]
      simp
  obtain ⟨hp, hp'⟩ := key p (hfr' ▸ le_max_left _ _)
  obtain ⟨hq, hq'⟩ := key q (hfr' ▸ le_max_right _ _)
  refine ⟨(round p, round q), ?_, hR r hr _ ?_⟩
  · simp only [ringIndex, basePoint]
    rcases max_choice |p| |q| with h | h
    · rw [hp' (h.symm.trans hfr')]
      exact max_eq_left hq
    · rw [hq' (h.symm.trans hfr')]
      exact max_eq_right hp
  · change |((round p : ℤ) : ℝ) - p| + |((round q : ℤ) : ℝ) - q| ≤ 1
    rw [abs_sub_comm, abs_sub_comm _ q]
    linarith [abs_sub_round p, abs_sub_round q]

end Cone

end HigherFusion.WalkerWang
