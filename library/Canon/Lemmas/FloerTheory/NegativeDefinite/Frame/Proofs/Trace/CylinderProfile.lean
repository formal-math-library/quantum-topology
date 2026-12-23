/-
The profile of the cylinder in a trace.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Icc
import Canon.Lemmas.Manifold.IccCurve

/-!
# The profile of the cylinder

Over a point of height `a` the level `s` of the cylinder is placed at the radius `s / cylDen a s`
of the incoming collar: it increases from zero, at the top to `1 / a` for positive `a` and to
infinity otherwise, and smoothly so but at `a = 0`, `s = 1`.

## Main definitions

* `FloerTheory.NegativeDefinite.cylDen`: the denominator.

## Main results

* `FloerTheory.NegativeDefinite.injective_mfderiv_slab`: maps of a slab of triangular shape are
  immersions.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- The denominator of the radius in the cylinder. -/
def cylDen (a s : ℝ) : ℝ := (1 - s) + (a + √(a ^ 2 + (1 - s) ^ 2)) / 2

/-- Twice the smoothed positive part is not less than zero. -/
theorem add_sqrt_nonneg (a e : ℝ) : 0 ≤ a + √(a ^ 2 + e ^ 2) := by
  have := Real.sqrt_le_sqrt (show a ^ 2 ≤ a ^ 2 + e ^ 2 by nlinarith)
  rw [Real.sqrt_sq_eq_abs] at this
  linarith [neg_abs_le a]

/-- At the top the denominator is the positive part. -/
theorem cylDen_one (a : ℝ) : cylDen a 1 = max a 0 := by
  rw [cylDen, sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h, max_eq_left h]
    ring
  · rw [abs_of_nonpos h, max_eq_right h]
    ring

/-- The denominator is not negative. -/
theorem cylDen_nonneg (a : ℝ) {s : ℝ} (hs : s ≤ 1) : 0 ≤ cylDen a s := by
  rw [cylDen]
  linarith [add_sqrt_nonneg a (1 - s)]

/-- The denominator vanishes only at the top over points of height not above zero. -/
theorem cylDen_eq_zero {a s : ℝ} (hs : s ≤ 1) (h : cylDen a s = 0) : s = 1 ∧ a ≤ 0 := by
  have hs' : s = 1 := by
    rw [cylDen] at h
    linarith [add_sqrt_nonneg a (1 - s)]
  subst hs'
  rw [cylDen_one] at h
  exact ⟨rfl, max_eq_right_iff.1 h⟩

/-- The denominator decreases. -/
theorem cylDen_le (a : ℝ) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 1) : cylDen a t ≤ cylDen a s := by
  have h : √(a ^ 2 + (1 - t) ^ 2) ≤ √(a ^ 2 + (1 - s) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  rw [cylDen, cylDen]
  linarith

/-- The denominator is continuous. -/
theorem continuous_cylDen : Continuous fun p : ℝ × ℝ => cylDen p.1 p.2 := by
  unfold cylDen
  fun_prop

/-- The denominator is smooth off the corner. -/
theorem contDiffAt_cylDen {a s : ℝ} (h : a ≠ 0 ∨ s ≠ 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => cylDen p.1 p.2) (a, s) := by
  have hne : a ^ 2 + (1 - s) ^ 2 ≠ 0 := by
    rcases h with h | h
    · positivity
    · have : (1 - s) ≠ 0 := sub_ne_zero.2 h.symm
      positivity
  unfold cylDen
  exact (contDiffAt_const.sub contDiffAt_snd).add ((contDiffAt_fst.add
    (((contDiffAt_fst.pow 2).add ((contDiffAt_const.sub contDiffAt_snd).pow 2)).sqrt hne)).div_const
      2)

/-- The denominator decreases to first order. -/
theorem exists_hasDerivAt_cylDen {a s : ℝ} (hs : s ≤ 1) (h : a ≠ 0 ∨ s ≠ 1) :
    ∃ d < 0, HasDerivAt (cylDen a) d s := by
  have hne : a ^ 2 + (1 - s) ^ 2 ≠ 0 := by
    rcases h with h | h
    · positivity
    · have : (1 - s) ≠ 0 := sub_ne_zero.2 h.symm
      positivity
  refine ⟨_, ?_, ((hasDerivAt_id s).const_sub 1).add
    ((((((hasDerivAt_id s).const_sub 1).pow 2).const_add (a ^ 2)).sqrt hne).const_add a
      |>.div_const 2)⟩
  simp only [id_eq, Pi.pow_apply]
  have : (2 : ℕ) * (1 - s) ^ (2 - 1) * -1 / (2 * √(a ^ 2 + (1 - s) ^ 2)) ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    push_cast
    norm_num
    linarith
  linarith

/-- The radius in the cylinder increases. -/
theorem div_cylDen_lt {a s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (hd : cylDen a t ≠ 0) :
    s / cylDen a s < t / cylDen a t :=
  div_lt_div₀ hst (cylDen_le a hst.le ht) (hs.trans hst.le)
    ((cylDen_nonneg a ht).lt_of_ne' hd)

/-- The radius increases to first order. -/
theorem deriv_div_cylDen_ne_zero {a s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1)
    (hd : cylDen a s ≠ 0) : DifferentiableAt ℝ (fun t => t / cylDen a t) s ∧
      deriv (fun t => t / cylDen a t) s ≠ 0 := by
  have h : a ≠ 0 ∨ s ≠ 1 := by
    by_contra h
    simp only [not_or, not_not] at h
    exact hd (by rw [h.1, h.2, cylDen_one, max_self])
  obtain ⟨d, hd0, hD⟩ := exists_hasDerivAt_cylDen hs h
  have hpos : 0 < cylDen a s := (cylDen_nonneg a hs).lt_of_ne' hd
  refine ⟨((hasDerivAt_id s).div hD hd).differentiableAt, ?_⟩
  rw [((hasDerivAt_id' s).fun_div hD hd).deriv]
  exact (div_pos (by nlinarith) (by positivity)).ne'

/-- The inverse radius decreases to first order at the top, over negative height. -/
theorem deriv_cylDen_div_ne_zero {a : ℝ} (ha : a < 0) {k : ℝ} (hk : k ≠ 0) :
    DifferentiableAt ℝ (fun t => k * cylDen a t / t) 1 ∧
      deriv (fun t => k * cylDen a t / t) 1 ≠ 0 := by
  obtain ⟨d, hd0, hD⟩ := exists_hasDerivAt_cylDen le_rfl (.inl ha.ne)
  have h := (hD.const_mul k).fun_div (hasDerivAt_id' (1 : ℝ)) one_ne_zero
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.deriv, cylDen_one, max_eq_right ha.le]
  simp [hk, hd0.ne]

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]

/-- A map of a slab whose second component is an immersion of the base and whose first has
nonzero derivative along the interval is an immersion. -/
theorem injective_mfderiv_slab {K : M → ℝ → ℝ} {f : M → N} {z : M × unitInterval}
    (hK : MDifferentiableAt (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
      (fun w : M × unitInterval => K w.1 w.2) z)
    (hf : MDifferentiableAt I J f z.1) (hfi : Injective (mfderiv I J f z.1))
    (hd : DifferentiableAt ℝ (K z.1) z.2) (hd0 : deriv (K z.1) z.2 ≠ 0) :
    Injective (mfderiv (I.prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod J)
      (fun w : M × unitInterval => (K w.1 w.2, f w.1)) z) := by
  have hf' : MDifferentiableAt (I.prod (𝓡∂ 1)) J (fun w : M × unitInterval => f w.1) z :=
    hf.comp z mdifferentiableAt_fst
  rw [mfderiv_prodMk hK hf', show (fun w : M × unitInterval => f w.1) = f ∘ Prod.fst from rfl,
    mfderiv_comp z hf mdifferentiableAt_fst, mfderiv_fst]
  have hline := Manifold.injective_mfderiv_comp_subtypeVal_Icc (γ := K z.1) z.2 hd hd0
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨a, r⟩ := v
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hv
  have ha : a = 0 := hfi (h₂.trans (map_zero _).symm)
  subst ha
  have hsum := mfderiv_prod_eq_add_apply (v := ((0 : E), r)) hK
  refine Prod.ext rfl (hline ?_)
  refine Eq.trans ?_ (map_zero _).symm
  refine ((hsum.trans ?_).symm.trans h₁)
  exact (congrArg (· + _) (map_zero _)).trans (zero_add _)

end FloerTheory.NegativeDefinite

end
