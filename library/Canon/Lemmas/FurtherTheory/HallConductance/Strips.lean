/-
Two crossing strips of the plane are near each other in a summable set of pairs.
-/
import Canon.Lemmas.LatticeDynamics.LatticeGeometry
import Canon.Lemmas.LatticeDynamics.QuasiLocal

/-!
# Crossing strips

Inverse fourth powers of the distance are summable over the pairs of a site of a vertical strip and
one of a horizontal strip.

* `FurtherTheory.summable_indicator_strips`
-/

open LatticeDynamics

namespace FurtherTheory

/-- The inverse squares of the distances to the origin in a strip of the plane are summable. -/
theorem summable_indicator_strip {k l : Fin 2} (hkl : k ≠ l) (w : ℕ) :
    Summable ({x : Fin 2 → ℤ | (x k).natAbs ≤ w}.indicator
      fun x => ((1 + (x l).natAbs : ℝ) ^ 2)⁻¹) := by
  have hg : Summable fun n : ℤ => ((1 + n.natAbs : ℝ) ^ 2)⁻¹ :=
    summable_int_iff_summable_nat_and_neg.2
      ⟨by simpa using summable_inv_one_add_sq, by simpa using summable_inv_one_add_sq⟩
  have hf : Summable ({n : ℤ | n.natAbs ≤ w}.indicator fun _ => (1 : ℝ)) := by
    refine summable_of_hasFiniteSupport ((Set.finite_Icc (-(w : ℤ)) w).subset fun n hn => ?_)
    have : n ∈ {n : ℤ | n.natAbs ≤ w} := Set.mem_of_indicator_ne_zero hn
    have : n.natAbs ≤ w := this
    exact ⟨by omega, by omega⟩
  have hf0 : ∀ n, 0 ≤ {n : ℤ | n.natAbs ≤ w}.indicator (fun _ => (1 : ℝ)) n := fun n =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) n
  have hinj : Function.Injective fun x : Fin 2 → ℤ => (x k, x l) := fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext i
    have hi : i = k ∨ i = l := by omega
    rcases hi with rfl | rfl <;> assumption
  refine ((hf.mul_of_nonneg hg hf0 fun n => by positivity).comp_injective hinj).congr fun x => ?_
  by_cases hx : (x k).natAbs ≤ w
  · simp [Set.indicator, hx]
  · simp [Set.indicator, hx]

/-- **Crossing strips.** Inverse fourth powers of the distance are summable over the pairs of sites
of two crossing strips. -/
theorem summable_indicator_strips {k l : Fin 2} (hkl : k ≠ l) (w : ℕ) (C : ℝ) :
    Summable ({p : (Fin 2 → ℤ) × (Fin 2 → ℤ) | (p.1 k).natAbs ≤ w ∧ (p.2 l).natAbs ≤ w}.indicator
      fun p => C * ((1 + (supGeometry (Fin 2)).dist p.1 p.2 : ℝ) ^ 4)⁻¹) := by
  have h := (summable_indicator_strip hkl w).mul_of_nonneg (summable_indicator_strip hkl.symm w)
    (fun x => Set.indicator_nonneg (fun _ _ => by positivity) x)
    fun x => Set.indicator_nonneg (fun _ _ => by positivity) x
  refine .of_norm_bounded (h.mul_left (|C| * (1 + w) ^ 4)) fun p => ?_
  by_cases hp : (p.1 k).natAbs ≤ w ∧ (p.2 l).natAbs ≤ w
  · rw [Set.indicator_of_mem (show p ∈ {p : (Fin 2 → ℤ) × (Fin 2 → ℤ) | (p.1 k).natAbs ≤ w ∧
      (p.2 l).natAbs ≤ w} from hp), Set.indicator_of_mem (show p.1 ∈ {x : Fin 2 → ℤ |
      (x k).natAbs ≤ w} from hp.1), Set.indicator_of_mem (show p.2 ∈ {x : Fin 2 → ℤ |
      (x l).natAbs ≤ w} from hp.2), norm_mul, Real.norm_eq_abs, mul_assoc, ← mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
    set D := (supGeometry (Fin 2)).dist p.1 p.2 with hD
    have hd : ∀ i, (p.1 i - p.2 i).natAbs ≤ D := fun i =>
      Finset.le_sup (f := fun i => (p.1 i - p.2 i).natAbs) (Finset.mem_univ i)
    have h1 : (1 + (p.1 l).natAbs : ℝ) ≤ (1 + w) * (1 + D) := by
      have h1 := hd l
      have : 1 + (p.1 l).natAbs ≤ (1 + w) * (1 + D) := by nlinarith [hp.2, (by omega :
        (p.1 l).natAbs ≤ w + D)]
      exact_mod_cast this
    have h2 : (1 + (p.2 k).natAbs : ℝ) ≤ (1 + w) * (1 + D) := by
      have h1 := hd k
      have : 1 + (p.2 k).natAbs ≤ (1 + w) * (1 + D) := by nlinarith [hp.1, (by omega :
        (p.2 k).natAbs ≤ w + D)]
      exact_mod_cast this
    rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (1 + (p.1 l).natAbs : ℝ) ^ 2 * (1 + (p.2 k).natAbs : ℝ) ^ 2
        ≤ ((1 + w) * (1 + D) : ℝ) ^ 2 * ((1 + w) * (1 + D) : ℝ) ^ 2 := by gcongr
      _ = (1 + w : ℝ) ^ 4 * (1 + D : ℝ) ^ 4 := by ring
  · rw [Set.indicator_of_notMem (show p ∉ {p : (Fin 2 → ℤ) × (Fin 2 → ℤ) | (p.1 k).natAbs ≤ w ∧
      (p.2 l).natAbs ≤ w} from hp), norm_zero]
    exact mul_nonneg (by positivity) (mul_nonneg
      (Set.indicator_nonneg (fun _ _ => by positivity) _)
      (Set.indicator_nonneg (fun _ _ => by positivity) _))

end FurtherTheory
