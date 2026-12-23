/-
Arcs in the standard triangle, for the tests of normal arcs.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Separation.Lemmas

/-!
# Arcs in the standard triangle

Straight segments between two sides of the standard triangle, the median through a vertex, and an
arc that leaves and re-enters the triangle through the same side.
-/

open Set Topology

namespace Published2.NormalArc

/-- The barycentric coordinates of a point of the triangle have sum one. -/
theorem sum_eq_one (x : stdSimplex ℝ (Fin 3)) : x 0 + x 1 + x 2 = 1 := by
  rw [← Fin.sum_univ_three]
  exact stdSimplex.sum_eq_one x

/-- The point of the triangle with the barycentric coordinates `a`, `b`, `c`. -/
def point (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    stdSimplex ℝ (Fin 3) :=
  ⟨![a, b, c], fun k => by fin_cases k <;> simpa, by simp [Fin.sum_univ_three, h]⟩

/-- A path in the triangle given by three continuous coordinates is an embedding if one of them,
or another continuous function of the point, recovers the parameter. -/
theorem isEmbedding_of_leftInverse {γ : unitInterval → stdSimplex ℝ (Fin 3)}
    (hc : ∀ k, Continuous fun t => γ t k) {f : stdSimplex ℝ (Fin 3) → ℝ}
    (hf : ∀ t, f (γ t) = t) : IsEmbedding γ :=
  ((Continuous.subtype_mk (continuous_pi hc) _).isClosedEmbedding fun s t hst =>
    Subtype.ext ((hf s).symm.trans ((congrArg f hst).trans (hf t)))).isEmbedding

/-- The zero set in the triangle of a linear form that is negative at the first vertex and positive
at the other two is a straight segment from the third side to the second. -/
theorem exists_section {c : Fin 3 → ℝ} (h0 : c 0 < 0) (h1 : 0 < c 1) (h2 : 0 < c 2) :
    ∃ γ : unitInterval → stdSimplex ℝ (Fin 3), IsEmbedding γ ∧
      range γ = {x | ∑ k, c k * x k = 0} ∧ (∀ t, (∃ k, γ t k = 0) ↔ t = 0 ∨ t = 1) ∧
      (∀ k, γ 0 k = 0 ↔ k = 2) ∧ ∀ k, γ 1 k = 0 ↔ k = 1 := by
  have d1 : 0 < c 1 - c 0 := by linarith
  have d2 : 0 < c 2 - c 0 := by linarith
  have hn : 0 < -c 0 := neg_pos.2 h0
  have hc0 : c 0 ≠ 0 := h0.ne
  -- the second coordinate falls from `b` to `0`, the third rises from `0` to `e`
  have hb : 0 < -c 0 / (c 1 - c 0) := div_pos hn d1
  have he : 0 < -c 0 / (c 2 - c 0) := div_pos hn d2
  have hp : 0 < c 1 / (c 1 - c 0) := div_pos h1 d1
  have hq : 0 < c 2 / (c 2 - c 0) := div_pos h2 d2
  have hx0 : ∀ t : unitInterval,
      0 < (1 - t : ℝ) * (c 1 / (c 1 - c 0)) + t * (c 2 / (c 2 - c 0)) := fun t => by
    rcases t.2.1.eq_or_lt with ht | ht
    · rw [← ht]
      simpa using hp
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) hp.le) (mul_pos ht hq)
  let γ : unitInterval → stdSimplex ℝ (Fin 3) := fun t =>
    point ((1 - t : ℝ) * (c 1 / (c 1 - c 0)) + t * (c 2 / (c 2 - c 0)))
      ((1 - t : ℝ) * (-c 0 / (c 1 - c 0))) (t * (-c 0 / (c 2 - c 0))) (hx0 t).le
      (mul_nonneg (sub_nonneg.2 t.2.2) hb.le) (mul_nonneg t.2.1 he.le) (by field_simp; ring)
  have e0 : ∀ t, γ t 0 = (1 - t : ℝ) * (c 1 / (c 1 - c 0)) + t * (c 2 / (c 2 - c 0)) := fun _ => rfl
  have e1 : ∀ t, γ t 1 = (1 - t : ℝ) * (-c 0 / (c 1 - c 0)) := fun _ => rfl
  have e2 : ∀ t, γ t 2 = t * (-c 0 / (c 2 - c 0)) := fun _ => rfl
  have z0 : ∀ t, γ t 0 ≠ 0 := fun t => (hx0 t).ne'
  have z1 : ∀ t, γ t 1 = 0 ↔ t = 1 := fun t => by
    rw [e1, mul_eq_zero, or_iff_left hb.ne', sub_eq_zero, eq_comm, ← Subtype.coe_inj]
    rfl
  have z2 : ∀ t, γ t 2 = 0 ↔ t = 0 := fun t => by
    rw [e2, mul_eq_zero, or_iff_left he.ne', ← Subtype.coe_inj]
    rfl
  refine ⟨γ, isEmbedding_of_leftInverse (f := fun x => x 2 * ((c 2 - c 0) / -c 0)) ?_ fun t => ?_,
    ?_, fun t => ?_, fun k => ?_, fun k => ?_⟩
  · intro k
    fin_cases k
    · change Continuous fun t : unitInterval =>
        (1 - t : ℝ) * (c 1 / (c 1 - c 0)) + t * (c 2 / (c 2 - c 0))
      fun_prop
    · change Continuous fun t : unitInterval => (1 - t : ℝ) * (-c 0 / (c 1 - c 0))
      fun_prop
    · change Continuous fun t : unitInterval => (t : ℝ) * (-c 0 / (c 2 - c 0))
      fun_prop
  · rw [e2]
    field_simp
  · ext x
    have hs := sum_eq_one x
    constructor
    · rintro ⟨t, rfl⟩
      change ∑ k, c k * γ t k = 0
      rw [Fin.sum_univ_three, e0, e1, e2]
      field_simp
      ring
    · intro (hx : ∑ k, c k * x k = 0)
      rw [Fin.sum_univ_three] at hx
      have ht0 : 0 ≤ x 2 * (c 2 - c 0) / -c 0 :=
        div_nonneg (mul_nonneg (stdSimplex.zero_le x 2) d2.le) hn.le
      have ht1 : x 2 * (c 2 - c 0) / -c 0 ≤ 1 := by
        rw [div_le_one hn]
        nlinarith [mul_nonneg (stdSimplex.zero_le x 1) d1.le]
      refine ⟨⟨_, ht0, ht1⟩, DFunLike.ext _ _ fun k => ?_⟩
      fin_cases k
      · refine (e0 _).trans (?_ : _ = x 0)
        field_simp
        linear_combination (-(c 0 * c 1)) * hs + c 0 * hx
      · refine (e1 _).trans (?_ : _ = x 1)
        field_simp
        linear_combination c 0 * hs - hx
      · refine (e2 _).trans (?_ : _ = x 2)
        field_simp
  · constructor
    · rintro ⟨k, hk⟩
      fin_cases k
      · exact absurd hk (z0 t)
      · exact Or.inr ((z1 t).1 hk)
      · exact Or.inl ((z2 t).1 hk)
    · rintro (ht | ht)
      · exact ⟨2, (z2 t).2 ht⟩
      · exact ⟨1, (z1 t).2 ht⟩
  · fin_cases k
    · exact ⟨fun h => absurd h (z0 0), fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd ((z1 0).1 h) zero_ne_one, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => rfl, fun _ => (z2 0).2 rfl⟩
  · fin_cases k
    · exact ⟨fun h => absurd h (z0 1), fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => rfl, fun _ => (z1 1).2 rfl⟩
    · exact ⟨fun h => absurd ((z2 1).1 h) one_ne_zero, fun h => absurd h (by decide)⟩

/-- A level of the first barycentric coordinate between `0` and `1` is a straight segment from the
third side to the second. -/
theorem exists_level {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ∃ γ : unitInterval → stdSimplex ℝ (Fin 3), IsEmbedding γ ∧ range γ = {x | x 0 = a} ∧
      (∀ t, (∃ k, γ t k = 0) ↔ t = 0 ∨ t = 1) ∧ (∀ k, γ 0 k = 0 ↔ k = 2) ∧
      ∀ k, γ 1 k = 0 ↔ k = 1 := by
  obtain ⟨γ, h, hr, hγ⟩ := exists_section (c := ![a - 1, a, a]) (by simpa using h1) (by simpa)
    (by simpa)
  refine ⟨γ, h, hr.trans ?_, hγ⟩
  ext x
  have hs := sum_eq_one x
  change ∑ k, ![a - 1, a, a] k * x k = 0 ↔ x 0 = a
  rw [Fin.sum_univ_three]
  change (a - 1) * x 0 + a * x 1 + a * x 2 = 0 ↔ x 0 = a
  constructor <;> intro h <;> linear_combination (a * hs - h)

/-- The components of the part of the triangle over countably many levels of the first coordinate
are these levels. -/
theorem connectedComponentIn_levels {V : Set ℝ} (hV : V.Countable) (h01 : V ⊆ Ioo 0 1)
    {x : stdSimplex ℝ (Fin 3)} (hx : x 0 ∈ V) :
    connectedComponentIn {y : stdSimplex ℝ (Fin 3) | y 0 ∈ V} x = {y | y 0 = x 0} := by
  have hc : Continuous fun y : stdSimplex ℝ (Fin 3) => y 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  refine Subset.antisymm (fun y hy => ?_) ?_
  · exact Set.Countable.isTotallyDisconnected hV _
      (image_subset_iff.2 (connectedComponentIn_subset {y : stdSimplex ℝ (Fin 3) | y 0 ∈ V} x))
      (isPreconnected_connectedComponentIn.image _ hc.continuousOn) (mem_image_of_mem _ hy)
      (mem_image_of_mem _ (mem_connectedComponentIn hx))
  · obtain ⟨γ, h, hr, -⟩ := exists_level (h01 hx).1 (h01 hx).2
    refine IsPreconnected.subset_connectedComponentIn ?_ rfl
      fun y (hy : y 0 = x 0) => show y 0 ∈ V from hy ▸ hx
    rw [← hr]
    exact isPreconnected_range h.continuous

/-- A parabola that enters the triangle through the third side and leaves it through the same
side. -/
theorem exists_return :
    ∃ γ : unitInterval → stdSimplex ℝ (Fin 3), IsEmbedding γ ∧
      range γ = {x | x 2 + (x 0 - x 1) ^ 2 = 1 / 4} ∧ (∀ t, (∃ k, γ t k = 0) ↔ t = 0 ∨ t = 1) ∧
      (∀ k, γ 0 k = 0 ↔ k = 2) ∧ ∀ k, γ 1 k = 0 ↔ k = 2 := by
  have h1 : ∀ t : unitInterval, 0 < 3 / 4 - (t : ℝ) + t ^ 2 / 2 := fun t => by
    nlinarith [sq_nonneg (1 - (t : ℝ))]
  let γ : unitInterval → stdSimplex ℝ (Fin 3) := fun t =>
    point (1 / 4 + t ^ 2 / 2) (3 / 4 - t + t ^ 2 / 2) (t * (1 - t)) (by positivity) (h1 t).le
      (mul_nonneg t.2.1 (sub_nonneg.2 t.2.2)) (by ring)
  have e0 : ∀ t, γ t 0 = 1 / 4 + (t : ℝ) ^ 2 / 2 := fun _ => rfl
  have e1 : ∀ t, γ t 1 = 3 / 4 - (t : ℝ) + t ^ 2 / 2 := fun _ => rfl
  have e2 : ∀ t, γ t 2 = (t : ℝ) * (1 - t) := fun _ => rfl
  have z0 : ∀ t, γ t 0 ≠ 0 := fun t => by rw [e0]; positivity
  have z1 : ∀ t, γ t 1 ≠ 0 := fun t => (h1 t).ne'
  have z2 : ∀ t, γ t 2 = 0 ↔ t = 0 ∨ t = 1 := fun t => by
    rw [e2, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)), ← Subtype.coe_inj, ← Subtype.coe_inj]
    rfl
  have hk : ∀ t, t = 0 ∨ t = 1 → ∀ k, γ t k = 0 ↔ k = 2 := fun t ht k => by
    fin_cases k
    · exact ⟨fun h => absurd h (z0 t), fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (z1 t), fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => rfl, fun _ => (z2 t).2 ht⟩
  refine ⟨γ, isEmbedding_of_leftInverse (f := fun x => x 0 - x 1 + 1 / 2) (fun k => ?_) fun t => ?_,
    ?_, fun t => ⟨?_, fun ht => ⟨2, (z2 t).2 ht⟩⟩, hk 0 (Or.inl rfl), hk 1 (Or.inr rfl)⟩
  · fin_cases k
    · change Continuous fun t : unitInterval => 1 / 4 + (t : ℝ) ^ 2 / 2
      fun_prop
    · change Continuous fun t : unitInterval => 3 / 4 - (t : ℝ) + t ^ 2 / 2
      fun_prop
    · change Continuous fun t : unitInterval => (t : ℝ) * (1 - t)
      fun_prop
  · rw [e0, e1]
    ring
  · ext x
    have hs := sum_eq_one x
    constructor
    · rintro ⟨t, rfl⟩
      change γ t 2 + (γ t 0 - γ t 1) ^ 2 = 1 / 4
      rw [e0, e1, e2]
      ring
    · intro (hx : x 2 + (x 0 - x 1) ^ 2 = 1 / 4)
      have h2 : (x 0 - x 1) ^ 2 ≤ (1 / 2) ^ 2 := by linarith [stdSimplex.zero_le x 2]
      obtain ⟨hl, hu⟩ := abs_le.1 (abs_le_of_sq_le_sq h2 (by norm_num))
      refine ⟨⟨x 0 - x 1 + 1 / 2, by linarith, by linarith⟩, DFunLike.ext _ _ fun k => ?_⟩
      fin_cases k
      · refine (e0 _).trans (?_ : _ = x 0)
        linear_combination (1 / 2) * hx - (1 / 2) * hs
      · refine (e1 _).trans (?_ : _ = x 1)
        linear_combination (1 / 2) * hx - (1 / 2) * hs
      · refine (e2 _).trans (?_ : _ = x 2)
        linear_combination -hx
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact absurd hk (z0 t)
    · exact absurd hk (z1 t)
    · exact (z2 t).1 hk

/-- The median of the triangle through the third vertex, where the first two coordinates vanish. -/
theorem exists_median :
    ∃ γ : unitInterval → stdSimplex ℝ (Fin 3), IsEmbedding γ ∧ range γ = {x | x 0 = x 1} ∧
      (∀ t, (∃ k, γ t k = 0) ↔ t = 0 ∨ t = 1) ∧ γ 0 0 = 0 ∧ γ 1 2 = 0 := by
  let γ : unitInterval → stdSimplex ℝ (Fin 3) := fun t =>
    point (t / 2) (t / 2) (1 - t) (div_nonneg t.2.1 zero_le_two) (div_nonneg t.2.1 zero_le_two)
      (sub_nonneg.2 t.2.2) (by ring)
  have e0 : ∀ t, γ t 0 = (t : ℝ) / 2 := fun _ => rfl
  have e1 : ∀ t, γ t 1 = (t : ℝ) / 2 := fun _ => rfl
  have e2 : ∀ t, γ t 2 = 1 - (t : ℝ) := fun _ => rfl
  have zt : ∀ t : unitInterval, (t : ℝ) / 2 = 0 ↔ t = 0 := fun t => by
    rw [div_eq_zero_iff, or_iff_left two_ne_zero, ← Subtype.coe_inj]
    rfl
  have z2 : ∀ t, γ t 2 = 0 ↔ t = 1 := fun t => by
    rw [e2, sub_eq_zero, eq_comm, ← Subtype.coe_inj]
    rfl
  refine ⟨γ, isEmbedding_of_leftInverse (f := fun x => 1 - x 2) (fun k => ?_) fun t => ?_, ?_,
    fun t => ⟨?_, ?_⟩, (zt 0).2 rfl, (z2 1).2 rfl⟩
  · fin_cases k
    · change Continuous fun t : unitInterval => (t : ℝ) / 2
      fun_prop
    · change Continuous fun t : unitInterval => (t : ℝ) / 2
      fun_prop
    · change Continuous fun t : unitInterval => 1 - (t : ℝ)
      fun_prop
  · rw [e2]
    ring
  · ext x
    have hs := sum_eq_one x
    constructor
    · rintro ⟨t, rfl⟩
      rfl
    · intro (hx : x 0 = x 1)
      refine ⟨⟨1 - x 2, by linarith [stdSimplex.le_one x 2], by linarith [stdSimplex.zero_le x 2]⟩,
        DFunLike.ext _ _ fun k => ?_⟩
      fin_cases k
      · refine (e0 _).trans (?_ : _ = x 0)
        linear_combination (-1 / 2) * hx - (1 / 2) * hs
      · refine (e1 _).trans (?_ : _ = x 1)
        linear_combination (1 / 2) * hx - (1 / 2) * hs
      · refine (e2 _).trans (?_ : _ = x 2)
        ring
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inl ((zt t).1 hk)
    · exact Or.inl ((zt t).1 hk)
    · exact Or.inr ((z2 t).1 hk)
  · rintro (ht | ht)
    · exact ⟨0, (zt t).2 ht⟩
    · exact ⟨2, (z2 t).2 ht⟩

end Published2.NormalArc
