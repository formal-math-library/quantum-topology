import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.NumberField.Basic

/-!
# The Jones point of a hyperbola of the Tutte plane

On the hyperbola `(a - 1) * (b - 1) = q` the Jones polynomial sits at the points
`(-t⁻¹, -t)` with `t + 2 + t⁻¹ = q`. This file finds such a `t`, with a square root `s`, in a
finite extension of a number field, and shows that `t` is no root of unity of order dividing
`2`, `3`, `4` or `6` unless `q` is one of `0, 1, 2, 3, 4`.

* `Graph.mem_of_pow_eq_one_of_sq_add_eq_zero`: the orders `2, 3, 4, 6` force
  `q ∈ {0, 1, 2, 3, 4}`.
* `Graph.exists_numberField_unit_of_not_mem`: the extension and the unit `s`.
-/

open Polynomial

namespace Graph

/-- In a field let `t ≠ 0` be a root of `X ^ 2 + (2 - Q) * X + 1`, that is, `t + 2 + t⁻¹ = Q`.
If `t ^ k = 1` for one of `k = 2, 3, 4, 6`, then `Q` is one of `0, 1, 2, 3, 4`. -/
theorem mem_of_pow_eq_one_of_sq_add_eq_zero {L : Type*} [Field L] {t Q : L} (ht : t ≠ 0)
    (h : t ^ 2 + (2 - Q) * t + 1 = 0) {k : ℕ} (hk : k ∈ ({2, 3, 4, 6} : Set ℕ))
    (h1 : t ^ k = 1) : Q ∈ ({0, 1, 2, 3, 4} : Set L) := by
  have hone : t = 1 → Q = 4 := by
    rintro rfl
    linear_combination -h
  have hneg : t = -1 → Q = 0 := by
    rintro rfl
    linear_combination h
  have hsq : t ^ 2 = 1 → Q = 0 ∨ Q = 4 := by
    intro h2
    have : (t - 1) * (t + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 this with h' | h'
    · exact Or.inr (hone (sub_eq_zero.1 h'))
    · exact Or.inl (hneg (eq_neg_of_add_eq_zero_left h'))
  have hcube : t ^ 3 = 1 → Q = 1 ∨ Q = 4 := by
    intro h3
    have : (t - 1) * (t ^ 2 + t + 1) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 this with h' | h'
    · exact Or.inr (hone (sub_eq_zero.1 h'))
    · refine Or.inl ?_
      have : (1 - Q) * t = 0 := by linear_combination h - h'
      rcases mul_eq_zero.1 this with h'' | h''
      · linear_combination -h''
      · exact absurd h'' ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk ⊢
  rcases hk with rfl | rfl | rfl | rfl
  · rcases hsq h1 with h' | h' <;> simp [h']
  · rcases hcube h1 with h' | h' <;> simp [h']
  · have : (t ^ 2 - 1) * (t ^ 2 + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h' | h'
    · rcases hsq (sub_eq_zero.1 h') with h'' | h'' <;> simp [h'']
    · have : (2 - Q) * t = 0 := by linear_combination h - h'
      rcases mul_eq_zero.1 this with h'' | h''
      · have : Q = 2 := by linear_combination -h''
        simp [this]
      · exact absurd h'' ht
  · have : (t ^ 3 - 1) * (t ^ 3 + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h' | h'
    · rcases hcube (sub_eq_zero.1 h') with h'' | h'' <;> simp [h'']
    · have : (t + 1) * (t ^ 2 - t + 1) = 0 := by linear_combination h'
      rcases mul_eq_zero.1 this with h'' | h''
      · simp [hneg (eq_neg_of_add_eq_zero_left h'')]
      · have : (3 - Q) * t = 0 := by linear_combination h - h''
        rcases mul_eq_zero.1 this with h3 | h3
        · have : Q = 3 := by linear_combination -h3
          simp [this]
        · exact absurd h3 ht

/-- For an element `q` of a number field `K` other than `0, 1, 2, 3, 4` there are a number
field `L` above `K` and a unit `s` of `L` with `(-s - s⁻¹) ^ 2 = q` such that `s ^ 2` is no root
of unity of order dividing `2`, `3`, `4` or `6`: the field `L` is the splitting field of
`X ^ 4 + (2 - q) * X ^ 2 + 1` over `K` and `s` is a root of that polynomial. -/
theorem exists_numberField_unit_of_not_mem {K : Type} [Field K] [NumberField K] (q : K)
    (hq : q ∉ ({0, 1, 2, 3, 4} : Set K)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (ψ : K →+* L) (s : Lˣ),
      (-(s : L) - (s : L)⁻¹) ^ 2 = ψ q ∧
        ¬ ∃ k ∈ ({2, 3, 4, 6} : Set ℕ), ((s : L) ^ 2) ^ k = 1 := by
  set p : K[X] := X ^ 4 + C (2 - q) * X ^ 2 + 1 with hp
  have hdeg : p.degree = 4 := by
    rw [hp]
    compute_degree!
  have hdeg' : (p.map (algebraMap K p.SplittingField)).degree ≠ 0 := by
    rw [degree_map, hdeg]
    norm_num
  obtain ⟨s, hs⟩ := (SplittingField.splits p).exists_eval_eq_zero hdeg'
  have hs' : s ^ 4 + (2 - algebraMap K p.SplittingField q) * s ^ 2 + 1 = 0 := by
    simpa [hp, map_ofNat] using hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs'
  have : NumberField p.SplittingField := NumberField.of_module_finite K p.SplittingField
  refine ⟨p.SplittingField, inferInstance, inferInstance, algebraMap K p.SplittingField,
    Units.mk0 s hs0, ?_, ?_⟩
  · rw [Units.val_mk0]
    field_simp
    linear_combination hs'
  · rintro ⟨k, hk, h1⟩
    rw [Units.val_mk0] at h1
    have hmem := mem_of_pow_eq_one_of_sq_add_eq_zero (Q := algebraMap K p.SplittingField q)
      (pow_ne_zero 2 hs0) (by linear_combination hs') hk h1
    refine hq ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    have hinj := (algebraMap K p.SplittingField).injective
    rcases hmem with h | h | h | h | h
    · exact Or.inl (hinj (by rw [h, map_zero]))
    · exact Or.inr (Or.inl (hinj (by rw [h, map_one])))
    · exact Or.inr (Or.inr (Or.inl (hinj (by rw [h, map_ofNat]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hinj (by rw [h, map_ofNat])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hinj (by rw [h, map_ofNat])))))

end Graph
