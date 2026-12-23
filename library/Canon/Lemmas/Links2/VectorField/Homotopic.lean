/-
Concatenation of homotopies of vector fields.
-/
import Canon.Lemmas.Manifold.TangentSection

/-!
# Homotopies of vector fields: concatenation

A homotopy of vector fields on a subset `S` of a manifold, without zeros on a further subset `N`,
can be run backwards, and two homotopies can be run one after the other.

## Main results

* `Published2.VectorField.exists_homotopy_symm`, `Published2.VectorField.exists_homotopy_trans`.
-/

open scoped Manifold
open Set

namespace Published2.VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A homotopy of vector fields can be run backwards. -/
theorem exists_homotopy_symm {S N : Set M} {u v : ∀ x : M, TangentSpace I x}
    (h : ∃ F : ℝ → ∀ x : M, TangentSpace I x,
      ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle I M)) (Icc 0 1 ×ˢ S) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N, F t x ≠ 0) ∧ ∀ x ∈ S, F 0 x = u x ∧ F 1 x = v x) :
    ∃ F : ℝ → ∀ x : M, TangentSpace I x,
      ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle I M)) (Icc 0 1 ×ˢ S) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N, F t x ≠ 0) ∧ ∀ x ∈ S, F 0 x = v x ∧ F 1 x = u x := by
  obtain ⟨F, hF, hF', hF''⟩ := h
  refine ⟨fun t => F (1 - t), ?_,
    fun t ht y hy => hF' (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ y hy,
    fun y hy => ⟨by simpa using (hF'' y hy).2, by simpa using (hF'' y hy).1⟩⟩
  refine hF.comp (f := fun p : ℝ × M => (1 - p.1, p.2)) (by fun_prop) ?_
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hy⟩

/-- Two homotopies of vector fields can be run one after the other, each at double speed. -/
theorem exists_homotopy_trans {S N : Set M} {u v w : ∀ x : M, TangentSpace I x}
    (h : ∃ F : ℝ → ∀ x : M, TangentSpace I x,
      ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle I M)) (Icc 0 1 ×ˢ S) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N, F t x ≠ 0) ∧ ∀ x ∈ S, F 0 x = u x ∧ F 1 x = v x)
    (h' : ∃ F : ℝ → ∀ x : M, TangentSpace I x,
      ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle I M)) (Icc 0 1 ×ˢ S) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N, F t x ≠ 0) ∧ ∀ x ∈ S, F 0 x = v x ∧ F 1 x = w x) :
    ∃ F : ℝ → ∀ x : M, TangentSpace I x,
      ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle I M)) (Icc 0 1 ×ˢ S) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N, F t x ≠ 0) ∧ ∀ x ∈ S, F 0 x = u x ∧ F 1 x = w x := by
  obtain ⟨F, hF, hF', hF''⟩ := h
  obtain ⟨G, hG, hG', hG''⟩ := h'
  classical
  refine ⟨fun t => if t ≤ 1 / 2 then F (2 * t) else G (2 * t - 1), ?_, ?_, ?_⟩
  · have : (fun p : ℝ × M =>
          (⟨p.2, (if p.1 ≤ 1 / 2 then F (2 * p.1) else G (2 * p.1 - 1)) p.2⟩ :
            TangentBundle I M)) = fun p : ℝ × M => if p.1 ≤ 1 / 2 then
          (⟨p.2, F (2 * p.1) p.2⟩ : TangentBundle I M) else ⟨p.2, G (2 * p.1 - 1) p.2⟩ := by
      funext p; split_ifs <;> rfl
    rw [this]
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro ⟨t, y⟩ ⟨⟨-, hy⟩, ht⟩
      have ht' : t = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const ht
      subst ht'
      have h1 := (hF'' y hy).2
      have h2 := (hG'' y hy).1
      norm_num
      rw [h1, h2]
    · refine hF.comp (f := fun p : ℝ × M => (2 * p.1, p.2)) (by fun_prop) ?_
      rintro ⟨t, y⟩ ⟨⟨ht, hy⟩, ht'⟩
      rw [closure_le_eq (f := fun p : ℝ × M => p.1) (g := fun _ => (1 / 2 : ℝ))
        continuous_fst continuous_const] at ht'
      have ht'' : t ≤ 1 / 2 := ht'
      exact ⟨⟨by linarith [ht.1], by linarith⟩, hy⟩
    · refine hG.comp (f := fun p : ℝ × M => (2 * p.1 - 1, p.2)) (by fun_prop) ?_
      rintro ⟨t, y⟩ ⟨⟨ht, hy⟩, ht'⟩
      have ht'' : 1 / 2 ≤ t :=
        closure_lt_subset_le (f := fun _ : ℝ × M => (1 / 2 : ℝ)) (g := fun p => p.1)
          continuous_const continuous_fst (by simpa only [not_le] using ht')
      exact ⟨⟨by linarith, by linarith [ht.2]⟩, hy⟩
  · intro t ht y hy
    by_cases h2 : t ≤ 1 / 2
    · simp only [h2, if_true]
      exact hF' (2 * t) ⟨by linarith [ht.1], by linarith⟩ y hy
    · simp only [h2, if_false]
      exact hG' (2 * t - 1) ⟨by linarith [not_le.1 h2], by linarith [ht.2]⟩ y hy
  · intro y hy
    refine ⟨?_, ?_⟩
    · have := (hF'' y hy).1
      norm_num
      exact this
    · have := (hG'' y hy).2
      norm_num
      exact this

end Published2.VectorField
