/-
Fundamental systems are the bases of the solutions.
-/
import Canon.Lemmas.KnotResurgence.CasoratianBasis

/-!
# Fundamental systems are bases of the solutions

Where neither outer coefficient of a q-difference equation vanishes on `q^ℤ`, a fundamental system
is the same as a basis of the solutions.

## Main results

* `QDifference.isFundamentalSystem_iff_existsUnique`
* `QDifference.isFundamentalSystem_iff_exists_det_ne_zero`
-/

namespace QDifference

open scoped LaurentPolynomial

/-- **Fundamental systems are the bases of the solutions**, for an equation whose outer coefficients
vanish nowhere on `q^ℤ`. -/
theorem isFundamentalSystem_iff_existsUnique {r : ℕ} {a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]} {U : Set ℂ}
    {f : Fin r → ℂ → ℤ → ℂ} (h₀ : a 0 ≠ 0 ∧ a (Fin.last r) ≠ 0)
    (ha : ∀ (q : ℂˣ) (n : ℤ), (q : ℂ) ∈ U →
      coefficientAt q (q ^ n) (a 0) ≠ 0 ∧ coefficientAt q (q ^ n) (a (Fin.last r)) ≠ 0) :
    IsFundamentalSystem a U f ↔ ∀ q : ℂˣ, (q : ℂ) ∈ U → (∀ j, IsSolution a q (f j q)) ∧
      ∀ y, IsSolution a q y → ∃! c : Fin r → ℂ, ∀ m, y m = ∑ j, c j * f j q m := by
  refine ⟨fun h q hq => ⟨(h.2 q hq).1, fun y hy => h.existsUnique_combination hq
    (fun n => ha q n hq) hy⟩, fun h => ⟨h₀, fun q hq => ⟨(h q hq).1, ?_, fun y hy m => ?_⟩⟩⟩
  · refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    obtain ⟨d, -, hd⟩ := (h q hq).2 0 fun m => by simp
    refine congrFun ((hd c fun m => ?_).trans (hd 0 fun m => by simp).symm)
    simpa using (congrFun hc m).symm
  · obtain ⟨c, hc, -⟩ := (h q hq).2 y hy
    exact ⟨c, fun i => hc _⟩

/-- **Fundamental systems by their matrices**: for an equation whose outer coefficients vanish
nowhere on `q^ℤ`, solutions are a fundamental system exactly when the matrix of their values at
`m, …, m + r - 1` is invertible for some `m`. -/
theorem isFundamentalSystem_iff_exists_det_ne_zero {r : ℕ} {a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]}
    {U : Set ℂ} {f : Fin r → ℂ → ℤ → ℂ} (h₀ : a 0 ≠ 0 ∧ a (Fin.last r) ≠ 0)
    (ha : ∀ (q : ℂˣ) (n : ℤ), (q : ℂ) ∈ U →
      coefficientAt q (q ^ n) (a 0) ≠ 0 ∧ coefficientAt q (q ^ n) (a (Fin.last r)) ≠ 0) :
    IsFundamentalSystem a U f ↔ ∀ q : ℂˣ, (q : ℂ) ∈ U → (∀ j, IsSolution a q (f j q)) ∧
      ∃ m : ℤ, (Matrix.of fun i j : Fin r => f j q (m + i)).det ≠ 0 := by
  refine ⟨fun h q hq => ⟨(h.2 q hq).1, 0, h.casoratian_ne_zero hq (fun n => ha q n hq) 0⟩,
    fun h => ⟨h₀, fun q hq => ⟨(h q hq).1, clauses_of_casoratian_ne_zero fun n => ?_⟩⟩⟩
  obtain ⟨hf, m, hm⟩ := h q hq
  exact casoratian_ne_zero_of_casoratian_ne_zero hf (min_le_left m n) (le_max_left m n)
    (fun n _ _ => ha q n hq) hm (min_le_right m n) (le_max_right m n)

end QDifference
