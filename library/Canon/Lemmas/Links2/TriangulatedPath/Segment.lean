/-
Segments of the ideal triangle between two of its sides.
-/
import Canon.Lemmas.QuantumTrace.SLn.Tighten.FacePaths

/-!
# Segments between two sides of the ideal triangle

* `Surface.trianglePath_pos`: a segment between points of two different sides runs inside the ideal
  triangle.
-/

open unitInterval

namespace Surface

/-- A segment between points of two different sides runs inside the ideal triangle. -/
theorem trianglePath_pos {x y : idealTriangle} {a b : Fin 3} (hx : (x : Fin 3 → ℝ) (a + 2) = 0)
    (hy : (y : Fin 3 → ℝ) (b + 2) = 0) (hab : a ≠ b) {t : I} (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1)
    (k : Fin 3) : 0 < (trianglePath x y t : Fin 3 → ℝ) k := by
  have hxk : 0 ≤ (x : Fin 3 → ℝ) k := (mem_idealTriangle_iff.1 x.2).1 k
  have hyk : 0 ≤ (y : Fin 3 → ℝ) k := (mem_idealTriangle_iff.1 y.2).1 k
  have h1' : 0 < 1 - (t : ℝ) := by linarith
  have key : (trianglePath x y t : Fin 3 → ℝ) k =
      (1 - (t : ℝ)) * (x : Fin 3 → ℝ) k + (t : ℝ) * (y : Fin 3 → ℝ) k := rfl
  rw [key]
  rcases hxk.lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos h1' h) (mul_nonneg h0.le hyk)
  rcases hyk.lt_or_eq with h' | h'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h1'.le hxk) (mul_pos h0 h')
  have hk : k + 1 + 2 = k := by rw [add_assoc]; exact add_zero k
  exact absurd ((side_unique x.2 hx (k := k + 1) (by rw [hk, ← h])).trans
    (side_unique y.2 (j := k + 1) (by rw [hk, ← h']) hy)) hab

end Surface
