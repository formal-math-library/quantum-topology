import Canon.Lemmas.FockGoncharov.Atlas.EdgeClass

/-!
# The part of an edge function that one face contributes

An edge function is, up to a sign that depends only on the number of vectors, the product of a
ratio of minors from each of its two faces.  So when a third flag is replaced it changes by the
quotient of the two ratios of that face, whatever the other face is.

## Main definition

* `GarsideBaxter.DonaldsonThomas.sideFactor`: the ratio of minors of a face at one of its sides.

## Main statements

* `GarsideBaxter.DonaldsonThomas.edgeCoordinate_eq_mul_sideFactor`: the two ratios of an edge.
* `GarsideBaxter.DonaldsonThomas.sideFactor_ne_zero`: no zero for generic frames.
-/

open Matrix FockGoncharov
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {K : Type*} [Field K] {m : ℕ}

/-- The ratio `Δ_{a, b - 1, 1} / Δ_{a - 1, b, 1}` of three frames at the vertex `(a, b, 0)` of the
side from the first to the second. -/
def sideFactor (X Z T : Matrix (Fin m) (Fin m) K) (a : ℕ) : K :=
  frameMinor ![X, Z, T] a (m - a - 1) 1 / frameMinor ![X, Z, T] (a - 1) (m - a) 1

/-- Reading the minor of the other face from its own first corner changes it by a sign. -/
theorem rowsDet_middle_eq (X Y Z : Matrix (Fin m) (Fin m) K) {a b : ℕ} (h : a + b + 1 = m) :
    rowsDet (prefixCols X a ++ ([colVec Y 0] ++ prefixCols Z b)) =
      (-1) ^ (b * (a + 1)) * frameMinor ![Z, X, Y] b a 1 := by
  have h1 := rowsDet_append_comm [] (prefixCols X a ++ [colVec Y 0]) (prefixCols Z b) []
    (by simp; omega)
  simp only [List.nil_append, List.append_nil, List.length_append, length_prefixCols,
    List.length_singleton, List.append_assoc] at h1
  rw [h1, mul_comm b, frameMinor]
  simp [prefixCols]

/-- **An edge function is made of a ratio from each of its faces.** -/
theorem edgeCoordinate_eq_mul_sideFactor (X Y Z T : GL (Fin m) K) {a : ℕ} (ha : 0 < a)
    (ham : a < m) :
    edgeCoordinate ![(X : Flag K m), Y, Z, T] a =
      (-1) ^ (m + 1) * (sideFactor X.1 Z.1 T.1 a * sideFactor Z.1 X.1 Y.1 (m - a)) := by
  have key : edgeCoordinate ![(X : Flag K m), Y, Z, T] a =
      frameEdgeRatio ![X.1, Z.1, T.1] Y a := by
    refine (congrArg (edgeCoordinate · a) ?_).trans
      ((edgeCoordinate_eq_frameEdgeRatio ![X, Z, T] Y ha ham).trans ?_)
    · funext i
      fin_cases i <;> rfl
    · congr 1
      funext i
      fin_cases i <;> rfl
  obtain ⟨n, rfl⟩ : ∃ n, m = a + n + 1 := ⟨m - a - 1, by omega⟩
  have e1 : a + n + 1 - a = n + 1 := by omega
  have e2 : a + n + 1 - (n + 1) = a := by omega
  have hsign : ((-1 : K) ^ ((n + 1) * (a - 1 + 1))) =
      (-1) ^ (a + n + 1 + 1) * (-1) ^ (n * (a + 1)) := by
    rw [← pow_add, show a - 1 + 1 = a by omega,
      show a + n + 1 + 1 + n * (a + 1) = (n + 1) * a + 2 * (n + 1) by ring, pow_add,
      (even_two_mul (n + 1)).neg_one_pow, mul_one]
  simp only [key, frameEdgeRatio, sideFactor, cons_val_zero, cons_val_one, e1, e2,
    Nat.add_sub_cancel, rowsDet_middle_eq _ _ _ (show a + n + 1 = a + n + 1 from rfl),
    rowsDet_middle_eq _ _ _ (show a - 1 + (n + 1) + 1 = a + n + 1 by omega), hsign]
  set u : K := (-1) ^ (n * (a + 1))
  have hu : u ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- Generic frames have no zero ratio. -/
theorem sideFactor_ne_zero {g : Fin 3 → Matrix (Fin m) (Fin m) K} (hg : IsGenericFrames g)
    {a : ℕ} (ha : 0 < a) (ham : a < m) : sideFactor (g 0) (g 1) (g 2) a ≠ 0 := by
  have e : (![g 0, g 1, g 2] : Fin 3 → Matrix (Fin m) (Fin m) K) = g := by
    funext i
    fin_cases i <;> rfl
  rw [sideFactor, e]
  exact div_ne_zero (hg _ _ _ (by omega)) (hg _ _ _ (by omega))

end GarsideBaxter.DonaldsonThomas
