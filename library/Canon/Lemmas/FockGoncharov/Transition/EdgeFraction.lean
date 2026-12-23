/-
The edge functions of four flags in terms of their frames.
-/
import Canon.Lemmas.FockGoncharov.Transition.PositiveMinors

/-!
# Edge functions and frames

The edge function of four flags is a quotient of minors of matrices that represent them.  So it
does not change when the two triangles of the edge are exchanged.

## Main results

* `FockGoncharov.frameEdgeFraction_eq_edgeCoordinate`
* `FockGoncharov.edgeCoordinate_exchange`
-/

open Matrix
open scoped MatrixGroups

namespace FockGoncharov

variable {K : Type*} [Field K] {m : ℕ}

/-- The edge function of four flags is the edge fraction of their frames. -/
theorem frameEdgeFraction_eq_edgeCoordinate (g : Fin 4 → GL (Fin m) K) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a + b = m) :
    frameEdgeFraction (g 0 : Matrix (Fin m) (Fin m) K) (g 1) (g 2) (g 3) a b =
      edgeCoordinate (fun i => (g i : Flag K m)) a := by
  obtain rfl : b = m - a := by omega
  rw [edgeCoordinate_mk, HigherTeichmuller.edgeXRatio, wedgeMinor_four _ _ (by simp; omega),
    wedgeMinor_four _ _ (by simp; omega), wedgeMinor_four _ _ (by simp; omega),
    wedgeMinor_four _ _ (by simp; omega)]
  simp [frameEdgeFraction, frameMinor, prefixCols_succ]

/-- The edge fraction read from the other side. -/
theorem frameEdgeFraction_comm (U X W V : Matrix (Fin m) (Fin m) K) {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (h : a + b = m) :
    frameEdgeFraction W V U X b a = frameEdgeFraction U X W V a b := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 ha)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hb)
  have key : ∀ (A B C : Matrix (Fin m) (Fin m) K) (x y z : ℕ), x + y + z = m →
      frameMinor ![B, C, A] y z x = (-1) ^ (x * (y + z)) * frameMinor ![A, B, C] x y z :=
    fun A B C x y z hs => by
      rw [← frameMinor_rotateFrames ![A, B, C] hs]
      congr 1
      funext i
      fin_cases i <;> rfl
  have k1 := key U X W a 1 (b + 1) (by omega)
  have k2 := key U X W (a + 1) 1 b (by omega)
  have k3 := key U W V (a + 1) b 1 (by omega)
  have k4 := key U W V a (b + 1) 1 (by omega)
  have k1' := key X W U 1 (b + 1) a (by omega)
  have k2' := key X W U 1 b (a + 1) (by omega)
  simp only [frameEdgeFraction, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [k1', k2', k1, k2]
  rw [show frameMinor ![W, V, U] (b + 1) 1 a = (-1) ^ (a * (b + 1 + 1)) *
      frameMinor ![U, W, V] a (b + 1) 1 from k4,
    show frameMinor ![W, V, U] b 1 (a + 1) = (-1) ^ ((a + 1) * (b + 1)) *
      frameMinor ![U, W, V] (a + 1) b 1 from k3]
  have hs : ∀ n : ℕ, ((-1 : K) ^ n) ≠ 0 := fun n => pow_ne_zero _ (by norm_num)
  field_simp
  ring_nf

/-- The edge function read with the two triangles exchanged. -/
theorem edgeCoordinate_exchange (U X W V : Flag K m) {a : ℕ} (ha : 0 < a) (ham : a < m) :
    edgeCoordinate ![W, V, U, X] (m - a) = edgeCoordinate ![U, X, W, V] a := by
  choose g hg using fun i => QuotientGroup.mk_surjective (![U, X, W, V] i : Flag K m)
  have e₁ : (fun i => ((g i : GL (Fin m) K) : Flag K m)) = ![U, X, W, V] := funext hg
  have e₂ : (fun i => ((![g 2, g 3, g 0, g 1] i : GL (Fin m) K) : Flag K m)) = ![W, V, U, X] := by
    funext i
    fin_cases i <;> simp [hg]
  rw [← e₁, ← e₂,
    ← frameEdgeFraction_eq_edgeCoordinate g (a := a) (b := m - a) ha (by omega) (by omega),
    ← frameEdgeFraction_eq_edgeCoordinate _ (a := m - a) (b := a) (by omega) ha (by omega)]
  exact frameEdgeFraction_comm _ _ _ _ ha (by omega) (by omega)

end FockGoncharov
