/-
Koszul signs in a commutative ring.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Order

/-!
# Signs in a commutative ring

The lasagna machine over a field writes the sign of an exponent `z : ℤ` as `(-1) ^ z`; over a
commutative ring it is `negOnePow k z`, the image of the unit `z.negOnePow`.

## Main results

* `KhovanovStudies.RingMachine.negOnePow_koszulExp_erase`: moving a symbol to the front.
* `KhovanovStudies.RingMachine.negOnePow_koszulExp_map`: renumbering changes the sign of sorting by
  the Koszul sign.
-/

open Lasagna Lasagna.GlTwo

noncomputable section

namespace KhovanovStudies.RingMachine

variable (k : Type) [CommRing k]

/-- The sign `(-1) ^ z` in `k`. -/
def negOnePow (z : ℤ) : k := ((z.negOnePow : ℤ) : k)

theorem negOnePow_zero : negOnePow k 0 = 1 := by simp [negOnePow]

theorem negOnePow_add (m n : ℤ) : negOnePow k (m + n) = negOnePow k m * negOnePow k n := by
  simp [negOnePow, Int.negOnePow_add]

theorem negOnePow_mul_self (n : ℤ) : negOnePow k n * negOnePow k n = 1 := by
  rw [negOnePow, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem negOnePow_congr {m n : ℤ} (z : ℤ) (h : m = n + 2 * z) :
    negOnePow k m = negOnePow k n := by
  rw [negOnePow, negOnePow, h, Int.negOnePow_add, Int.negOnePow_even _ (even_two_mul z), mul_one]

variable {k}

variable {ι ι' : Type} [DecidableEq ι] [DecidableEq ι']

/-- The signs of lists related by moving a symbol to the front. -/
theorem negOnePow_koszulExp_erase (d : ι → ℤ) (r : ι → ℕ) (hr : Function.Injective r) {m : ι}
    {l : List ι} (hl : l.Nodup) (hm : m ∈ l) :
    negOnePow k (koszulExp d r l) * negOnePow k (passExp d m l) =
      negOnePow k (lowExp d r m l.toFinset) * negOnePow k (koszulExp d r (l.erase m)) := by
  obtain ⟨z, hz⟩ := koszulExp_erase d r hr hl hm
  rw [← negOnePow_add, ← negOnePow_add]
  exact negOnePow_congr k (z + passExp d m l) (by rw [hz]; ring)

omit [DecidableEq ι] [DecidableEq ι'] in
/-- **Renumbering a list of all the symbols changes the sign of sorting it by the Koszul sign.** -/
theorem negOnePow_koszulExp_map [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι']
    (e : ι ≃ ι') (d : ι → ℤ × ℤ) {l : List ι} (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    negOnePow k (koszulExp (fun j => (d (e.symm j)).1) orderRank (l.map e)) =
      ((koszulSign e d : ℤ) : k) *
        negOnePow k (koszulExp (fun i => (d i).1) orderRank l) := by
  -- the identity holds over `ℚ`, and both sides are images of signs
  have h := neg_one_zpow_koszulExp_map (k := ℚ) e d hl hall
  have hcast : ∀ z : ℤ, ((z.negOnePow : ℤ) : ℚ) = (-1 : ℚ) ^ z := fun z =>
    Int.cast_negOnePow ℚ z
  rw [← hcast, ← hcast] at h
  have hZ : ((koszulExp (fun j => (d (e.symm j)).1) orderRank (l.map e)).negOnePow : ℤ) =
      (koszulSign e d : ℤ) * ((koszulExp (fun i => (d i).1) orderRank l).negOnePow : ℤ) := by
    exact_mod_cast h
  simp only [negOnePow, hZ, Int.cast_mul]

end KhovanovStudies.RingMachine

end
