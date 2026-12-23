/-
The plat data that close every string straight behind it.
-/
import Canon.Lemmas.Kontsevich.Closing.InsertFamily
import Canon.Lemmas.Kontsevich.Plat.DatumMoves

/-!
# Returning edges behind the strings

The simplest plat data that carry a string picture with real ends `p`: the pair of the string `i`
consists of `p i` and the point behind it at the imaginary distance `S`, and nothing moves.

* `Kontsevich.Closing.behindFamily`: the data.
* `Kontsevich.Closing.isCarrier_behindFamily`: they carry the string picture at the scale `1`.
-/

open Set

noncomputable section

namespace Kontsevich

namespace Closing

open Plat StrandChord.Plat

variable {m : ℕ}

/-- The points of the strings and the points behind them. -/
def behindPlace (p : Fin m → ℂ) (S : ℝ) (j : Fin (2 * m)) : ℂ :=
  if isUp j then p (slot j) else p (slot j) + S * Complex.I

/-- The plat data whose returning edges stand still behind the strings. -/
def behindFamily (p : Fin m → ℂ) (S : ℝ) : DatumFamily m where
  x := fun j _ => behindPlace p S j
  H := fun s _ => 2 + (s : ℕ)
  Z := fun j _ _ => behindPlace p S j
  τ := 1

/-- The real part of a point behind a string is that of the string. -/
theorem re_behindPlace (p : Fin m → ℂ) (S : ℝ) (j : Fin (2 * m)) :
    (behindPlace p S j).re = (p (slot j)).re := by
  unfold behindPlace
  split_ifs <;> simp

/-- The real part of a point of a leg is that of the string. -/
theorem re_legPos_behindPlace (p : Fin m → ℂ) (S : ℝ) (j : Fin (2 * m)) (s : ℝ) :
    (legPos (behindPlace p S) j s).re = (p (slot j)).re := by
  have h := map_legPos Complex.reLm (behindPlace p S) j s
  rw [Complex.reLm_coe] at h
  rw [h, re_behindPlace, re_behindPlace, slot_partner]
  ring

/-- The points and the points behind them are distinct. -/
theorem behindPlace_injective {p : Fin m → ℂ} (hp : Function.Injective fun i => (p i).re) {S : ℝ}
    (hS : S ≠ 0) : Function.Injective (behindPlace p S) := by
  intro a b hab
  have hs : slot a = slot b := hp (by simpa [re_behindPlace] using congrArg Complex.re hab)
  rcases eq_or_eq_partner_of_slot_eq hs with h | h
  · exact h
  · exfalso
    subst h
    rcases Nat.mod_two_eq_zero_or_one b.val with hb | hb
    · rw [← even_slot hb, partner_even] at hab
      simp [behindPlace, hS] at hab
    · rw [← odd_slot hb, partner_odd] at hab
      simp [behindPlace, hS] at hab

/-- **The data behind the strings carry the string picture.** -/
theorem isCarrier_behindFamily {p : Fin m → ℂ} (hp : Function.Injective fun i => (p i).re)
    (him : ∀ i, (p i).im = 0) {B S : ℝ} (hS : 0 < S) (hBS : B < S) (Λ : Set ℝ) :
    IsCarrier (behindFamily p S) 1 p B (fun _ => 1) Λ where
  plat u _ :=
    { two_le_H := fun s => le_add_of_nonneg_right (Nat.cast_nonneg _)
      smooth := fun j => contDiff_const
      bot := fun j t _ => rfl
      top := fun j t _ => rfl
      injective := fun t => behindPlace_injective hp hS.ne'
      parity := fun j => rfl
      cap_ne := fun a b hab t _ _ _ h => hab <| hp <| by
        have := congrArg Complex.re h
        simpa [DatumFamily.datum, behindFamily, re_legPos_behindPlace] using this }
  perm := rfl
  smooth_x _ := contDiffOn_const
  smooth_H _ := contDiffOn_const
  smooth_Z _ := contDiffOn_const
  smooth_δ := contDiffOn_const
  δ_pos _ _ := one_pos
  inner u _ i t _ := by simp [behindFamily, behindPlace]
  outer u _ i t _ := by
    refine lt_of_lt_of_le (by simpa using hBS) ?_
    calc S = |(behindPlace p S (odd i)).im| := by
          simp [behindPlace, him, abs_of_pos hS]
      _ ≤ ‖behindPlace p S (odd i)‖ := Complex.abs_im_le_norm _

end Closing

end Kontsevich

end
