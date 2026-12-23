/-
The words of a frame are the simplices of the interval complex.
-/
import Canon.Lemmas.GarsideBaxter.Retraction.Rank
import Canon.Published3.Garside.IntervalWord

/-!
# Words of a frame and the interval complex

The retraction of the interval complex onto the dual Salvetti complex is computed with words for the
length and the top of a frame. They are the official simplices of the interval complex, with the
official faces and the official rotation.

## Main results

* `Published3.Links.IntervalWords.isWord_iff`, `Published3.Links.IntervalWords.isFull_iff`: the
  simplices, and those that are factorisations of the top.
* `Published3.Links.IntervalWords.turn_eq`: the rotation.
* `Published3.Links.IntervalWords.face_iff`: the faces.
-/

namespace Published3.Links.IntervalWords

open GarsideBaxter.Retraction

variable {W : Type*} [Group W] (F : Frame W) {l l' : List W}

/-- **The words of a frame are the simplices of the interval complex** of its top. -/
theorem isWord_iff : F.IsWord l ↔ IsIntervalWord F.len F.w l :=
  ⟨fun h => ⟨h.1, fun _ hx => h.le_w hx, h.2.2, h.2.1⟩,
    fun h => ⟨h.ne_one, h.isLengthAdditive, h.prod_prefixLE⟩⟩

/-- **The full words are the simplices of the interval complex with the top as product.** -/
theorem isFull_iff : F.IsFull l ↔ IsIntervalWord F.len F.w l ∧ l.prod = F.w :=
  and_congr_left fun _ => isWord_iff F

/-- **The turn of a word is the rotation** of a factorisation of the top. -/
theorem turn_eq : F.turn l = rotateFactorization F.w l := by
  cases l with
  | nil => rfl
  | cons x l => rw [Frame.turn, rotateFactorization, Frame.shift_apply]

/-- **The faces of a word are those of the bar construction** of the group acting on itself: what
such a face drops on the left is carried over to the element of the group. -/
theorem face_iff {d g : W} : Frame.Face l l' d ↔ IsBarFace (g, l) (g * d, l') := by
  constructor
  · rintro (_ | _ | _)
    · exact .first ..
    · rw [mul_one]
      exact .last ..
    · rw [mul_one]
      exact .inner ..
  · intro h
    generalize hs : (g, l) = s at h
    generalize ht : (g * d, l') = t at h
    cases h <;> simp only [Prod.mk.injEq] at hs ht <;> obtain ⟨rfl, rfl⟩ := hs <;>
      obtain ⟨h, rfl⟩ := ht
    · obtain rfl := mul_left_cancel h
      exact .dropFirst
    · obtain rfl := mul_eq_left.1 h
      exact .merge
    · obtain rfl := mul_eq_left.1 h
      exact .dropLast

end Published3.Links.IntervalWords
