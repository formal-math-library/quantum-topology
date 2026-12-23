/-
The moves of Heegaard diagrams do not depend on the base points of the circles.
-/
import Canon.Published3.Kuperberg.HeegaardMove

/-!
# The moves of crossing codes and the base points

A crossing code lists the crossings on every circle from a base point on.  The moves of Heegaard
diagrams are the same for all base points.

## Main results

* `Published3.CrossingCode.IsTurned`: the same circles with other base points.
* `Published3.CrossingCode.isBigon_of_isTurned`, `Published3.CrossingCode.isSlide_of_isTurned`: the
  isotopy that creates a bigon and the slide do not depend on the base points.
-/

namespace Published3.CrossingCode

variable {m n : ℕ} {X Y : Type*}

/-- The two codes are those of the same circles with other base points. -/
def IsTurned (C C' : CrossingCode m n X) : Prop :=
  (∀ i, (C.lower i).IsRotated (C'.lower i)) ∧ (∀ j, (C.upper j).IsRotated (C'.upper j)) ∧
    C'.sign = C.sign

theorem IsTurned.swap {C C' : CrossingCode m n X} (h : IsTurned C C') : IsTurned C.swap C'.swap :=
  ⟨h.2.1, h.1, h.2.2⟩

/-- An insertion does not depend on the base points. -/
theorem isInsertion_of_isRotated {e : X → Y} {w : List Y} {i : Fin m} {L M : Fin m → List X}
    {L' M' : Fin m → List Y} (h : IsInsertion e w i L L') (hL : ∀ k, (L k).IsRotated (M k))
    (hL' : ∀ k, (L' k).IsRotated (M' k)) : IsInsertion e w i M M' := by
  obtain ⟨⟨l, hl, hi⟩, hk⟩ := h
  exact ⟨⟨l, (hL i).symm.trans hl, (hL' i).symm.trans hi⟩,
    fun k hki => (hL' k).symm.trans ((hk k hki).trans ((hL k).map e))⟩

/-- **The isotopy does not depend on the base points.** -/
theorem isBigon_of_isTurned {C C' : CrossingCode m n X} {D D' : CrossingCode m n Y}
    (h : C.IsBigon D) (hC : IsTurned C C') (hD : IsTurned D D') : C'.IsBigon D' := by
  obtain ⟨e, p, q, i, j, h1, h2, h3, h4⟩ := h
  refine ⟨e, p, q, i, j, isInsertion_of_isRotated h1 hC.1 hD.1,
    h2.imp (isInsertion_of_isRotated · hC.2.1 hD.2.1) (isInsertion_of_isRotated · hC.2.1 hD.2.1),
    fun x => ?_, ?_⟩
  · rw [hC.2.2, hD.2.2, h3]
  · rw [hD.2.2, h4]

/-- A slide of lower circles does not depend on the base points. -/
theorem isLowerSlide_of_isTurned [DecidableEq X] {C C' : CrossingCode m n X}
    {D D' : CrossingCode m n Y} (h : C.IsLowerSlide D) (hC : IsTurned C C') (hD : IsTurned D D') :
    C'.IsLowerSlide D' := by
  obtain ⟨e, c, i, j, s, t, l, hij, hl, h1, h2, h3, h4⟩ := h
  refine ⟨e, c, i, j, s, t, l, hij, (hC.1 j).symm.trans hl, isInsertion_of_isRotated h1 hC.1 hD.1,
    fun k => ?_, fun x => ?_, fun x hx => ?_⟩
  · refine (hD.2.1 k).symm.trans ((h2 k).trans ?_)
    simp only [hC.2.2, ← (hC.1 j).mem_iff]
    obtain ⟨r, hr⟩ := hC.2.1 k
    rw [← hr, List.rotate_eq_drop_append_take_mod, List.flatMap_append]
    nth_rw 1 [← List.take_append_drop (r % (C.upper k).length) (C.upper k)]
    rw [List.flatMap_append]
    exact List.isRotated_append
  · rw [hC.2.2, hD.2.2, h3]
  · rw [hC.2.2, hD.2.2, h4 x ((hC.1 j).mem_iff.2 hx)]

/-- **The slide does not depend on the base points.** -/
theorem isSlide_of_isTurned [DecidableEq X] {C C' : CrossingCode m n X} {D D' : CrossingCode m n Y}
    (h : C.IsSlide D) (hC : IsTurned C C') (hD : IsTurned D D') : C'.IsSlide D' :=
  h.imp (isLowerSlide_of_isTurned · hC hD) (isLowerSlide_of_isTurned · hC.swap hD.swap)

end Published3.CrossingCode
