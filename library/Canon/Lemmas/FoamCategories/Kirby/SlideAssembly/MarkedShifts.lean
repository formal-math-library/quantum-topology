/-
The shifts of the stations of a component marked at the band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandStations

/-!
# Shifts at a mark at the band

A component that is marked at the level of the band has, in the band sum, its mark below or above
the band, and on its way an annulus is seen from either place.  The shift of the component then
goes with the side of the state, and the shift beside the word is that of the other components
alone.

## Main results

* `FoamCat.BandFrame.markedShift_eq`: **the shifts of such a station** are the sides of those of
  the band sum.
* `FoamCat.BandFrame.markedFine_zero`: they vanish inside the band and the blocks.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

namespace BandFrame

variable {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ e, J = some e → M.point e = (j₀, posZ))

/-- A marking of the band sum that differs from the pushed one at `c` alone, where its mark lies
below or above the band. -/
abbrev IsMarkedBeside (c : Fin r) (N : TangleMarking T') (above : Bool) : Prop :=
  (∀ e, e ≠ c → N.point e = (F.pushedMarking M hi hJ).point e) ∧
    (N.point c).1 = blockBottom (pushOffStrands i J side flip) T.layers j₀ +
      bif above then 2 else 0

/-- The shift beside the word on a side: that of the other components. -/
abbrev markedGap (τ : Fin r → ℤ) (c : Fin r) (above : Bool) : ℤ :=
  F.stationGap M hi hJ (Function.update τ c 0) above

/-- The tuple of the diagram on a side: the shift beside the word is off `i`. -/
abbrev markedTuple (τ : Fin r → ℤ) (c : Fin r) (above : Bool) : Fin r → ℤ :=
  Function.update τ i (τ i + F.markedGap M hi hJ τ c above)

/-- The shifts of the diagram at such a station. -/
abbrev markedShift (τ : Fin r → ℤ) (c : Fin r) (above : Bool) (δ : ℤ) : ℕ → ℤ :=
  M.levelShift fun e => -(F.markedTuple M hi hJ τ c above) e + if e = c then δ else 0

/-- The shifts of the band sum at such a station, seen from the marking `N`. -/
abbrev markedFine (_ : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
    (N : TangleMarking T') (τ : Fin r → ℤ) (c : Fin r) (δ : ℤ) : ℕ → ℤ :=
  N.levelShift fun e => -τ e + if e = c then δ else 0

variable {c : Fin r} {N : TangleMarking T'} {above : Bool} {τ : Fin r → ℤ} {δ : ℤ}

omit F M hi hJ in
/-- The shifts at a level split off the mark of one component. -/
theorem levelShift_split {U : FramedTangle r u v} (N : TangleMarking U) (τ : Fin r → ℤ)
    (c : Fin r) (δ : ℤ) (x : ℕ) :
    N.levelShift (fun e => -τ e + if e = c then δ else 0) x =
      N.levelShift (fun e => -(Function.update τ c 0) e) x +
        if (N.point c).1 = x then -τ c + δ else 0 := by
  rw [← N.levelShift_add]
  simp only [TangleMarking.levelShift]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e = c
  · subst he
    simp
  · simp [he]

/-- The shifts of a station seen from `N`: those of the other components and the shift of `c` on
the side of its mark. -/
theorem markedFine_apply (hN : F.IsMarkedBeside M hi hJ c N above) (x : ℕ) :
    F.markedFine N τ c δ x =
      (F.pushedMarking M hi hJ).levelShift (fun e => -(Function.update τ c 0) e) x +
        if blockBottom (pushOffStrands i J side flip) T.layers j₀ +
          (bif above then 2 else 0) = x then -τ c + δ else 0 := by
  rw [markedFine, levelShift_split, hN.2]
  congr 1
  simp only [TangleMarking.levelShift]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e = c
  · subst he
    simp
  · rw [hN.1 e he]

/-- **The shifts of such a station** are the sides of those of the band sum, the mark of `c` on the
side of the state. -/
theorem markedShift_eq (hc₁ : (M.point c).1 = j₀) (hN : F.IsMarkedBeside M hi hJ c N above) :
    F.markedShift M hi hJ τ c above δ =
        sideShift (pushOffStrands i J side flip) T.layers j₀ above (F.markedFine N τ c δ) ∧
      F.markedGap M hi hJ τ c above =
        sideGap (pushOffStrands i J side flip) T.layers j₀ above (F.markedFine N τ c δ) := by
  have eg : F.markedGap M hi hJ τ c above =
      sideGap (pushOffStrands i J side flip) T.layers j₀ above (F.markedFine N τ c δ) := by
    simp only [markedGap, stationGap, sideGap]
    cases above <;> simp [F.markedFine_apply M hi hJ hN]
  refine ⟨funext fun l => ?_, eg⟩
  have e : F.markedShift M hi hJ τ c above δ l =
      M.levelShift (fun e => -(Function.update τ c 0) e) l +
        (if j₀ = l then -τ c + δ else 0) -
        if l = j₀ then F.markedGap M hi hJ τ c above else 0 := by
    simp only [markedShift, markedTuple]
    rw [levelShift_update M hi, levelShift_split, hc₁]
  rw [e]
  have hlt := (levelWord_name_inner T F.w_at F.w_eq).2
  rcases Nat.lt_trichotomy l j₀ with g | g | g
  · have := blockBottom_lt (isDoubling_pushOffStrands i J side flip) T.layers g hlt.le
    simp only [sideShift, g, if_true, g.ne, g.ne', if_false, sub_zero, add_zero]
    rw [F.markedFine_apply M hi hJ hN, if_neg (by cases above <;> simp <;> omega), add_zero]
    exact (F.levelShift_pushedMarking_lower M hi hJ _ g).symm
  · subst g
    have hc := F.levelShift_pushedMarking_cut M hi hJ fun e => -(Function.update τ c 0) e
    simp only [sideShift, lt_irrefl, if_false, if_true, markedGap, stationGap, sideGap]
    cases above <;> simp [F.markedFine_apply M hi hJ hN] <;> linarith
  · have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers g.le
    simp only [sideShift, g, if_true, g.not_gt, g.ne, g.ne', if_false, sub_zero, add_zero]
    rw [F.markedFine_apply M hi hJ hN, F.levelShift_pushedMarking_upper M hi hJ _ g, if_neg,
      add_zero]
    by_cases gT : l ≤ T.layers.length
    · have := blockBottom_lt (isDoubling_pushOffStrands i J side flip) T.layers g gT
      cases above <;> simp <;> omega
    · have := blockBottom_lt (isDoubling_pushOffStrands i J side flip) T.layers hlt le_rfl
      rw [show blockBottom (pushOffStrands i J side flip) T.layers l =
        blockBottom (pushOffStrands i J side flip) T.layers T.layers.length by
          simp [blockBottom, List.take_of_length_le (show T.layers.length ≤ l by omega)]]
      cases above <;> simp <;> omega

/-- They vanish inside the band and the blocks. -/
theorem markedFine_zero (hN : F.IsMarkedBeside M hi hJ c N above) :
    F.markedFine N τ c δ (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) = 0 ∧
      ∀ l L, T.layers[l]? = some L → ∀ x, 0 < x →
        x < (laneBlock (pushOffStrands i J side flip) L).length →
        F.markedFine N τ c δ
          (pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 l + x) = 0 := by
  obtain ⟨hB, hin⟩ := F.stationFine_zero M hi hJ (τ := Function.update τ c 0) (c := c) 0
  simp only [stationFine, ite_self, add_zero] at hB hin
  refine ⟨?_, fun l L hL x hx₀ hx => ?_⟩
  · rw [F.markedFine_apply M hi hJ hN, hB, if_neg (by cases above <;> simp), add_zero]
  · rw [F.markedFine_apply M hi hJ hN, hin l L hL x hx₀ hx, zero_add, if_neg]
    intro e
    have hb := blockBottom_succ (D := pushOffStrands i J side flip) hL
    rcases Nat.lt_or_ge l j₀ with g | g
    · have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers (show l + 1 ≤ j₀ from g)
      simp only [pushedBottom, g, if_true] at e
      cases above <;> simp at e <;> omega
    · have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers g
      simp only [pushedBottom, g.not_gt, if_false] at e
      cases above <;> simp at e <;> omega

/-- Two shifts at the mark differ at the mark alone. -/
theorem markedFine_congr (hN : F.IsMarkedBeside M hi hJ c N above) {δ' : ℤ} {x : ℕ}
    (h : δ = δ' ∨ blockBottom (pushOffStrands i J side flip) T.layers j₀ +
      (bif above then 2 else 0) ≠ x) :
    F.markedFine N τ c δ x = F.markedFine N τ c δ' x := by
  rw [F.markedFine_apply M hi hJ hN, F.markedFine_apply M hi hJ hN]
  rcases h with rfl | h
  · rfl
  · simp [h]

/-- Markings on the two sides have the same shifts off the band. -/
theorem markedFine_side {N' : TangleMarking T'} {above' : Bool}
    (hN : F.IsMarkedBeside M hi hJ c N above) (hN' : F.IsMarkedBeside M hi hJ c N' above')
    {x : ℕ} (hx : x < blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
      blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2 < x) :
    F.markedFine N τ c δ x = F.markedFine N' τ c δ x := by
  rw [F.markedFine_apply M hi hJ hN, F.markedFine_apply M hi hJ hN']
  cases above <;> cases above' <;> simp only [cond_false, cond_true] <;>
    (split_ifs <;> first | rfl | omega)

end BandFrame

end FoamCat

end
