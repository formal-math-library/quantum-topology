/-
The knots of plats of six strands and the official plat closure.
-/
import Canon.Bridge.Proofs.Braid.Pure
import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.SixPlatWord
import Canon.Lemmas.Checks.PlatPicture
import Canon.Lemmas.Links3.Proofs.Tangle.KnotWords
import Canon.Published3.Braid.PlatClosureOf

/-!
# Plats of six strands

A plat of six strands has three minima side by side below a braid and three maxima side by side
above it.  Its knots, for any directions of the strands, are the knots that are plat closures of the
braid.

## Main results

* `Published3.Links.SixPlat.isSixPlatOf_iff`
-/

namespace Published3.Links.SixPlat

open Canon Canon.SlicedTangle Canon.SlicedTangle.Generator Canon.UnorientedWord Diagram
  Diagram.Sliced SlicedCode
open scoped Manifold

/-! ### Slices with given positions -/

section Slices

variable {x : Slice Unit (NoCoupon Unit)} {s t : List (TangleEnd Unit)} {i j : ℕ}

/-- A slice with a minimum. -/
theorem exists_eq_cup (hp : IsPath s [x] t) (hx : x.forgetDirections = ⟨i, .cup, j⟩) :
    ∃ a l r, l.length = i ∧ r.length = j ∧ x = ⟨l, cup a, r⟩ ∧ s = l ++ r ∧
      t = l ++ ([a, a.flip] ++ r) := by
  obtain ⟨l, g, r⟩ := x
  obtain ⟨rfl, rfl⟩ : Slice.src ⟨l, g, r⟩ = s ∧ Slice.tgt ⟨l, g, r⟩ = t := hp
  cases g with
  | coupon box => exact box.elim
  | crossing a b o => simp [Slice.forgetDirections, Generator.forgetDirections] at hx
  | cap a => simp [Slice.forgetDirections, Generator.forgetDirections] at hx
  | cup a =>
    obtain ⟨hl, hr⟩ : l.length = i ∧ r.length = j := by
      simpa [Slice.forgetDirections, Generator.forgetDirections] using hx
    exact ⟨a, l, r, hl, hr, rfl, rfl, rfl⟩

/-- A slice with a maximum. -/
theorem exists_eq_cap (hp : IsPath s [x] t) (hx : x.forgetDirections = ⟨i, .cap, j⟩) :
    ∃ a l r, l.length = i ∧ r.length = j ∧ x = ⟨l, cap a, r⟩ ∧ s = l ++ ([a, a.flip] ++ r) ∧
      t = l ++ r := by
  obtain ⟨l, g, r⟩ := x
  obtain ⟨rfl, rfl⟩ : Slice.src ⟨l, g, r⟩ = s ∧ Slice.tgt ⟨l, g, r⟩ = t := hp
  cases g with
  | coupon box => exact box.elim
  | crossing a b o => simp [Slice.forgetDirections, Generator.forgetDirections] at hx
  | cup a => simp [Slice.forgetDirections, Generator.forgetDirections] at hx
  | cap a =>
    obtain ⟨hl, hr⟩ : l.length = i ∧ r.length = j := by
      simpa [Slice.forgetDirections, Generator.forgetDirections] using hx
    exact ⟨a, l, r, hl, hr, rfl, rfl, rfl⟩

/-- A slice with a crossing is the crossing of the ends in its place. -/
theorem eq_crossingAt {o : Bool} (hp : IsPath s [x] t)
    (hx : x.forgetDirections = ⟨i, .crossing o, j⟩) : [x] = crossingAt s i o ∧ t = swapAt s i := by
  obtain ⟨l, g, r⟩ := x
  obtain ⟨rfl, rfl⟩ : Slice.src ⟨l, g, r⟩ = s ∧ Slice.tgt ⟨l, g, r⟩ = t := hp
  cases g with
  | coupon box => exact box.elim
  | cup a => simp [Slice.forgetDirections, Generator.forgetDirections] at hx
  | cap a => simp [Slice.forgetDirections, Generator.forgetDirections] at hx
  | crossing a b o' =>
    obtain ⟨rfl, rfl, -⟩ : l.length = i ∧ o' = o ∧ r.length = j := by
      simpa [Slice.forgetDirections, Generator.forgetDirections] using hx
    have h₁ := crossingAt_append_left (Coupon := NoCoupon Unit) l (a :: b :: r) 0 o'
    have h₂ := swapAt_append_left l (a :: b :: r) 0
    simp only [add_zero] at h₁ h₂
    constructor
    · simpa [Slice.src, Generator.src, crossingAt, Slice.whisker] using h₁.symm
    · simpa [Slice.src, Slice.tgt, Generator.src, Generator.tgt, swapAt] using h₂.symm

end Slices

/-! ### The slices of a plat of six strands -/

/-- The crossings of a braid word of six strands, the first letter on top. -/
def letters : BraidWord 6 → List UnorientedSlice
  | [] => []
  | l :: w => letters w ++ [⟨l.1, .crossing l.2, 4 - l.1⟩]

/-- Three minima side by side, the left one first. -/
def cups : List UnorientedSlice := [⟨0, .cup, 0⟩, ⟨2, .cup, 0⟩, ⟨4, .cup, 0⟩]

/-- Three maxima side by side, the right one first. -/
def caps : List UnorientedSlice := [⟨4, .cap, 0⟩, ⟨2, .cap, 0⟩, ⟨0, .cap, 0⟩]

/-- The slices of a plat of six strands. -/
def slices (w : BraidWord 6) : List UnorientedSlice := cups ++ (letters w ++ caps)

/-- A braid word of six strands has six ends on both sides. -/
theorem isPath_letters : ∀ w : BraidWord 6, UnorientedSlicedTangle.IsPath 6 (letters w) 6
  | [] => rfl
  | (i, o) :: w => (isPath_letters w).append ⟨by
      show (i : ℕ) + (2 + (4 - i)) = 6
      omega, by
      show (i : ℕ) + (2 + (4 - i)) = 6
      omega⟩

/-- The slices of a braid word without their directions. -/
theorem forget_braidSlices {s : List (TangleEnd Unit)} (hs : s.length = 6) :
    ∀ w : BraidWord 6, forget (braidSlices s w) = letters w
  | [] => rfl
  | (i, o) :: w => by
    simp only [braidSlices, forget, List.map_append, letters]
    rw [show List.map _ (braidSlices s w) = letters w from forget_braidSlices hs w]
    have hl : (braidEnds s w).length = 6 := by simp [hs]
    match braidEnds s w, hl with
    | [a, b, c, d, e, f], _ => fin_cases i <;> rfl

/-- The only lift of a braid word with given ends below. -/
theorem eq_braidSlices : ∀ {w : BraidWord 6} {v : Oriented} {s t : List (TangleEnd Unit)},
    forget v = letters w → IsPath s v t → v = braidSlices s w ∧ t = braidEnds s w
  | [], v, s, t, hv, hp => by
    obtain rfl : v = [] := by simpa [letters] using hv
    exact ⟨rfl, hp.symm⟩
  | (i, o) :: w, v, s, t, hv, hp => by
    obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 hv
    obtain ⟨x, rfl, hx⟩ := List.map_eq_singleton_iff.1 h₂
    obtain ⟨u, p₁, p₂⟩ := isPath_append_iff.1 hp
    obtain ⟨rfl, rfl⟩ := eq_braidSlices h₁ p₁
    obtain ⟨hx, rfl⟩ := eq_crossingAt p₂ hx
    exact ⟨congrArg _ hx, rfl⟩

/-- The word of a plat of six strands has these slices. -/
theorem forget_sixWord (w : BraidWord 6) (a b c a' b' c' : TangleEnd Unit) :
    forget (sixWord w a b c a' b' c') = slices w := by
  simp only [sixWord, forget, List.map_append, slices]
  rw [show List.map _ (braidSlices _ w) = letters w from
    forget_braidSlices (length_sixEnds a b c) w]
  rfl

/-- A closed word with these slices is the word of a plat. -/
theorem exists_eq_sixWord {w : BraidWord 6} {v : Oriented} (hp : IsPath [] v [])
    (hv : forget v = slices w) : ∃ a b c a' b' c',
      braidEnds (sixEnds a b c) w = sixEnds a' b' c' ∧ v = sixWord w a b c a' b' c' := by
  obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 hv
  obtain ⟨v₂, v₃, rfl, h₂, h₃⟩ := List.map_eq_append_iff.1 h₂
  obtain ⟨s, p₁, p₂⟩ := isPath_append_iff.1 hp
  obtain ⟨t, p₂, p₃⟩ := isPath_append_iff.1 p₂
  obtain ⟨a, b, c, rfl, rfl⟩ : ∃ a b c, v₁ = sixCups a b c ∧ s = sixEnds a b c := by
    obtain ⟨x, v₁, rfl, hx, h₁⟩ := List.map_eq_cons_iff.1 h₁
    obtain ⟨y, v₁, rfl, hy, h₁⟩ := List.map_eq_cons_iff.1 h₁
    obtain ⟨z, rfl, hz⟩ := List.map_eq_singleton_iff.1 h₁
    obtain ⟨a, l, r, hl, hr, rfl, he, e₁⟩ := exists_eq_cup ⟨p₁.1, rfl⟩ hx
    obtain ⟨b, l', r', hl', hr', rfl, he', e₂⟩ := exists_eq_cup ⟨p₁.2.1, rfl⟩ hy
    obtain ⟨c, l'', r'', hl'', hr'', rfl, he'', rfl⟩ := exists_eq_cup p₁.2.2 hz
    obtain rfl := List.length_eq_zero_iff.1 hl
    obtain rfl := List.length_eq_zero_iff.1 hr
    obtain rfl := List.length_eq_zero_iff.1 hr'
    obtain rfl := List.length_eq_zero_iff.1 hr''
    obtain rfl : l' = [a, a.flip] := by simpa [e₁] using he'.symm
    obtain rfl : l'' = [a, a.flip, b, b.flip] := by simpa [e₂] using he''.symm
    exact ⟨a, b, c, rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := eq_braidSlices h₂ p₂
  obtain ⟨a', b', c', rfl, he⟩ : ∃ a' b' c', v₃ = sixCaps a' b' c' ∧
      braidEnds (sixEnds a b c) w = sixEnds a' b' c' := by
    obtain ⟨x, v₃, rfl, hx, h₃⟩ := List.map_eq_cons_iff.1 h₃
    obtain ⟨y, v₃, rfl, hy, h₃⟩ := List.map_eq_cons_iff.1 h₃
    obtain ⟨z, rfl, hz⟩ := List.map_eq_singleton_iff.1 h₃
    obtain ⟨c', l, r, hl, hr, rfl, he, e₁⟩ := exists_eq_cap ⟨p₃.1, rfl⟩ hx
    obtain ⟨b', l', r', hl', hr', rfl, he', e₂⟩ := exists_eq_cap ⟨p₃.2.1, rfl⟩ hy
    obtain ⟨a', l'', r'', hl'', hr'', rfl, he'', -⟩ := exists_eq_cap p₃.2.2 hz
    obtain rfl := List.length_eq_zero_iff.1 hr
    obtain rfl := List.length_eq_zero_iff.1 hr'
    obtain rfl := List.length_eq_zero_iff.1 hl''
    obtain rfl := List.length_eq_zero_iff.1 hr''
    obtain rfl : l' = [a', a'.flip] := by simpa [e₂] using he''
    obtain rfl : l = [a', a'.flip, b', b'.flip] := by simpa [e₁] using he'
    exact ⟨a', b', c', rfl, he⟩
  exact ⟨a, b, c, a', b', c', he, rfl⟩

/-! ### The official picture -/

/-- The letters of a braid word are the slices of its rows. -/
theorem slices_letterRows : ∀ (w : BraidWord 6) (j : ℕ),
    (wordPieces j (w.map (Checks.PlatPicture.letterRow 3))).flatMap pieceSlices = letters w
  | [], _ => rfl
  | (i, o) :: w, j => by
    rw [List.map_cons, wordPieces, List.flatMap_append, slices_letterRows w, letters]
    fin_cases i <;> cases o <;> rfl

/-- The slices of the picture of a plat closure. -/
theorem slices_platRows (w : BraidWord 6) :
    (wordPieces 0 (Checks.PlatPicture.platRows 3 w)).flatMap pieceSlices =
      [⟨0, .cup, 0⟩, ⟨0, .cup, 2⟩, ⟨0, .cup, 4⟩] ++ (letters w ++ caps) := by
  rw [Checks.PlatPicture.platRows, wordPieces, wordPieces_append, List.flatMap_append,
    List.flatMap_append, slices_letterRows, List.append_assoc]
  rfl

/-- Three minima side by side, in either order. -/
theorem same_cups : Same 6 cups [⟨0, .cup, 0⟩, ⟨0, .cup, 2⟩, ⟨0, .cup, 4⟩] := by
  refine Relation.EqvGen.rel _ _ ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
    Or.inr ⟨[], .refl _, rfl, fun K _ _ F => ?_⟩⟩
  let g : K → K → K → Multiset (List K) := fun a b c => {[a, a, b, b, c, c]}
  let u : Multiset K := (Finset.univ : Finset K).val
  show (u.bind fun a => u.bind fun b => u.bind fun c => g a b c) =
    u.bind fun c => u.bind fun b => u.bind fun a => g a b c
  exact (Multiset.bind_bind _ _).trans
    ((Multiset.bind_congr fun b _ => Multiset.bind_bind _ _).trans (Multiset.bind_bind _ _))

/-- The links drawn by the slices of a plat of six strands. -/
theorem draws_iff {w : BraidWord 6} {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} :
    Draws (slices w) L.toPeriodOne ↔
      ∃ o : (Braid.platClosure 3 w).Orientation, (Braid.platClosure 3 w).IsDiagramOf o L := by
  have hs : Same 0 (slices w)
      ((wordPieces 0 (Checks.PlatPicture.platRows 3 w)).flatMap pieceSlices) := by
    rw [slices_platRows]
    have := same_cups.context (pre := []) (l := 0) (r := 0) (m := 0) rfl
      ((isPath_letters w).append (w' := caps) ⟨rfl, rfl, rfl, rfl⟩)
    simpa [slices, UnorientedSlice.whisker] using this
  have hiso := Checks.PlatPicture.iso_platClosure 3 w
  refine (hs.draws _).trans
    ((SlicedCode.draws_iff (Checks.PlatPicture.isSliced_platRows _)).trans ⟨?_, ?_⟩)
  · rintro ⟨o, D, hp, hD⟩
    obtain ⟨o', hp'⟩ := hp.of_iso hiso
    exact ⟨o', D, hp', hD⟩
  · rintro ⟨o, D, hp, hD⟩
    obtain ⟨o', hp'⟩ := hp.of_iso hiso.symm
    exact ⟨o', D, hp', hD⟩

/-- **Plats of six strands.**  A knot has the word of a plat of a braid on six strands, for some
directions of the strands, exactly when it is a plat closure of the braid. -/
theorem isSixPlatOf_iff {β : _root_.Braid.BraidGroup 6}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsSixPlatOf L.toPeriodOneKnot (Bridge.Braid.groupEquiv 6 β) ↔
      Published3.Braid.IsPlatClosure (n := 3) β L := by
  have key : ∀ w : BraidWord 6, (∃ a b c a' b' c', braidEnds (sixEnds a b c) w = sixEnds a' b' c' ∧
      L.toPeriodOneKnot.HasWord (sixWord w a b c a' b' c')) ↔
      ∃ o : (Braid.platClosure 3 w).Orientation, (Braid.platClosure 3 w).IsDiagramOf o L :=
    fun w => by
    refine Iff.trans ⟨?_, ?_⟩ ((KnotWords.draws_iff_exists_hasWord
      (K := L.toPeriodOneKnot)).symm.trans (draws_iff (w := w)))
    · rintro ⟨a, b, c, a', b', c', he, hw⟩
      exact ⟨⟨_, (isPath_sixCups a b c).append
        ((he ▸ isPath_braidSlices (sixEnds a b c) w).append (isPath_sixCaps a' b' c'))⟩,
        forget_sixWord w a b c a' b' c', hw⟩
    · rintro ⟨d, hd, hw⟩
      obtain ⟨a, b, c, a', b', c', he, e⟩ := exists_eq_sixWord d.isPath hd
      exact ⟨a, b, c, a', b', c', he, e ▸ hw⟩
  refine exists_congr fun w => ?_
  have hw : Canon.BraidGroup.ofWord w = Bridge.Braid.groupEquiv 6 β ↔
      _root_.Braid.BraidGroup.mk 6 (FreeGroup.mk w) = β := by
    rw [← _root_.Braid.groupEquiv_mk, (Bridge.Braid.groupEquiv 6).injective.eq_iff]
  rw [← key]
  constructor
  · rintro ⟨a, b, c, a', b', c', h, he, hK⟩
    exact ⟨hw.1 h, a, b, c, a', b', c', he, hK⟩
  · rintro ⟨h, a, b, c, a', b', c', he, hK⟩
    exact ⟨a, b, c, a', b', c', hw.2 h, he, hK⟩

end Published3.Links.SixPlat
