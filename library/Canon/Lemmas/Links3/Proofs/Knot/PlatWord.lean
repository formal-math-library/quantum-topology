/-
The words of plats of four strands and the official plat closure.
-/
import Canon.Bridge.Proofs.Montesinos.PlatWords
import Canon.Lemmas.Checks.PlatPicture
import Canon.Lemmas.Links3.Proofs.Tangle.KnotWords

/-!
# The words of plats of four strands and the official plat closure

The word `Canon.SlicedTangle.platWord` of a braid word on four strands has two nested maxima above
the braid and two minima below it, nested or side by side.  In the official plat closure
`Braid.platClosure` the maxima and the minima lie side by side.  Two nested minima are two minima
side by side below the crossings `σ₂σ₁`, and two nested maxima are two maxima side by side above the
crossings `σ₁⁻¹σ₂⁻¹`.  So a knot has the word of a plat exactly when the official plat closure of
the braid word with these letters added is a diagram of the knot.

## Main results

* `Published3.Links.PlatWord.draws_iff`: the links drawn by a plat with nested maxima.
* `Published3.Links.PlatWord.exists_hasWord_platWord_iff`: the knots with the word of a plat.
-/

namespace Published3.Links.PlatWord

open Canon Canon.SlicedTangle Canon.SlicedTangle.Generator Canon.UnorientedWord Diagram
  Diagram.Sliced SlicedCode
open scoped Manifold

/-- Two nested maxima. -/
def nestedCaps : List UnorientedSlice := [⟨1, .cap, 1⟩, ⟨0, .cap, 0⟩]

/-- Two maxima side by side, the right one first. -/
def sideCaps : List UnorientedSlice := [⟨2, .cap, 0⟩, ⟨0, .cap, 0⟩]

/-- The slices of the word of a plat. -/
def platSlices (nested : Bool) (w : BraidWord 4) : List UnorientedSlice :=
  (bif nested then nestedCups else sideCups) ++ (letters w ++ nestedCaps)

/-- The word of a plat has these slices. -/
theorem forget_platWord (h : Bool) (w : BraidWord 4) (a b a' b' : TangleEnd Unit) :
    forget (platWord h w a b a' b') = platSlices h w := by
  simp only [platWord, forget, List.map_append, platSlices]
  rw [show List.map _ (braidSlices _ w) = letters w from
    forget_braidSlices (length_platEnds h a b) w]
  cases h <;> rfl

/-- A word of two maxima, the second one above all strands. -/
theorem eq_caps {s t : List (TangleEnd Unit)} {v : Oriented} {i j : ℕ} (hp : IsPath s v t)
    (hv : forget v = [⟨i, .cap, j⟩, ⟨0, .cap, 0⟩]) : ∃ (a b : TangleEnd Unit) (l r : _),
      l.length = i ∧ r.length = j ∧ l ++ r = [a, a.flip] ∧
      v = [⟨l, cap b, r⟩, ⟨[], cap a, []⟩] ∧ s = l ++ ([b, b.flip] ++ r) ∧ t = [] := by
  obtain ⟨x, y, rfl⟩ : ∃ x y, v = [x, y] := List.length_eq_two.1 (by
    simpa using congrArg List.length hv)
  obtain ⟨rfl, hy, rfl⟩ : x.src = s ∧ y.src = x.tgt ∧ y.tgt = t := ⟨hp.1, hp.2.1, hp.2.2⟩
  obtain ⟨l, x, r⟩ := x
  obtain ⟨l', y, r'⟩ := y
  cases x with
  | coupon box => exact box.elim
  | crossing a b o => simp [Slice.forgetDirections, Generator.forgetDirections] at hv
  | cup a => simp [Slice.forgetDirections, Generator.forgetDirections] at hv
  | cap b =>
    cases y with
    | coupon box => exact box.elim
    | crossing a b o => simp [Slice.forgetDirections, Generator.forgetDirections] at hv
    | cup a => simp [Slice.forgetDirections, Generator.forgetDirections] at hv
    | cap a =>
      obtain ⟨⟨hl, hr⟩, rfl, rfl⟩ : (l.length = i ∧ r.length = j) ∧ l' = [] ∧ r' = [] := by
        simpa [Slice.forgetDirections, Generator.forgetDirections] using hv
      exact ⟨a, b, l, r, hl, hr, by simpa [Slice.src, Slice.tgt, Generator.src, Generator.tgt]
        using hy.symm, rfl, rfl, rfl⟩

/-- A lift of two nested maxima. -/
theorem eq_platCaps {s t : List (TangleEnd Unit)} {v : Oriented} (hp : IsPath s v t)
    (hv : forget v = nestedCaps) :
    ∃ a b, v = platCaps a b ∧ s = platEnds true a b ∧ t = [] := by
  obtain ⟨a, b, l, r, hl, hr, he, rfl, rfl, rfl⟩ := eq_caps hp hv
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hl
  obtain ⟨d, rfl⟩ := List.length_eq_one_iff.1 hr
  obtain ⟨rfl, rfl⟩ : c = a ∧ d = a.flip := by simpa using he
  exact ⟨c, b, rfl, rfl, rfl⟩

/-- A lift of two maxima side by side. -/
theorem eq_sideCaps {s t : List (TangleEnd Unit)} {v : Oriented} (hp : IsPath s v t)
    (hv : forget v = sideCaps) : ∃ a b, v = [⟨[a, a.flip], cap b, []⟩, ⟨[], cap a, []⟩] ∧
      s = platEnds false a b ∧ t = [] := by
  obtain ⟨a, b, l, r, hl, hr, he, rfl, rfl, rfl⟩ := eq_caps hp hv
  obtain rfl := List.length_eq_zero_iff.1 hr
  obtain rfl : l = [a, a.flip] := by simpa using he
  exact ⟨a, b, rfl, rfl, rfl⟩

/-- A closed word with the slices of a plat is the word of a plat. -/
theorem exists_eq_platWord {h : Bool} {w : BraidWord 4} {v : Oriented} (hp : IsPath [] v [])
    (hv : forget v = platSlices h w) : ∃ a b a' b',
      braidEnds (platEnds h a b) w = platEnds true a' b' ∧ v = platWord h w a b a' b' := by
  obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 hv
  obtain ⟨v₂, v₃, rfl, h₂, h₃⟩ := List.map_eq_append_iff.1 h₂
  obtain ⟨s, p₁, p₂⟩ := isPath_append_iff.1 hp
  obtain ⟨t, p₂, p₃⟩ := isPath_append_iff.1 p₂
  obtain ⟨a, b, rfl, rfl⟩ := eq_platCups p₁ h₁
  obtain ⟨rfl, rfl⟩ := eq_braidSlices (length_platEnds h a b) h₂ p₂
  obtain ⟨a', b', rfl, he, -⟩ := eq_platCaps p₃ h₃
  exact ⟨a, b, a', b', he, rfl⟩

/-- Two maxima side by side are two nested maxima above two crossings. -/
theorem plainIsotopic_caps (a b : TangleEnd Unit) :
    braidEnds (platEnds false a b) ([(2, true), (1, true)] : BraidWord 4) = platEnds true a b ∧
      PlainIsotopic (platEnds false a b) [] [⟨[a, a.flip], cap b, []⟩, ⟨[], cap a, []⟩]
        (braidSlices (platEnds false a b) ([(2, true), (1, true)] : BraidWord 4) ++
          platCaps a b) := by
  refine ⟨by simp [braidEnds, swapAt, platEnds], ?_⟩
  have pa : IsPath (Coupon := NoCoupon Unit) [a, a.flip] [⟨[], cap a, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pb : IsPath (Coupon := NoCoupon Unit) [b, b.flip] [⟨[], cap b, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h := ((wordIsotopic_braidWord_natural_right true [a.flip] pb).whisker [a] []).plain
  simp [braidWord, passRight, Slice.whisker] at h
  simpa [braidSlices, braidEnds, swapAt, crossingAt, Slice.whisker, platCaps, platEnds] using
    h.append (PlainIsotopic.refl pa)

/-- Two maxima side by side are two nested maxima above two crossings, in unoriented words. -/
theorem same_caps {A : List UnorientedSlice} (hA : UnorientedSlicedTangle.IsPath 0 A 4) :
    Same 0 (A ++ sideCaps) (A ++ (letters [(2, true), (1, true)] ++ nestedCaps)) := by
  refine Relation.EqvGen.rel _ _ ⟨hA.append ⟨rfl, rfl, rfl⟩,
    hA.append ((isPath_letters _).append ⟨rfl, rfl, rfl⟩), Or.inl ⟨?_, ?_⟩⟩
  · intro v t hp hv
    obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 hv
    obtain ⟨s, p₁, p₂⟩ := isPath_append_iff.1 hp
    obtain ⟨a, b, rfl, rfl, rfl⟩ := eq_sideCaps p₂ h₂
    refine ⟨_, ?_, (PlainIsotopic.refl p₁).append (plainIsotopic_caps a b).2⟩
    simp only [forget, List.map_append] at h₁ ⊢
    rw [h₁]
    rfl
  · intro v t hp hv
    obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 hv
    obtain ⟨v₂, v₃, rfl, h₂, h₃⟩ := List.map_eq_append_iff.1 h₂
    obtain ⟨s, p₁, p₂⟩ := isPath_append_iff.1 hp
    obtain ⟨u, p₂, p₃⟩ := isPath_append_iff.1 p₂
    have hs : s.length = 4 := by
      have := isPath_forget p₂
      rw [forget, h₂] at this
      exact this.1.symm
    obtain ⟨rfl, rfl⟩ := eq_braidSlices hs h₂ p₂
    obtain ⟨a, b, rfl, he, rfl⟩ := eq_platCaps p₃ h₃
    obtain rfl : s = platEnds false a b := by
      match s, hs with
      | [x, y, z, u], _ =>
        simp [braidEnds, swapAt, platEnds] at he
        simp [he, platEnds]
    refine ⟨_, ?_, ((PlainIsotopic.refl p₁).append (plainIsotopic_caps a b).2).symm⟩
    simp only [forget, List.map_append] at h₁ ⊢
    rw [h₁]
    rfl

/-- The letters below two nested minima. -/
def cupLetters (nested : Bool) : BraidWord 4 :=
  bif nested then [(2, true), (1, true)] else []

/-- The braid word whose official plat closure is the plat of a word with nested maxima. -/
def sideWord (nested : Bool) (w : BraidWord 4) : BraidWord 4 :=
  [(1, false), (2, false)] ++ (w ++ cupLetters nested)

/-- The minima of a plat are minima side by side below some letters. -/
theorem same_cups (h : Bool) :
    Same 4 (bif h then nestedCups else sideCups) (platOf (cupLetters h)) := by
  cases h
  · simpa [platOf, cupLetters, letters] using Same.refl 4 sideCups
  · exact (same_slide true).symm

/-- The slices of a plat are, up to isotopy, those of maxima and minima side by side and a longer
braid word. -/
theorem same_platSlices (h : Bool) (w : BraidWord 4) :
    Same 0 (platSlices h w) (platOf (sideWord h w) ++ sideCaps) := by
  have caps : ∀ {A B : List UnorientedSlice}, Same 4 A B →
      Same 0 (A ++ nestedCaps) (B ++ nestedCaps) := fun hAB => by
    have := hAB.context (pre := []) (l := 0) (r := 0) (post := nestedCaps) (m := 0) rfl
      ⟨rfl, rfl, rfl⟩
    simpa using this
  have h₁ := caps ((same_cups h).append_letters w)
  have h₂ : Same 4 (platOf (w ++ cupLetters h))
      (platOf ([(2, true), (1, true)] ++ sideWord h w)) :=
    same_platOf (by simp [sideWord, BraidGroup.ofWord])
  have h₃ := (same_caps (isPath_platOf (sideWord h w))).symm
  have h₂ := caps h₂
  simp only [platOf, letters_append, List.append_assoc] at h₁ h₂ h₃
  simp only [platSlices, platOf, List.append_assoc]
  exact h₁.trans (h₂.trans h₃)

/-- The letters of a braid word are the slices of its rows. -/
theorem slices_letterRows : ∀ (w : BraidWord 4) (j : ℕ),
    (wordPieces j (w.map (Checks.PlatPicture.letterRow 2))).flatMap pieceSlices = letters w
  | [], _ => rfl
  | (i, o) :: w, j => by
    rw [List.map_cons, wordPieces, List.flatMap_append, slices_letterRows w, letters]
    fin_cases i <;> cases o <;> rfl

/-- The slices of the picture of a plat closure. -/
theorem slices_platRows (w : BraidWord 4) :
    (wordPieces 0 (Checks.PlatPicture.platRows 2 w)).flatMap pieceSlices =
      [⟨0, .cup, 0⟩, ⟨0, .cup, 2⟩] ++ (letters w ++ sideCaps) := by
  rw [Checks.PlatPicture.platRows, wordPieces, wordPieces_append, List.flatMap_append,
    List.flatMap_append, slices_letterRows, List.append_assoc]
  rfl

/-- Two minima side by side, in either order. -/
theorem same_sideCups : Same 4 sideCups [⟨0, .cup, 0⟩, ⟨0, .cup, 2⟩] := by
  refine Relation.EqvGen.rel _ _ ⟨isPath_sideCups, ⟨rfl, rfl, rfl⟩,
    Or.inr ⟨[], .refl _, rfl, fun K _ _ F => ?_⟩⟩
  exact Multiset.bind_bind (f := fun a b : K => {[a, a, b, b]}) _ _

variable {h : Bool} {w : BraidWord 4}

/-- **The links drawn by the slices of a plat are those of the official plat closure** of the braid
word with the letters of the nested maxima and minima. -/
theorem draws_iff {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} :
    Draws (platSlices h w) L.toPeriodOne ↔
      ∃ o : (Braid.platClosure 2 (sideWord h w)).Orientation,
        (Braid.platClosure 2 (sideWord h w)).IsDiagramOf o L := by
  have hs : Same 0 (platOf (sideWord h w) ++ sideCaps)
      ((wordPieces 0 (Checks.PlatPicture.platRows 2 (sideWord h w))).flatMap pieceSlices) := by
    rw [slices_platRows]
    have := same_sideCups.context (pre := []) (l := 0) (r := 0) (m := 0) rfl
      ((isPath_letters (sideWord h w)).append (w' := sideCaps) ⟨rfl, rfl, rfl⟩)
    simpa [platOf, UnorientedSlice.whisker] using this
  have hiso := Checks.PlatPicture.iso_platClosure 2 (sideWord h w)
  refine (((same_platSlices h w).trans hs).draws _).trans
    ((SlicedCode.draws_iff (Checks.PlatPicture.isSliced_platRows _)).trans ⟨?_, ?_⟩)
  · rintro ⟨o, D, hp, hD⟩
    obtain ⟨o', hp'⟩ := hp.of_iso hiso
    exact ⟨o', D, hp', hD⟩
  · rintro ⟨o, D, hp, hD⟩
    obtain ⟨o', hp'⟩ := hp.of_iso hiso.symm
    exact ⟨o', D, hp', hD⟩

/-- **A knot has the word of a plat exactly when the official plat closure is one of its
diagrams.**  The braid word of the official closure has the letters `σ₁⁻¹σ₂⁻¹` of the two nested
maxima added on top and, if the minima are nested, the letters `σ₂σ₁` below. -/
theorem exists_hasWord_platWord_iff
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    (∃ a b a' b', braidEnds (platEnds h a b) w = platEnds true a' b' ∧
      L.toPeriodOneKnot.HasWord (platWord h w a b a' b')) ↔
      ∃ o : (Braid.platClosure 2 (sideWord h w)).Orientation,
        (Braid.platClosure 2 (sideWord h w)).IsDiagramOf o L := by
  refine Iff.trans ⟨?_, ?_⟩ ((KnotWords.draws_iff_exists_hasWord
    (K := L.toPeriodOneKnot)).symm.trans (draws_iff (h := h) (w := w)))
  · rintro ⟨a, b, a', b', he, hw⟩
    exact ⟨⟨_, isPath_platWord he⟩, forget_platWord h w a b a' b', hw⟩
  · rintro ⟨d, hd, hw⟩
    obtain ⟨a, b, a', b', he, e⟩ := exists_eq_platWord d.isPath hd
    exact ⟨a, b, a', b', he, e ▸ hw⟩

end Published3.Links.PlatWord
