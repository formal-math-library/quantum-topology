/-
The two parallels of a turnback at a point of a configuration carry one dot.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircuitDot

/-!
# Turnbacks at points

The word at a point is read along the component, and turned by half a turn if the component runs
downwards there.  The two parallels joined by a cup leave the point, those joined by a cap arrive
at it, and each pair carries one dot on that side.

## Main results

* `FoamCat.strandAfter_turnWord`: a strand in a turned word.
* `FoamCat.slidesPlaces_pointCup`, `FoamCat.slidesPlaces_pointCap`: turnbacks at points.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

/-- **A strand through a turned word** runs back the other way round. -/
theorem strandAfter_turnWord : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w → ∀ {p q : ℕ}, p < n →
    strandAfter w p = some q → strandAfter (turnWord n w) (wordAfter n w - 1 - q) = some (n - 1 - p)
  | n, [], _, p, q, _, h => by
    obtain rfl := Option.some_injective _ h
    rfl
  | n, .cup j :: w, ⟨hf, hw⟩, p, q, hp, h => by
    simp only [place, ins] at hf
    simp only [strandAfter] at h
    have ih := strandAfter_turnWord hw (by simp only [PlanarPiece.after]; split_ifs <;> omega) h
    simp only [PlanarPiece.after] at ih
    simp only [turnWord, wordAfter, strandAfter_append, ih, Option.bind_some, turnPiece,
      strandAfter, PlanarPiece.after]
    split_ifs <;> first | (exfalso; omega) | (congr 1; omega)
  | n, .cap j :: w, ⟨hf, hw⟩, p, q, hp, h => by
    simp only [place, ins] at hf
    simp only [strandAfter] at h
    split_ifs at h <;>
      (have ih := strandAfter_turnWord hw (by simp only [PlanarPiece.after]; omega) h
       simp only [PlanarPiece.after] at ih
       simp only [turnWord, wordAfter, strandAfter_append, ih, Option.bind_some, turnPiece,
        strandAfter, PlanarPiece.after]
       split_ifs <;> first | (exfalso; omega) | (congr 1; omega))
  | n, .cross _ _ :: w, _, _, _, _, h => by simp [strandAfter] at h

variable {k : Type} [CommRing k] {r : ℕ} {u : List Bool} {ls : List (TangleLayer r)}
  {base : Option (Fin r) → ℕ} {ν : ℕ × ℕ → ℕ} {W : ℕ × ℕ → List PlanarPiece}
  (hW : IsConfig u ls base ν W) {Q : ℕ × ℕ} (hj : Q.1 ≤ ls.length) {c : Option (Fin r)}
  {up : Bool} (hQ : (levelWord u ls Q.1)[Q.2]? = some (c, up)) {i a a' : ℕ}
  {pre post : List PlanarPiece}

include hW hj hQ

/-- **The two ends of a cup at a point** leave it with one dot. -/
theorem slidesPlaces_pointCup (hw : W Q = pre ++ .cup i :: post)
    (ha : strandAfter post i = some a) (ha' : strandAfter post (i + 1) = some a') :
    SlidesPlaces (wordComplex k (sideBottoms (configPieces u ls base ν W Q.1)).sum
        (sideWord (configPieces u ls base ν W Q.1)))
      (junctionPlace u ls base ν up Q a) (junctionPlace u ls base ν up Q a') 0 := by
  obtain ⟨j, P⟩ := Q
  have hst := hW.isState
  have hlev := hW j hj
  obtain ⟨x, A, B, hx, hA, hB, e, hp⟩ := hlev.getElem (List.getElem?_eq_some_iff.1 hQ).1
  obtain rfl := Option.some_injective _ (hx.symm.trans hQ)
  have eA : sideBottoms (configPieces u ls base ν W j) = belowMultiplicities u ls base ν j :=
    hlev.spec.2.1
  have eB : sideTops (configPieces u ls base ν W j) = aboveMultiplicities u ls base ν j :=
    hlev.spec.2.2.1
  simp only at hw hp
  rw [hw] at e hp
  cases up
  · obtain ⟨f, f', -⟩ := hp
    simp only [Bool.false_eq_true, if_false] at f f'
    obtain ⟨-, hi, fpost⟩ := fits_append.1 f
    simp only [place, ins] at hi
    rw [wordAfter_append] at f'
    simp only [wordAfter] at f'
    have h₁ := strandAfter_turnWord fpost
      (show i < (PlanarPiece.cup i).after (wordAfter B pre) by simp [PlanarPiece.after]; omega) ha
    have h₂ := strandAfter_turnWord fpost
      (show i + 1 < (PlanarPiece.cup i).after (wordAfter B pre) by
        simp [PlanarPiece.after]; omega) ha'
    rw [f'] at h₁ h₂
    simp only [pointPiece, Bool.false_eq_true, if_false, turnWord_append, turnWord, turnPiece,
      List.append_assoc, List.singleton_append] at e
    have hlt : ∀ {z z'}, z < (PlanarPiece.cup i).after (wordAfter B pre) →
        strandAfter post z = some z' → z' < A := fun hz h => f' ▸ strandAfter_lt fpost hz h
    have hlt₁ := hlt (by simp [PlanarPiece.after]; omega) ha
    have hlt₂ := hlt (by simp [PlanarPiece.after]; omega) ha'
    obtain ⟨hx', hy', hd⟩ := dotSlides_cap_sideWord (k := k) (hst.fits j hj) (hst.planar j hj)
      (x := A - 1 - a') (y := A - 1 - a) e (by omega) (by omega)
      (by rw [h₂]; simp only [PlanarPiece.after]; congr 1; omega)
      (by rw [h₁]; simp only [PlanarPiece.after]; congr 1; omega)
    simp only [junctionPlace, hQ, Option.elim_some, Bool.false_eq_true, if_false, List.getD, hA,
      Option.getD_some]
    rw [← eA]
    exact ⟨.inl ⟨_, hy'⟩, .inl ⟨_, hx'⟩, rfl, rfl,
      by rw [pow_zero]; exact hd.symm (one_mul 1)⟩
  · simp only [pointPiece, if_true] at e
    obtain ⟨hx', hy', hd⟩ := dotSlides_cup_sideWord (k := k) (hst.fits j hj) (hst.planar j hj)
      e ha ha'
    simp only [junctionPlace, hQ, Option.elim_some, if_true, ← eB]
    exact ⟨.inr ⟨_, hx'⟩, .inr ⟨_, hy'⟩, rfl, rfl, by rw [pow_zero]; exact hd⟩

/-- **The two ends of a cap at a point** arrive at it with one dot. -/
theorem slidesPlaces_pointCap (hw : W Q = pre ++ .cap i :: post)
    (ha : strandAfter pre a = some i) (ha' : strandAfter pre a' = some (i + 1))
    (hlt : a < (if up then belowMultiplicities u ls base ν Q.1
      else aboveMultiplicities u ls base ν Q.1).getD Q.2 0)
    (hlt' : a' < (if up then belowMultiplicities u ls base ν Q.1
      else aboveMultiplicities u ls base ν Q.1).getD Q.2 0) :
    SlidesPlaces (wordComplex k (sideBottoms (configPieces u ls base ν W Q.1)).sum
        (sideWord (configPieces u ls base ν W Q.1)))
      (junctionPlace u ls base ν (!up) Q a) (junctionPlace u ls base ν (!up) Q a') 0 := by
  obtain ⟨j, P⟩ := Q
  have hst := hW.isState
  have hlev := hW j hj
  obtain ⟨x, A, B, hx, hA, hB, e, hp⟩ := hlev.getElem (List.getElem?_eq_some_iff.1 hQ).1
  obtain rfl := Option.some_injective _ (hx.symm.trans hQ)
  have eA : sideBottoms (configPieces u ls base ν W j) = belowMultiplicities u ls base ν j :=
    hlev.spec.2.1
  have eB : sideTops (configPieces u ls base ν W j) = aboveMultiplicities u ls base ν j :=
    hlev.spec.2.2.1
  simp only at hw hp
  rw [hw] at e hp
  cases up
  · simp only [List.getD, Bool.false_eq_true, if_false, hB, Option.getD_some] at hlt hlt'
    obtain ⟨f, -, -⟩ := hp
    simp only [Bool.false_eq_true, if_false] at f
    obtain ⟨fpre, hi, -⟩ := fits_append.1 f
    simp only [place, ins] at hi
    have h₁ := strandAfter_turnWord fpre hlt ha
    have h₂ := strandAfter_turnWord fpre hlt' ha'
    simp only [pointPiece, Bool.false_eq_true, if_false, turnWord_append, turnWord, turnPiece,
      List.append_assoc, List.singleton_append] at e
    obtain ⟨hx', hy', hd⟩ := dotSlides_cup_sideWord (k := k) (hst.fits j hj) (hst.planar j hj) e
      (x := B - 1 - a') (y := B - 1 - a)
      (by rw [← h₂]; congr 1; omega) (by rw [← h₁]; congr 1; omega)
    simp only [junctionPlace, hQ, Option.elim_some, Bool.not_false, if_true, Bool.false_eq_true,
      if_false, List.getD, hB, Option.getD_some]
    rw [← eB]
    exact ⟨.inr ⟨_, hy'⟩, .inr ⟨_, hx'⟩, rfl, rfl,
      by rw [pow_zero]; exact hd.symm (one_mul 1)⟩
  · simp only [List.getD, if_true, hA, Option.getD_some] at hlt hlt'
    simp only [pointPiece, if_true] at e
    obtain ⟨hx', hy', hd⟩ := dotSlides_cap_sideWord (k := k) (hst.fits j hj) (hst.planar j hj)
      e hlt hlt' ha ha'
    simp only [junctionPlace, hQ, Option.elim_some, Bool.not_true, Bool.false_eq_true, if_false,
      if_true, ← eA]
    exact ⟨.inl ⟨_, hx'⟩, .inl ⟨_, hy'⟩, rfl, rfl, by rw [pow_zero]; exact hd⟩

end FoamCat

end
