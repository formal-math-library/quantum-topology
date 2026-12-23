/-
Points above and below words and turnbacks.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TowerWord
import Canon.Lemmas.FoamCategories.Kirby.WordMoveSound

/-!
# Points that pass turnbacks

The dots at the places above a word are those on top of its complex, the dots between two stacked
complexes belong to both, and a dot on a straight strand beside a turnback may be put below or above
the turnback.

## Main results

* `FoamCat.wordSpot_top`, `FoamCat.upper_bottomDot`, `FoamCat.upper_topDot`.
* `FoamCat.topDot_turnback`: turnbacks.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {k : Type} [CommRing k] {n a b c : ℕ}

theorem dotAt_pair (O : Smoothing n) (x : Fin n) : dotAt O (.inl (O.pair x)) = dotAt O (.inl x) :=
  addDots_congr (C := DottedCobordism.id O)
    ((Cobordism.id O).rel.symm ((Cobordism.id O).rel_pair x)) 1

/-- The points where two complexes meet belong to both. -/
theorem upper_bottomDot (X : TangleKom k (b + c)) (Y : TangleKom k (a + b)) (y : ℕ) :
    Spot.upper (.inr (bottomDot X y)) Y = Spot.lower X (.inr (topRimDot Y y)) := by
  refine congrArg Sum.inr ?_
  unfold bottomDot topRimDot
  split_ifs with h
  · exact rimDot_stack_eq_stack_rimDot X Y ⟨y, h⟩
  · rfl

theorem upper_topDot (X : TangleKom k (b + c)) (Y : TangleKom k (a + b)) (y : ℕ) :
    Spot.upper (.inr (topRimDot X y)) Y = .inr (topRimDot (X.stack Y) y) := by
  refine congrArg Sum.inr ?_
  unfold topRimDot
  split_ifs with h
  · exact rimDot_stack_noDot X Y ⟨y, h⟩
  · exact noDot_stack X Y

theorem topDot_shift (X : TangleKom k (n + b)) (y : ℕ) (h q : ℤ) :
    (topRimDot X y).shift h q = topRimDot (X.shift h q) y := by
  unfold topRimDot
  split_ifs <;> rfl

/-- A strand of a single smoothing from the bottom to the top. -/
theorem topDot_single {O : Smoothing (n + b)} {x y : ℕ} {hx : x < n} {hy : y < b}
    (h : O.pair (boundaryEquiv n b (.inl ⟨x, hx⟩)) = boundaryEquiv n b (.inr ⟨y, hy⟩)) (r q : ℤ) :
    topRimDot (TangleKom.single (k := k) O r q) y = bottomDot (TangleKom.single O r q) x := by
  rw [topRimDot, dif_pos hy, bottomDot, dif_pos hx, ← h]
  funext i z
  exact dotAt_pair O _

theorem topDot_straight (y : ℕ) :
    topRimDot (straightKom k n) y = bottomDot (straightKom k n) y := by
  by_cases h : y < n
  · exact topDot_single (hx := h) (hy := h) (ofDiagram_id_pair n (.inl ⟨y, h⟩)) 0 0
  · rw [topRimDot, dif_neg h, bottomDot, dif_neg h]

/-- The points above a word. -/
theorem wordSpot_top : ∀ (n : ℕ) (w : List PlanarPiece) (y : ℕ),
    wordSpot k n w (.inr (w.length, y)) = .inr (topRimDot _ y)
  | n, [], y => (wordSpot_bottom n [] y).trans (congrArg Sum.inr (topDot_straight y).symm)
  | n, p :: w, y => (wordSpot_cons_up n p w (.inr (w.length, y))).trans
    ((congrArg (Spot.upper · _) (wordSpot_top (p.after n) w y)).trans (upper_topDot _ _ y))

open PlanarPiece

/-- A strand passes a turnback straight. -/
theorem topDot_turnback {t : PlanarPiece} (ht : t.crossings = 0) (hp : t.place + t.ins ≤ n)
    {x y : ℕ} (hx : x < n)
    (h : x < t.place ∧ y = x ∨ t.place + t.ins ≤ x ∧ y + t.ins = x + t.outs) :
    topRimDot (pieceComplex k n t) y = bottomDot (pieceComplex k n t) x := by
  rcases t with a | a | ⟨a, o⟩
  · simp only [place, ins, outs, Nat.add_zero] at h hp
    rw [show pieceComplex k n (.cup a) = _ from dif_pos hp]
    refine topDot_single (hx := hx) (hy := show y < n + 2 by omega)
      (congrArg (boundaryEquiv n (n + 2)) ((congrArg (Diagram.cupAt a hp).1
        ((boundaryEquiv n (n + 2)).symm_apply_apply (.inl ⟨x, hx⟩))).trans ?_)) 0 0
    refine congrArg Sum.inr (Fin.ext ?_)
    change (TemperleyLiebB.skipTwo a (⟨x, hx⟩ : Fin n) : ℕ) = y
    rw [TemperleyLiebB.skipTwo_val]
    dsimp only
    split_ifs <;> omega
  · simp only [place, ins, outs, Nat.add_zero] at h hp
    have ha : a + 1 < n := by omega
    rw [show pieceComplex k n (.cap a) = _ from dif_pos ha]
    refine topDot_single (hx := hx) (hy := show y < n - 2 by omega)
      (congrArg (boundaryEquiv n (n - 2)) ((congrArg (capDiagram n a ha).1
        ((boundaryEquiv n (n - 2)).symm_apply_apply (.inl ⟨x, hx⟩))).trans ?_)) 0 0
    exact capDiagram_apply_inl ha _ _ (by dsimp only; omega)
  · exact absurd ht (by simp [PlanarPiece.crossings])

/-- A turnback has summands in degree zero only. -/
theorem degree_turnback {t : PlanarPiece} (ht : t.crossings = 0) {i : ℤ}
    (x : ((pieceComplex k n t).1.X i).ι) : i = 0 := by
  rcases t with a | a | ⟨a, o⟩
  · by_cases h : a ≤ n
    · have e : pieceComplex k n (.cup a) = _ := dif_pos h
      rw [e] at x
      exact x.down
    · have e : pieceComplex k n (.cup a) = _ := dif_neg h
      rw [e] at x
      exact x.elim
  · by_cases h : a + 1 < n
    · have e : pieceComplex k n (.cap a) = _ := dif_pos h
      rw [e] at x
      exact x.down
    · have e : pieceComplex k n (.cap a) = _ := dif_neg h
      rw [e] at x
      exact x.elim
  · exact absurd ht (by simp [PlanarPiece.crossings])

/-- In a word with one crossing, its smoothing is the degree. -/
theorem wordSpot_turnback_cross {t : PlanarPiece} (ht : t.crossings = 0) (q : PlanarPiece) :
    wordSpot k n [t, q] (.inl 1) = .inl fun i _ => decide (i = 1) := by
  refine congrArg Sum.inl (funext fun i => funext fun z => ?_)
  have h₁ := upperSummand_add_lowerSummand z
  have h₂ := upperSummand_add_lowerSummand (upperSummand z.1).2
  have h₃ : ((lowerSummand z.1).1 : ℤ) = 0 := degree_turnback ht (lowerSummand z.1).2
  have h₄ : ((upperSummand (upperSummand z.1).2.1).1 : ℤ) = 0 :=
    (upperSummand (upperSummand z.1).2.1).2.down
  have e : ((lowerSummand (upperSummand z.1).2.1).1 : ℤ) = i := by omega
  change decide (((lowerSummand (upperSummand z.1).2.1).1 : ℤ) = 1) = decide (i = 1)
  rw [e]

theorem wordSpot_cross_turnback {t : PlanarPiece} (ht : t.crossings = 0) (q : PlanarPiece) :
    wordSpot k n [q, t] (.inl 0) = .inl fun i _ => decide (i = 1) := by
  refine congrArg Sum.inl (funext fun i => funext fun z => ?_)
  have h₁ := upperSummand_add_lowerSummand z
  have h₂ := upperSummand_add_lowerSummand (upperSummand z.1).2
  have h₃ : ((lowerSummand (upperSummand z.1).2.1).1 : ℤ) = 0 :=
    degree_turnback ht (lowerSummand (upperSummand z.1).2.1).2
  have h₄ : ((upperSummand (upperSummand z.1).2.1).1 : ℤ) = 0 :=
    (upperSummand (upperSummand z.1).2.1).2.down
  have e : ((lowerSummand z.1).1 : ℤ) = i := by omega
  change decide (((lowerSummand z.1).1 : ℤ) = 1) = decide (i = 1)
  rw [e]

end FoamCat

end
