/-
The colourings of the membrane between two resolutions of a drawn braid closure.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebChoices
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStoreys

/-!
# Colourings of a step of a drawn braid closure

Two resolutions that differ at one letter only are joined by a membrane.  Its colourings keep the
colours at all levels, so they are the colours that are allowed in both resolutions: those with
two different colours at the letter that go straight there.  The membrane takes the colour at the
left position.

* `GlFoam.BraidDrawing.levels_eq_of_membrane`: the colours at the levels are kept.
* `GlFoam.BraidDrawing.membranePigment_eq`: the pigment of the membrane.
* `GlFoam.BraidDrawing.existsUnique_membraneColouring`: one colouring for each such sequence.
-/

namespace GlFoam

namespace BraidDrawing

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {s t : (diagram w).State}
  {c : Fin w.length}

/-- Off the square of the letter the thicknesses are kept. -/
theorem pieceThickness_eq_of_not_square (hoff : ∀ d, d ≠ c → wide w t d = wide w s d)
    {x : (diagram w).Piece} (hx : ¬ (diagram w).IsSquarePiece c x) :
    (diagram w).pieceThickness t x = (diagram w).pieceThickness s x := by
  rcases x with e | ⟨d, k⟩
  · exact ((diagram w).pieceThickness_inl t e).trans ((diagram w).pieceThickness_inl s e).symm
  change Fin w.length at d
  rw [thickness_ladder w t d k, thickness_ladder w s d k]
  by_cases hd : d = c
  · subst hd
    by_cases hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5
    · exact absurd ⟨k, hk, rfl⟩ hx
    · fin_cases k <;> simp at hk ⊢
  · rw [hoff d hd]

/-- Off the square of the letter the colours of the pieces depend on the levels alone. -/
theorem pieceColour_eq_of_not_square (hoff : ∀ d, d ≠ c → wide w t d = wide w s d)
    (a : Fin (w.length + 1) → Fin m → Fin N) {x : (diagram w).Piece}
    (hx : ¬ (diagram w).IsSquarePiece c x) :
    pieceColour w N t a x = pieceColour w N s a x := by
  rcases x with e | ⟨d, k⟩
  · simp only [pieceColour, Sum.elim_inl]
  change Fin w.length at d
  show ladderColour w N t a d k = ladderColour w N s a d k
  unfold ladderColour
  by_cases hd : d = c
  · subst hd
    by_cases hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5
    · exact absurd ⟨k, hk, rfl⟩ hx
    · fin_cases k <;> simp at hk ⊢ <;> split_ifs <;> simp
  · rw [hoff d hd]

variable {P : Fin 4 → ℝ × ℝ}
  {hs : IsSquareStep ((diagram w).resolution s) ((diagram w).resolution t) P}
  {a : LevelColouring w N s} {b : LevelColouring w N t} {y : Colouring N (membraneFoam hs)}

/-- The colours of the pieces of a coloured resolution. -/
theorem pieceColour_levelColouringEquiv (r : (diagram w).State) (a : LevelColouring w N r) :
    (diagram w).pieceColour r (levelColouringEquiv w N r a).1 = pieceColour w N r a.1 :=
  (diagram w).pieceColour_comp (isPieceColouring_pieceColour a.2).card

/-- **The levels are kept.** -/
theorem levels_eq_of_membrane (hoff : ∀ d, d ≠ c → wide w t d = wide w s d)
    (hb : (FoamBetween.membrane hs).bottomPigments y = (levelColouringEquiv w N s a).1)
    (ht : (FoamBetween.membrane hs).topPigments y = (levelColouringEquiv w N t b).1) :
    b.1 = a.1 := by
  obtain ⟨p, hp⟩ := exists_membranePigment hs y
  have hstep := (diagram w).isColourStep_of_membrane y hp
  rw [hb, ht, pieceColour_levelColouringEquiv, pieceColour_levelColouringEquiv] at hstep
  funext l q
  have hl : 2 * l.1 < turn w := by have := l.isLt; simp only [turn]; omega
  obtain ⟨x, ⟨hx, hn⟩, -⟩ := existsUnique_tail w s (⟨2 * l.1, hl⟩, q)
  have hsq : ¬ (diagram w).IsSquarePiece c x := by
    rintro ⟨k, hk, rfl⟩
    rcases hk with rfl | rfl | rfl | rfl <;> simp [tailPt, ladderPt, ladderSource] at hx
  have heq := pieceThickness_eq_of_not_square hoff hsq
  have hset : pieceColour w N t b.1 x = pieceColour w N s a.1 x := Finset.ext fun i => by
    have h := hstep x i
    rw [heq, sub_self] at h
    simp only [ite_self, add_zero] at h
    by_cases h₁ : i ∈ pieceColour w N t b.1 x <;>
      by_cases h₂ : i ∈ pieceColour w N s a.1 x <;> simp [h₁, h₂] at h ⊢
  rw [pieceColour_tail hx hn, pieceColour_tail hx (heq.trans_ne hn)] at hset
  have hlev : levelIndex w ⟨2 * l.1, hl⟩ = l :=
    Fin.ext (by have := l.isLt; simp only [levelIndex]; omega)
  simpa only [pointColour, hlev] using Finset.singleton_injective hset

/-- Colours allowed in both resolutions go straight through the letter with two colours. -/
theorem straight_of_levels_eq (hne : wide w t c ≠ wide w s c) (hab : b.1 = a.1) :
    a.1 c.succ = a.1 c.castSucc ∧ a.1 c.castSucc (lo w c) ≠ a.1 c.castSucc (hi w c) := by
  have h₁ := a.2.2 c
  have h₂ := b.2.2 c
  rw [hab] at h₂
  cases hws : wide w s c <;> cases hwt : wide w t c <;> simp_all

/-- **The pigment of the membrane** is the colour at the left position. -/
theorem membranePigment_eq (hoff : ∀ d, d ≠ c → wide w t d = wide w s d)
    (hne : wide w t c ≠ wide w s c)
    (hb : (FoamBetween.membrane hs).bottomPigments y = (levelColouringEquiv w N s a).1)
    (ht : (FoamBetween.membrane hs).topPigments y = (levelColouringEquiv w N t b).1) :
    y.pigments (membraneFan _ _ (Sum.inr (Sum.inr ())) 0) = {a.1 c.castSucc (lo w c)} := by
  have hab := levels_eq_of_membrane hoff hb ht
  obtain ⟨p, hp⟩ := exists_membranePigment hs y
  rw [hp]
  have h := (diagram w).isColourStep_of_membrane y hp
  rw [hb, ht, pieceColour_levelColouringEquiv, pieceColour_levelColouringEquiv, hab] at h
  specialize h (.inr (c, 4)) (a.1 c.castSucc (lo w c))
  rw [thickness_ladder w t c 4, thickness_ladder w s c 4] at h
  simp only [pieceColour, Sum.elim_inr, ladderColour] at h
  cases hws : wide w s c <;> cases hwt : wide w t c <;> simp_all
  all_goals
    split_ifs at h with hp'
    · exact hp'
    · omega

open Classical in
/-- **The colourings of the step.**  For colours allowed in both resolutions there is exactly
one. -/
theorem existsUnique_membraneColouring (hoff : ∀ d, d ≠ c → wide w t d = wide w s d)
    (hne : wide w t c ≠ wide w s c) (a : LevelColouring w N s) (b : LevelColouring w N t)
    (hab : b.1 = a.1) :
    ∃! y : Colouring N (membraneFoam hs),
      (FoamBetween.membrane hs).bottomPigments y = (levelColouringEquiv w N s a).1 ∧
        (FoamBetween.membrane hs).topPigments y = (levelColouringEquiv w N t b).1 := by
  obtain ⟨hkeep, hd⟩ := straight_of_levels_eq hne hab
  obtain ⟨y, hb, ht, hy⟩ := (diagram w).exists_stepColouring (hs := hs)
    (γ := (levelColouringEquiv w N s a).1) (γ' := (levelColouringEquiv w N t b).1)
    (a := a.1 c.castSucc (lo w c)) (isPieceColouring_pieceColour a.2).isColouring
    (isPieceColouring_pieceColour b.2).isColouring (by
      rw [pieceColour_levelColouringEquiv, pieceColour_levelColouringEquiv, hab]
      intro x i
      by_cases hx : (diagram w).IsSquarePiece c x
      · obtain ⟨k, hk, rfl⟩ := hx
        rw [thickness_ladder w t c k, thickness_ladder w s c k]
        simp only [pieceColour, Sum.elim_inr, ladderColour, hkeep]
        cases hws : wide w s c <;> cases hwt : wide w t c
        · exact absurd (hwt.trans hws.symm) hne
        rotate_left 2
        · exact absurd (hwt.trans hws.symm) hne
        all_goals
          rcases eq_or_ne i (a.1 c.castSucc (lo w c)) with rfl | h₁
          · rcases hk with rfl | rfl | rfl | rfl <;> simp [hd]
          · rcases hk with rfl | rfl | rfl | rfl <;> simp [h₁, Ne.symm h₁]
      · rw [pieceColour_eq_of_not_square hoff a.1 hx, pieceThickness_eq_of_not_square hoff hx]
        simp)
  exact ⟨y, ⟨hb, ht⟩, fun y' hy' => membraneColouring_ext hs (hy'.1.trans hb.symm)
    (hy'.2.trans ht.symm) ((membranePigment_eq hoff hne hy'.1 hy'.2).trans hy.symm)⟩

end BraidDrawing

end GlFoam
