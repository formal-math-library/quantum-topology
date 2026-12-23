import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.PieceClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.RaisePieces

/-!
# The maps of the letters on the classes of the pieces of the weight filtration

The maps from the regular sheaf to a piece of the weight filtration of a coloured diagram are
classes of a closed web. For every letter, the map between two pieces is the map between the
cohomology of their webs on these classes, up to a sign. So the hypercohomology of the pieces is a
part of the cohomology of the webs.

## Main definitions

* `FurtherNotions.WebsterWilliamson.letterUnit`: the signs of the maps of the letters.

## Main results

* `FurtherNotions.WebsterWilliamson.sumClass_pieceEquiv_adicArrow`: the maps of the letters.
* `FurtherNotions.WebsterWilliamson.exists_isLevelClasses_adicPiece`: the hypercohomology of the pieces.
-/

open CategoryTheory WebsterWilliamson QuotientStack _root_.StatementNotions.WebsterWilliamson
open Soergel Braid.BraidGroup
open scoped DirectSum

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

/-- The sign of the map of a letter, for a given level. -/
def letterUnit (R : Type*) [CommRing R] {n : ℕ} (μ : Fin n → ℕ) {w : List (Fin (n - 1) × Bool)}
    (t : Fin w.length) (i : ℕ) : Rˣ :=
  if w[t].2 then (-1) ^ (Singular.endColours (w.take t) μ (lo n w[t].1) - i) else 1

section Maps

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin w.length}
  {I J : Levels μ w}

/-- The steps of a letter change its level by one, in the direction of its sign. -/
theorem isStep_iff : I.IsStep t J ↔ ∃ m : Fin (letterSize μ w t),
    IsStep (letterSign w) t m (fun t ↦ (I t : ℕ)) fun t ↦ (J t : ℕ) := by
  have h₁ : (-1 : ℤˣ) ≠ 1 := by decide
  rw [Levels.IsStep]
  obtain hw | hw := Bool.eq_false_or_eq_true w[t].2
  · have hσ : letterSign w t = -1 := if_pos hw
    rw [if_pos hw]
    refine ⟨fun h ↦ ⟨⟨J t, (LevelWebs.lt_maxLevel h).trans_le (min_le_right _ _)⟩,
      .inr ⟨hσ, h.1, rfl⟩, h.2⟩, fun ⟨m, h⟩ ↦ ?_⟩
    obtain ⟨hI, hJ⟩ := (h.eq_or.resolve_left fun h ↦ h₁ (hσ.symm.trans h.1)).2
    exact ⟨hI.trans (congrArg (· + 1) hJ.symm), h.eq_of_ne⟩
  · have hσ : letterSign w t = 1 := if_neg (ne_true_of_eq_false hw)
    rw [if_neg (ne_true_of_eq_false hw)]
    refine ⟨fun h ↦ ⟨⟨I t, (LevelWebs.lt_maxLevel h).trans_le (min_le_right _ _)⟩,
      .inl ⟨hσ, rfl, h.1⟩, fun s hs ↦ (h.2 s hs).symm⟩, fun ⟨m, h⟩ ↦ ?_⟩
    obtain ⟨hI, hJ⟩ := (h.eq_or.resolve_right fun h ↦ h₁ (h.1.symm.trans hσ)).2
    exact ⟨hJ.trans (congrArg (· + 1) hI.symm), fun s hs ↦ (h.eq_of_ne s hs).symm⟩

variable (Z : LevelWebs μ w) {k R : Type} [Field k] [CommRing R] {T : FlagTheory.{w} k R}
  (D : T.PivotImage)

/-- No level falls, if one of them grows by one. -/
theorem le_of_isNext (h : I.IsNext t J) : (fun t ↦ (I t : ℕ)) ≤ fun t ↦ (J t : ℕ) := fun s ↦ by
  obtain rfl | hs := eq_or_ne s t
  exacts [(Nat.le_succ _).trans h.1.ge, (h.2 s hs).ge]

/-- The map of a positive letter, up to the sign. -/
theorem letterUnit_smul_of_eq_true (hw : w[t].2 = true) (h : J.IsNext t I)
    (x : T.H ((Z.web I).stack k)) : letterUnit R μ t (I t) • Z.letterMap D t I J x =
      (-1 : R) ^ (Singular.endColours (w.take t) μ (lo n w[t].1) - I t) • (Z.move h).raise D x := by
  rw [LevelWebs.letterMap, WebsterWilliamson.letterMap, if_pos hw, dif_pos h, letterUnit, if_pos hw,
    Units.smul_def]
  simp

/-- The map of a negative letter. -/
theorem letterUnit_smul_of_eq_false (hw : w[t].2 = false) (h : I.IsNext t J)
    (x : T.H ((Z.web I).stack k)) :
    letterUnit R μ t (I t) • Z.letterMap D t I J x = (Z.move h).lower T x := by
  rw [LevelWebs.letterMap, WebsterWilliamson.letterMap, letterUnit,
    if_neg (ne_true_of_eq_false hw), dif_pos h, if_neg (ne_true_of_eq_false hw), one_smul]

/-- The map of a letter is zero, if the levels do not change by a step of this letter. -/
theorem letterUnit_smul_eq_zero (h : ¬ I.IsStep t J) (x : T.H ((Z.web I).stack k)) :
    letterUnit R μ t (I t) • Z.letterMap D t I J x = 0 := by
  have h₁ : Z.letterMap D t I J = 0 := by
    rw [Levels.IsStep] at h
    rw [LevelWebs.letterMap, WebsterWilliamson.letterMap]
    split_ifs at h ⊢ <;> trivial
  rw [h₁, LinearMap.zero_apply, smul_zero]

end Maps

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}
  {I J : Levels μ w} {t : Fin w.length}
  (hN : ClosedBaseChange (∑ r, μ r) k F ℓ) {ε : ℕ} (hε : ε ≤ 1) {s q : ℤ} (hs : s + ε = 2 * q)

/-- An element up to a sign. -/
theorem eq_smul_of_eq_neg_one_pow_smul {S : QuotientStack k} {x : (c.flagTheory q hε).H S}
    {y : ⨁ n, Piece F ℓ S q ε n} {i : ℕ} (h : x = (-1 : ℤ_[ℓ]) ^ i • y) :
    y = (-1 : ℤ_[ℓ]) ^ i • x := by
  have h₁ : (-1 : ℤ_[ℓ]) ^ i • (-1 : ℤ_[ℓ]) ^ i • y = y := by simp [smul_smul, ← mul_pow]
  exact h₁.symm.trans (congrArg _ h.symm)

section Step

variable {σ : Fin w.length → ℤˣ} {m : Fin (letterSize μ w t)}
  (h : IsStep σ t m (fun t ↦ (I t : ℕ)) fun t ↦ (J t : ℕ)) {r r' : ℕ}
  (hr : Nat.card (EntriesIn (signEntries (letterCorner μ w) (fun t ↦ (I t : ℕ)) σ (-1))) = r)
  (hr' : Nat.card (EntriesIn (signEntries (letterCorner μ w) (fun t ↦ (J t : ℕ)) σ (-1))) = r')
  {a a' b b' : ℤ} (ha : a + r = a') (hb : b + r' = b') (e : b' + stepDegree σ m = a')
  (hI : ∀ t, (I t : ℕ) ≤ letterSize μ w t) (hJ : ∀ t, (J t : ℕ) ≤ letterSize μ w t)
  (x : regularShift F ℓ ((colouredWeb μ w).stack k) s ⟶
    (kernelOver k (injective_letterCorner μ w) σ fun t ↦ (I t : ℕ)).image F ℓ a')

/-- The map of a letter without supports, on the classes for the levels. -/
theorem sumClass_levelEquiv_of_eq_one (ht : σ t = 1) (h' : I.IsNext t J) :
    sumClass hs b (levelEquiv c J s b (levelClass c (injective_letterCorner μ w) hr' hb hJ
        (x ≫ stepArrow c (injective_letterCorner μ w) (letterCorner_edge_col μ w) hN h e))) =
      (LevelWebs.closed.move h').lower (c.flagTheory q hε) (sumClass hs a (levelEquiv c I s a
        (levelClass c (injective_letterCorner μ w) hr ha hI x))) := by
  obtain ⟨hm, -⟩ := (h.eq_or.resolve_right fun h ↦ by simp [ht] at h).2
  have hd : stepDegree σ m = m := if_pos ht
  obtain rfl : r = r' := hr.symm.trans ((congrArg (fun E ↦ Nat.card (EntriesIn E))
    (h.signEntries_eq (κ := letterCorner μ w) (s := -1) (by simp [ht]))).trans hr')
  obtain rfl : b' = a' - (Fin.last (stepDegree σ m) : ℕ) := eq_sub_of_add_eq e
  obtain rfl : b = a - (Fin.last (stepDegree σ m) : ℕ) := by lia
  obtain ⟨y, hy, key⟩ := exists_flagClass_comp_closedRestrict c (injective_letterCorner μ w)
    (letterCorner_edge_col μ w) hN h (b := a) (d := fun i ↦ a - (i : ℕ))
    (fun i ↦ sub_add_cancel _ _) hr hI hJ (d' := fun i ↦ a' - (i : ℕ)) (fun i ↦ sub_add_cancel _ _)
    ht hr' ha (fun i ↦ by lia) (entryOpen_mono fun a ↦ kernelEntries_mono (le_of_isNext h') a) x
  exact (congrArg (fun z ↦ sumClass hs _ (levelEquiv c J s _
    (levelClass c (injective_letterCorner μ w) hr' hb hJ z))) hy.symm).trans
      (lower_levelEquiv c h' hs hε (hm.trans hd.symm) hm.symm key).symm

/-- The map of a letter with supports, on the classes for the levels. -/
theorem sumClass_levelEquiv_of_eq_neg_one (ht : σ t = -1) (h' : J.IsNext t I) :
    sumClass hs b (levelEquiv c J s b (levelClass c (injective_letterCorner μ w) hr' hb hJ
        (x ≫ stepArrow c (injective_letterCorner μ w) (letterCorner_edge_col μ w) hN h e))) =
      (-1 : ℤ_[ℓ]) ^ (Singular.endColours (w.take t) μ (lo n w[t].1) - I t) •
        (LevelWebs.closed.move h').raise (c.coordinateImage q hε).pivotImage (sumClass hs a
          (levelEquiv c I s a (levelClass c (injective_letterCorner μ w) hr ha hI x))) := by
  obtain ⟨hm, hm'⟩ := (h.eq_or.resolve_left fun h ↦ by simp [ht] at h).2
  have hd : stepDegree σ m + 1 + (J t : ℕ) = letterSize μ w t := by
    rw [hm']
    exact ((stepDegree_eq (σ := σ) m).resolve_left fun h ↦ by simp [ht] at h).2
  have hq := h.natCard_signEntries (injective_letterCorner μ w) ht
  rw [hr, hr'] at hq
  obtain rfl : b' = a' - (Fin.last (stepDegree σ m) : ℕ) := eq_sub_of_add_eq e
  obtain rfl : b = a' - r' - (Fin.last (stepDegree σ m) : ℕ) := by lia
  obtain ⟨y, hy, key⟩ := exists_flagClass_comp_closedPair c (injective_letterCorner μ w)
    (letterCorner_edge_col μ w) hN h (b := a' - r') (d := fun i ↦ a' - r' - (i : ℕ))
    (fun i ↦ sub_add_cancel _ _) hr hr' ha hI hJ (d' := fun i ↦ a' - (i : ℕ)) (fun i ↦ by lia)
    (fun i ↦ sub_add_cancel _ _) ht rfl (by lia) x
  have h₁ := eq_smul_of_eq_neg_one_pow_smul c hε (raise_levelEquiv c h' hs hε hm'.symm hd key)
  exact (congrArg (fun z ↦ sumClass hs _ (levelEquiv c J s _
    (levelClass c (injective_letterCorner μ w) hr' hb hJ z))) hy.symm).trans h₁

end Step

variable (x : regularShift F ℓ ((colouredWeb μ w).stack k) s ⟶ adicPiece k F ℓ I)

/-- The map of a positive letter on the classes of the pieces. -/
theorem sumClass_pieceEquiv_of_eq_true (hw : w[t].2 = true) (h : J.IsNext t I) :
    sumClass hs (pieceTwist J) (pieceEquiv J c s (x ≫ adicArrow c hN t I J)) =
      (-1 : ℤ_[ℓ]) ^ (Singular.endColours (w.take t) μ (lo n w[t].1) - I t) •
        (LevelWebs.closed.move h).raise (c.coordinateImage q hε).pivotImage
          (sumClass hs (pieceTwist I) (pieceEquiv I c s x)) := by
  have hs' : ∃ m : Fin (letterSize μ w t), IsStep (letterSign w) t m (fun t ↦ (I t : ℕ))
      fun t ↦ (J t : ℕ) := isStep_iff.1 ((if_pos hw).mpr h)
  obtain ⟨m, hm⟩ := hs'
  exact (congrArg (fun f ↦ sumClass hs (pieceTwist J) (pieceEquiv J c s (x ≫ f)))
    (letterArrow_eq (F := F) (ℓ := ℓ) (injective_letterCorner μ w) c (letterCorner_edge_col μ w) hN
      hm)).trans (sumClass_levelEquiv_of_eq_neg_one c hN hε hs hm (natCard_signEntries I)
        (natCard_signEntries J) (sub_add_cancel _ _) (sub_add_cancel _ _) (levelTwist_add hm)
          (le_letterSize I) (le_letterSize J) x (if_pos hw) h)

/-- The map of a negative letter on the classes of the pieces. -/
theorem sumClass_pieceEquiv_of_eq_false (hw : w[t].2 = false) (h : I.IsNext t J) :
    sumClass hs (pieceTwist J) (pieceEquiv J c s (x ≫ adicArrow c hN t I J)) =
      (LevelWebs.closed.move h).lower (c.flagTheory q hε)
        (sumClass hs (pieceTwist I) (pieceEquiv I c s x)) := by
  have hs' : ∃ m : Fin (letterSize μ w t), IsStep (letterSign w) t m (fun t ↦ (I t : ℕ))
      fun t ↦ (J t : ℕ) := isStep_iff.1 ((if_neg (ne_true_of_eq_false hw)).mpr h)
  obtain ⟨m, hm⟩ := hs'
  exact (congrArg (fun f ↦ sumClass hs (pieceTwist J) (pieceEquiv J c s (x ≫ f)))
    (letterArrow_eq (F := F) (ℓ := ℓ) (injective_letterCorner μ w) c (letterCorner_edge_col μ w) hN
      hm)).trans (sumClass_levelEquiv_of_eq_one c hN hε hs hm (natCard_signEntries I)
        (natCard_signEntries J) (sub_add_cancel _ _) (sub_add_cancel _ _) (levelTwist_add hm)
          (le_letterSize I) (le_letterSize J) x (if_neg (ne_true_of_eq_false hw)) h)

variable (t J) in
/-- **The maps of the letters on the classes of the pieces** are those between the cohomology of the
webs, up to signs. -/
theorem sumClass_pieceEquiv_adicArrow :
    sumClass hs (pieceTwist J) (pieceEquiv J c s (x ≫ adicArrow c hN t I J)) =
      letterUnit ℤ_[ℓ] μ t (I t) • LevelWebs.closed.letterMap (c.coordinateImage q hε).pivotImage
        t I J (sumClass hs (pieceTwist I) (pieceEquiv I c s x)) := by
  by_cases h : I.IsStep t J
  · obtain hw | hw := Bool.eq_false_or_eq_true w[t].2
    · have h' : J.IsNext t I := (if_pos hw).mp h
      exact (sumClass_pieceEquiv_of_eq_true c hN hε hs x hw h').trans
        (letterUnit_smul_of_eq_true LevelWebs.closed (c.coordinateImage q hε).pivotImage hw h'
          _).symm
    · have h' : I.IsNext t J := (if_neg (ne_true_of_eq_false hw)).mp h
      exact (sumClass_pieceEquiv_of_eq_false c hN hε hs x hw h').trans
        (letterUnit_smul_of_eq_false LevelWebs.closed (c.coordinateImage q hε).pivotImage hw h'
          _).symm
  · have h₁ : x ≫ adicArrow c hN t I J = 0 := (congrArg (x ≫ ·) (letterArrow_eq_zero
      (injective_letterCorner μ w) c (letterCorner_edge_col μ w) hN (isStep_iff.not.1 h))).trans
        Limits.comp_zero
    exact ((congrArg (fun z ↦ sumClass hs (pieceTwist J) (pieceEquiv J c s z)) h₁).trans
      ((congrArg (sumClass hs (pieceTwist J)) (map_zero _)).trans (map_zero _))).trans
        (letterUnit_smul_eq_zero LevelWebs.closed (c.coordinateImage q hε).pivotImage h _).symm



/-- **The cohomology of the pieces of a coloured diagram** is a part of the cohomology of the closed
webs. -/
theorem exists_isLevelClasses_adicPiece {j : ℤ} (hj : 2 * q + j = ε) :
    ∃ φ, IsLevelClasses c hN hε (b := q) (j := j) φ (letterUnit (w := w) ℤ_[ℓ] μ) := by
  have hs : -j + ε = 2 * q := by lia
  have hu (t : Fin w.length) (I J : Levels μ w)
      (x : regularShift F ℓ ((colouredWeb μ w).stack k) (-j) ⟶ adicPiece k F ℓ I) :=
    sumClass_pieceEquiv_adicArrow c J t hN hε hs x
  exact exists_isLevelClasses (c := c) (hN := hN) (hε := hε) hs (neg_add_cancel j)
    two_mul_pieceTwist (fun I ↦ pieceEquiv I c (-j)) (letterUnit (w := w) ℤ_[ℓ] μ)
      (fun I ↦ pieceEquiv_regularShiftEnd I c) hu

end FurtherNotions.WebsterWilliamson
