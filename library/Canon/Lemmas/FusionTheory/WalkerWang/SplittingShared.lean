/-
Two ends on one leg of a splitting vertex: their exchange and their fusion.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.BondPair
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingStanding

/-!
# Two ends on one leg

An end with label `t` at the left of a leg, seen from the vertex, beside a standing end with label
`s` on the same leg, is a pair of junctions on that leg (`BondPair.pairVec`). On the root the
standing end is the outer one, on the two upper legs the moving one. So moving one of the two ends
past the other one is the exchange gauge, and the two ends are fused by the gauge against the leg
on the upper legs and by the gauge along it on the root, where the string has to be crossed.

## Main results

* `FusionTheory.SplittingVertex.stand_root_moveSecond`, `stand_fst_moveSecond`,
  `stand_snd_moveSecond`, and the same with `moveFirst`: the exchange.
* `FusionTheory.SplittingVertex.stand_root_fusion`, `stand_fst_fusion`, `stand_snd_fusion`: the
  fusion; `stand_root_fusion_against`, `stand_fst_fusion_along`, `stand_snd_fusion_along`: the
  fusion with the other gauge.
-/

open CategoryTheory MonoidalCategory BraidSlide

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

namespace SplittingVertex

open BondPair

/-- A pair on the first leg as points in the word of the legs. -/
noncomputable def fstWord (X Y A B : T.Obj) : (X ⊗ (Y ⊗ A)) ⊗ B ≅ X ⊗ (Y ⊗ word [A, B]) :=
  α_ X (Y ⊗ A) B ≪≫ whiskerLeftIso X (α_ Y A B ≪≫ whiskerLeftIso Y (whiskerLeftIso A (ρ_ B).symm))

variable {s t e d : M} {F : Frame M}

/-- Two ends on the root are a pair of junctions, the standing one outer. -/
theorem stand_root_eq (j : T.V s e (F .root)) (jt : T.V t d e) (i : T.V (F .fst) (F .snd) d) :
    stand (T := T) .root (F := F) j
        (vec (P := (.root, true)) (⟨d, jt, i⟩ : Tree T t (.root, true) e (F .fst) (F .snd))) =
      pairVec (⟨e, j, jt⟩ : Pairs T s t d (F .root)) ≫
        simpleObj T s ◁ simpleObj T t ◁
          (splitting i ≫ simpleObj T (F .fst) ◁ (ρ_ (simpleObj T (F .snd))).inv) := by
  simp only [stand, vec, vecIso, pairVec, unitEnd, whiskerLeftIso_hom, Iso.symm_hom]
  monoidal

/-- Two ends on the first leg are a pair of junctions, the moving one outer. -/
theorem stand_fst_eq (j : T.V s (F .fst) e) (jt : T.V t e d) (i : T.V d (F .snd) (F .root)) :
    stand (T := T) .fst (F := F) j
        (vec (P := (.fst, true)) (⟨d, jt, i⟩ : Tree T t (.fst, true) (F .root) e (F .snd))) =
      splitting i ≫ pairVec (⟨e, jt, j⟩ : Pairs T t s (F .fst) d) ▷ simpleObj T (F .snd) ≫
        (fstWord (simpleObj T t) (simpleObj T s) (simpleObj T (F .fst))
          (simpleObj T (F .snd))).hom := by
  simp only [stand, vec, vecIso, pairVec, fstWord, unitEnd, gap, Frame.set]
  dsimp [absorb, absorbWord, insLetters, wordMap]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  monoidal

/-- Two ends on the second leg are a pair of junctions, the moving one outer. -/
theorem stand_snd_eq (j : T.V s (F .snd) e) (jt : T.V t e d) (i : T.V (F .fst) d (F .root)) :
    stand (T := T) .snd (F := F) j
        (vec (P := (.snd, true)) (⟨d, jt, i⟩ : Tree T t (.snd, true) (F .root) (F .fst) e)) =
      splitting i ≫ simpleObj T (F .fst) ◁ (pairVec (⟨e, jt, j⟩ : Pairs T t s (F .snd) d) ≫
        simpleObj T t ◁ simpleObj T s ◁ (ρ_ (simpleObj T (F .snd))).inv) := by
  simp only [stand, vec, vecIso, pairVec, unitEnd, gap, Frame.set]
  dsimp [absorb, absorbWord, insLetters, wordMap]
  simp only [whiskerLeftIso_hom, Iso.symm_hom]
  monoidal

/-! ### The exchange -/

section Pass

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- A pass undone is the pass back in the other sense. -/
theorem pass_inv_eq (o : Bool) (S X W : C) : (pass o S X W).inv = (pass (!o) X S W).hom :=
  (((Iso.eq_inv_comp _).2 (pass_cancel (by cases o <;> decide) S X W)).trans
    (Category.comp_id _)).symm

/-- Moving the second end across the first at the front of the word is one exchange. -/
theorem moveSecond_firstHere_zero (o' o : Bool) (S T A A' : C) :
    (moveSecond o' o S T [A, A'] (.firstHere 0) (.secondHere 0)).hom =
      (pass (!o) S T (word [A, A'])).hom := by
  simp [moveSecond, frameInner, place, pass_inv_eq]

/-- Moving the first end across the second at the front of the word is one exchange. -/
theorem moveFirst_firstHere_zero (o o' : Bool) (S T A A' : C) :
    (moveFirst o o' S T [A, A'] (.firstHere 0) (.secondHere 0)).hom =
      (pass o S T (word [A, A'])).hom := by
  simp [moveFirst, frameOuter, place]

/-- Moving the second end back across the first at the front of the word is one exchange. -/
theorem moveSecond_secondHere_zero (o' o : Bool) (S T A A' : C) :
    (moveSecond o' o S T [A, A'] (.secondHere 0) (.firstHere 0)).hom =
      (pass o T S (word [A, A'])).hom := by
  simp [moveSecond, frameInner, place]

/-- Moving the first end back across the second at the front of the word is one exchange. -/
theorem moveFirst_secondHere_zero (o o' : Bool) (S T A A' : C) :
    (moveFirst o o' S T [A, A'] (.secondHere 0) (.firstHere 0)).hom =
      (pass (!o) T S (word [A, A'])).hom := by
  simp [moveFirst, frameOuter, place, pass_inv_eq]

/-- Moving the second end across the first behind the first leg is one exchange beside that leg. -/
theorem moveSecond_behind_secondHere (o' o : Bool) (S T A A' : C) :
    (moveSecond o' o S T [A, A'] (.behind (.secondHere 0)) (.behind (.firstHere 0))).hom =
      A ◁ (pass o T S (word [A'])).hom := by
  simp [moveSecond, frameInner, place]

/-- Moving the first end across the second behind the first leg is one exchange beside that leg. -/
theorem moveFirst_behind_secondHere (o o' : Bool) (S T A A' : C) :
    (moveFirst o o' S T [A, A'] (.behind (.secondHere 0)) (.behind (.firstHere 0))).hom =
      A ◁ (pass (!o) T S (word [A'])).hom := by
  simp [moveFirst, frameOuter, place, pass_inv_eq, ← whiskerLeft_comp_assoc S,
    pass_cancel (show (!o') ≠ o' by cases o' <;> decide),
    pass_cancel (show (!o) ≠ o by cases o <;> decide)]

end Pass

variable (B : T.Braiding)

/-- The word of a pair on the first leg, passed. -/
theorem pass_whiskerRight_fstWord (o : Bool) (X Y A A' : T.Obj) :
    letI := B.braidedCategory
    (pass o X Y A).hom ▷ A' ≫ (fstWord Y X A A').hom =
      (fstWord X Y A A').hom ≫ (pass o X Y (word [A, A'])).hom := by
  let _ := B.braidedCategory
  dsimp only [fstWord]
  simp only [pass, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
  monoidal

/-- Two ends on the root, the standing one passed by the moving one in the sense `!o`. -/
theorem stand_root_pass (o : Bool) (j : T.V s e (F .root)) (jt : T.V t d e)
    (i : T.V (F .fst) (F .snd) d) :
    letI := B.braidedCategory
    stand (T := T) .root (F := F) j
        (vec (P := (.root, true)) (⟨d, jt, i⟩ : Tree T t (.root, true) e (F .fst) (F .snd))) ≫
      (pass o (simpleObj T s) (simpleObj T t)
        (word [simpleObj T (F .fst), simpleObj T (F .snd)])).hom =
      ∑ r : Pairs T t s d (F .root),
        exchangeGauge B o s t d (F .root) ⟨e, j, jt⟩ r • stand (T := T) .root (F := F) r.2.1
          (vec (P := (.root, true))
            (⟨d, r.2.2, i⟩ : Tree T s (.root, true) r.1 (F .fst) (F .snd))) := by
  let _ := B.braidedCategory
  refine ((congrArg (· ≫ _) (stand_root_eq j jt i)).trans ((Category.assoc _ _ _).trans
    ((congrArg (pairVec _ ≫ ·) (pass_naturality o _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (pairVec_comp_pass B o _)).trans (Preadditive.sum_comp _ _ _)))))).trans ?_
  refine Finset.sum_congr rfl fun r _ => (Linear.smul_comp _ _ _ _ _ _).trans ?_
  exact congrArg (_ • ·) (stand_root_eq r.2.1 r.2.2 i).symm

/-- Two ends on the first leg, the moving one passing the standing one in the sense `o`. -/
theorem stand_fst_pass (o : Bool) (j : T.V s (F .fst) e) (jt : T.V t e d)
    (i : T.V d (F .snd) (F .root)) :
    letI := B.braidedCategory
    stand (T := T) .fst (F := F) j
        (vec (P := (.fst, true)) (⟨d, jt, i⟩ : Tree T t (.fst, true) (F .root) e (F .snd))) ≫
      (pass o (simpleObj T t) (simpleObj T s)
        (word [simpleObj T (F .fst), simpleObj T (F .snd)])).hom =
      ∑ r : Pairs T s t (F .fst) d,
        exchangeGauge B o t s (F .fst) d ⟨e, jt, j⟩ r • stand (T := T) .fst (F := F) r.2.2
          (vec (P := (.fst, true))
            (⟨d, r.2.1, i⟩ : Tree T s (.fst, true) (F .root) r.1 (F .snd))) := by
  let _ := B.braidedCategory
  refine ((congrArg (· ≫ _) (stand_fst_eq j jt i)).trans ((Category.assoc _ _ _).trans
    (congrArg (splitting i ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pass_whiskerRight_fstWord B o _ _ _ _).symm).trans
        ((comp_whiskerRight_assoc _ _ _ _).symm.trans
          (congrArg (fun f => f ▷ _ ≫ _) (pairVec_comp_pass B o _)))))))).trans ?_
  simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  exact Finset.sum_congr rfl fun r _ => congrArg (_ • ·) (stand_fst_eq r.2.2 r.2.1 i).symm

/-- Two ends on the second leg, the moving one passing the standing one in the sense `o`. -/
theorem stand_snd_pass (o : Bool) (j : T.V s (F .snd) e) (jt : T.V t e d)
    (i : T.V (F .fst) d (F .root)) :
    letI := B.braidedCategory
    stand (T := T) .snd (F := F) j
        (vec (P := (.snd, true)) (⟨d, jt, i⟩ : Tree T t (.snd, true) (F .root) (F .fst) e)) ≫
      simpleObj T (F .fst) ◁
        (pass o (simpleObj T t) (simpleObj T s) (word [simpleObj T (F .snd)])).hom =
      ∑ r : Pairs T s t (F .snd) d,
        exchangeGauge B o t s (F .snd) d ⟨e, jt, j⟩ r • stand (T := T) .snd (F := F) r.2.2
          (vec (P := (.snd, true))
            (⟨d, r.2.1, i⟩ : Tree T s (.snd, true) (F .root) (F .fst) r.1)) := by
  let _ := B.braidedCategory
  refine ((congrArg (· ≫ _) (stand_snd_eq j jt i)).trans ((Category.assoc _ _ _).trans
    (congrArg (splitting i ≫ ·) ((whiskerLeft_comp _ _ _).symm.trans
      (congrArg (simpleObj T (F .fst) ◁ ·) ((Category.assoc _ _ _).trans
        ((congrArg (pairVec _ ≫ ·) (pass_naturality o _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pairVec_comp_pass B o _)).trans
            (Preadditive.sum_comp _ _ _)))))))))).trans ?_
  simp only [Linear.smul_comp, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
    Preadditive.comp_sum, Linear.comp_smul]
  exact Finset.sum_congr rfl fun r _ => congrArg (_ • ·) (stand_snd_eq r.2.2 r.2.1 i).symm

/-! ### Exchanging two ends by a move -/

/-- Moving the moving end past the other one on the root: the exchange gauge. -/
theorem stand_root_moveSecond (o o' : Bool) (j : T.V s e (F .root)) (jt : T.V t d e)
    (i : T.V (F .fst) (F .snd) d) :
    letI := B.braidedCategory
    stand (T := T) .root (F := F) j
        (vec (P := (.root, true)) (⟨d, jt, i⟩ : Tree T t (.root, true) e (F .fst) (F .snd))) ≫
      (moveSecond o' o (simpleObj T s) (simpleObj T t) [simpleObj T (F .fst), simpleObj T (F .snd)]
        (standSlot .root (gap (.root, true))) (standSlot .root (gap (.root, true))).swap).hom =
      ∑ r : Pairs T t s d (F .root),
        exchangeGauge B (!o) s t d (F .root) ⟨e, j, jt⟩ r • (stand (T := T) .root (F := F) r.2.1
          (vec (P := (.root, true))
            (⟨d, r.2.2, i⟩ : Tree T s (.root, true) r.1 (F .fst) (F .snd))) ≫
          (swapPair (simpleObj T t) (simpleObj T s) (standSlot .root (gap (.root, true)))
            [simpleObj T (F .fst), simpleObj T (F .snd)]).hom) := by
  let _ := B.braidedCategory
  exact (congrArg (_ ≫ ·) (moveSecond_firstHere_zero o' o _ _ _ _)).trans
    ((stand_root_pass B (!o) j jt i).trans (Finset.sum_congr rfl fun r _ => congrArg (_ • ·)
      (Category.comp_id _).symm))

/-- Moving the moving end past the other one on the first leg: the exchange gauge. -/
theorem stand_fst_moveSecond (o o' : Bool) (j : T.V s (F .fst) e) (jt : T.V t e d)
    (i : T.V d (F .snd) (F .root)) :
    letI := B.braidedCategory
    stand (T := T) .fst (F := F) j
        (vec (P := (.fst, true)) (⟨d, jt, i⟩ : Tree T t (.fst, true) (F .root) e (F .snd))) ≫
      (moveSecond o' o (simpleObj T s) (simpleObj T t) [simpleObj T (F .fst), simpleObj T (F .snd)]
        (standSlot .fst (gap (.fst, true))) (standSlot .fst (gap (.fst, true))).swap).hom =
      ∑ r : Pairs T s t (F .fst) d,
        exchangeGauge B o t s (F .fst) d ⟨e, jt, j⟩ r • (stand (T := T) .fst (F := F) r.2.2
          (vec (P := (.fst, true))
            (⟨d, r.2.1, i⟩ : Tree T s (.fst, true) (F .root) r.1 (F .snd))) ≫
          (swapPair (simpleObj T t) (simpleObj T s) (standSlot .fst (gap (.fst, true)))
            [simpleObj T (F .fst), simpleObj T (F .snd)]).hom) := by
  let _ := B.braidedCategory
  exact (congrArg (_ ≫ ·) (moveSecond_secondHere_zero o' o _ _ _ _)).trans
    ((stand_fst_pass B o j jt i).trans (Finset.sum_congr rfl fun r _ => congrArg (_ • ·)
      (Category.comp_id _).symm))

/-- Moving the moving end past the other one on the second leg: the exchange gauge. -/
theorem stand_snd_moveSecond (o o' : Bool) (j : T.V s (F .snd) e) (jt : T.V t e d)
    (i : T.V (F .fst) d (F .root)) :
    letI := B.braidedCategory
    stand (T := T) .snd (F := F) j
        (vec (P := (.snd, true)) (⟨d, jt, i⟩ : Tree T t (.snd, true) (F .root) (F .fst) e)) ≫
      (moveSecond o' o (simpleObj T s) (simpleObj T t) [simpleObj T (F .fst), simpleObj T (F .snd)]
        (standSlot .snd (gap (.snd, true))) (standSlot .snd (gap (.snd, true))).swap).hom =
      ∑ r : Pairs T s t (F .snd) d,
        exchangeGauge B o t s (F .snd) d ⟨e, jt, j⟩ r • (stand (T := T) .snd (F := F) r.2.2
          (vec (P := (.snd, true))
            (⟨d, r.2.1, i⟩ : Tree T s (.snd, true) (F .root) (F .fst) r.1)) ≫
          (swapPair (simpleObj T t) (simpleObj T s) (standSlot .snd (gap (.snd, true)))
            [simpleObj T (F .fst), simpleObj T (F .snd)]).hom) := by
  let _ := B.braidedCategory
  exact (congrArg (_ ≫ ·) (moveSecond_behind_secondHere o' o _ _ _ _)).trans
    ((stand_snd_pass B o j jt i).trans (Finset.sum_congr rfl fun r _ => congrArg (_ • ·)
      ((congrArg (_ ≫ ·) (whiskerLeft_id _ _)).trans (Category.comp_id _)).symm))

/-- Moving the standing end past the other one on the root: the exchange gauge. -/
theorem stand_root_moveFirst (o o' : Bool) (j : T.V s e (F .root)) (jt : T.V t d e)
    (i : T.V (F .fst) (F .snd) d) :
    letI := B.braidedCategory
    stand (T := T) .root (F := F) j
        (vec (P := (.root, true)) (⟨d, jt, i⟩ : Tree T t (.root, true) e (F .fst) (F .snd))) ≫
      (moveFirst o o' (simpleObj T s) (simpleObj T t) [simpleObj T (F .fst), simpleObj T (F .snd)]
        (standSlot .root (gap (.root, true))) (standSlot .root (gap (.root, true))).swap).hom =
      ∑ r : Pairs T t s d (F .root),
        exchangeGauge B o s t d (F .root) ⟨e, j, jt⟩ r • (stand (T := T) .root (F := F) r.2.1
          (vec (P := (.root, true))
            (⟨d, r.2.2, i⟩ : Tree T s (.root, true) r.1 (F .fst) (F .snd))) ≫
          (swapPair (simpleObj T t) (simpleObj T s) (standSlot .root (gap (.root, true)))
            [simpleObj T (F .fst), simpleObj T (F .snd)]).hom) := by
  let _ := B.braidedCategory
  exact (congrArg (_ ≫ ·) (moveFirst_firstHere_zero o o' _ _ _ _)).trans
    ((stand_root_pass B o j jt i).trans (Finset.sum_congr rfl fun r _ => congrArg (_ • ·)
      (Category.comp_id _).symm))

/-- Moving the standing end past the other one on the first leg: the exchange gauge. -/
theorem stand_fst_moveFirst (o o' : Bool) (j : T.V s (F .fst) e) (jt : T.V t e d)
    (i : T.V d (F .snd) (F .root)) :
    letI := B.braidedCategory
    stand (T := T) .fst (F := F) j
        (vec (P := (.fst, true)) (⟨d, jt, i⟩ : Tree T t (.fst, true) (F .root) e (F .snd))) ≫
      (moveFirst o o' (simpleObj T s) (simpleObj T t) [simpleObj T (F .fst), simpleObj T (F .snd)]
        (standSlot .fst (gap (.fst, true))) (standSlot .fst (gap (.fst, true))).swap).hom =
      ∑ r : Pairs T s t (F .fst) d,
        exchangeGauge B (!o) t s (F .fst) d ⟨e, jt, j⟩ r • (stand (T := T) .fst (F := F) r.2.2
          (vec (P := (.fst, true))
            (⟨d, r.2.1, i⟩ : Tree T s (.fst, true) (F .root) r.1 (F .snd))) ≫
          (swapPair (simpleObj T t) (simpleObj T s) (standSlot .fst (gap (.fst, true)))
            [simpleObj T (F .fst), simpleObj T (F .snd)]).hom) := by
  let _ := B.braidedCategory
  exact (congrArg (_ ≫ ·) (moveFirst_secondHere_zero o o' _ _ _ _)).trans
    ((stand_fst_pass B (!o) j jt i).trans (Finset.sum_congr rfl fun r _ => congrArg (_ • ·)
      (Category.comp_id _).symm))

/-- Moving the standing end past the other one on the second leg: the exchange gauge. -/
theorem stand_snd_moveFirst (o o' : Bool) (j : T.V s (F .snd) e) (jt : T.V t e d)
    (i : T.V (F .fst) d (F .root)) :
    letI := B.braidedCategory
    stand (T := T) .snd (F := F) j
        (vec (P := (.snd, true)) (⟨d, jt, i⟩ : Tree T t (.snd, true) (F .root) (F .fst) e)) ≫
      (moveFirst o o' (simpleObj T s) (simpleObj T t) [simpleObj T (F .fst), simpleObj T (F .snd)]
        (standSlot .snd (gap (.snd, true))) (standSlot .snd (gap (.snd, true))).swap).hom =
      ∑ r : Pairs T s t (F .snd) d,
        exchangeGauge B (!o) t s (F .snd) d ⟨e, jt, j⟩ r • (stand (T := T) .snd (F := F) r.2.2
          (vec (P := (.snd, true))
            (⟨d, r.2.1, i⟩ : Tree T s (.snd, true) (F .root) (F .fst) r.1)) ≫
          (swapPair (simpleObj T t) (simpleObj T s) (standSlot .snd (gap (.snd, true)))
            [simpleObj T (F .fst), simpleObj T (F .snd)]).hom) := by
  let _ := B.braidedCategory
  exact (congrArg (_ ≫ ·) (moveFirst_behind_secondHere o o' _ _ _ _)).trans
    ((stand_snd_pass B (!o) j jt i).trans (Finset.sum_congr rfl fun r _ => congrArg (_ • ·)
      ((congrArg (_ ≫ ·) (whiskerLeft_id _ _)).trans (Category.comp_id _)).symm))

/-! ### Fusing two ends -/

/-- Two ends on the root in one fused end, crossed in the sense `!o`: the gauge along the edge. -/
theorem stand_root_fusion (o : Bool) (j : T.V s e (F .root)) (jt : T.V t d e)
    (i : T.V (F .fst) (F .snd) d) :
    letI := B.braidedCategory
    stand (T := T) .root (F := F) j
        (vec (P := (.root, true)) (⟨d, jt, i⟩ : Tree T t (.root, true) e (F .fst) (F .snd))) =
      ∑ l : Fusions T t s d (F .root),
        gaugeAlong B o s t d (F .root) ⟨e, j, jt⟩ l • (vec (P := (.root, true))
            (⟨d, l.2.2, i⟩ : Tree T l.1 (.root, true) (F .root) (F .fst) (F .snd)) ≫
          insMap (splitting l.2.1 ≫ (crossing (!o) (simpleObj T t) (simpleObj T s)).hom)
            [simpleObj T (F .fst), simpleObj T (F .snd)] 0 ≫
          (blockSplit (simpleObj T s) (simpleObj T t) 0
            [simpleObj T (F .fst), simpleObj T (F .snd)]).hom) := by
  let _ := B.braidedCategory
  refine (stand_root_eq j jt i).trans ((congrArg (· ≫ _) (pairVec_eq_along B o _)).trans
    ((Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun l _ =>
      (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (_ • ·) ?_))))
  obtain ⟨w, al, k⟩ := l
  simp only [fuseVec, pass, vec, vecIso, unitEnd, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  dsimp [insMap, blockSplit]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight,
    ← associator_naturality_right, ← whisker_exchange_assoc]
  monoidal

/-- Two ends on the first leg in one fused end: the gauge against the edge. -/
theorem stand_fst_fusion (j : T.V s (F .fst) e) (jt : T.V t e d)
    (i : T.V d (F .snd) (F .root)) :
    stand (T := T) .fst (F := F) j
        (vec (P := (.fst, true)) (⟨d, jt, i⟩ : Tree T t (.fst, true) (F .root) e (F .snd))) =
      ∑ l : Fusions T t s (F .fst) d,
        gaugeAgainst T t s (F .fst) d ⟨e, jt, j⟩ l • (vec (P := (.fst, true))
            (⟨d, l.2.2, i⟩ : Tree T l.1 (.fst, true) (F .root) (F .fst) (F .snd)) ≫
          insMap (splitting l.2.1) [simpleObj T (F .fst), simpleObj T (F .snd)] 0 ≫
          (blockSplit (simpleObj T t) (simpleObj T s) 0
            [simpleObj T (F .fst), simpleObj T (F .snd)]).hom ≫
          (swapAdj (simpleObj T s) (simpleObj T t) 0
            [simpleObj T (F .fst), simpleObj T (F .snd)]).hom) := by
  refine (stand_fst_eq j jt i).trans ((congrArg (fun f => splitting i ≫ f ▷ _ ≫ _)
    (pairVec_eq_against _)).trans ?_)
  simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  refine Finset.sum_congr rfl fun l _ => congrArg (_ • ·) ?_
  obtain ⟨w, al, k⟩ := l
  simp only [fuseVec, vec, vecIso, fstWord, unitEnd, gap]
  dsimp [insMap, blockSplit, swapAdj]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  monoidal

/-- Two ends on the second leg in one fused end: the gauge against the edge. -/
theorem stand_snd_fusion (j : T.V s (F .snd) e) (jt : T.V t e d)
    (i : T.V (F .fst) d (F .root)) :
    stand (T := T) .snd (F := F) j
        (vec (P := (.snd, true)) (⟨d, jt, i⟩ : Tree T t (.snd, true) (F .root) (F .fst) e)) =
      ∑ l : Fusions T t s (F .snd) d,
        gaugeAgainst T t s (F .snd) d ⟨e, jt, j⟩ l • (vec (P := (.snd, true))
            (⟨d, l.2.2, i⟩ : Tree T l.1 (.snd, true) (F .root) (F .fst) (F .snd)) ≫
          insMap (splitting l.2.1) [simpleObj T (F .fst), simpleObj T (F .snd)] 1 ≫
          (blockSplit (simpleObj T t) (simpleObj T s) 1
            [simpleObj T (F .fst), simpleObj T (F .snd)]).hom ≫
          (swapAdj (simpleObj T s) (simpleObj T t) 1
            [simpleObj T (F .fst), simpleObj T (F .snd)]).hom) := by
  refine (stand_snd_eq j jt i).trans ((congrArg (fun f => splitting i ≫ _ ◁ (f ≫ _))
    (pairVec_eq_against _)).trans ?_)
  simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  refine Finset.sum_congr rfl fun l _ => congrArg (_ • ·) ?_
  obtain ⟨w, al, k⟩ := l
  simp only [fuseVec, vec, vecIso, unitEnd]
  dsimp [insMap, blockSplit, swapAdj]
  simp only [Iso.symm_hom, whiskerLeftIso_hom, Iso.refl_hom]
  monoidal

/-- Two ends on the root in one fused end, the standing one first: the gauge against the edge. -/
theorem stand_root_fusion_against (j : T.V s e (F .root)) (jt : T.V t d e)
    (i : T.V (F .fst) (F .snd) d) :
    stand (T := T) .root (F := F) j
        (vec (P := (.root, true)) (⟨d, jt, i⟩ : Tree T t (.root, true) e (F .fst) (F .snd))) =
      ∑ l : Fusions T s t d (F .root),
        gaugeAgainst T s t d (F .root) ⟨e, j, jt⟩ l • (vec (P := (.root, true))
            (⟨d, l.2.2, i⟩ : Tree T l.1 (.root, true) (F .root) (F .fst) (F .snd)) ≫
          insMap (splitting l.2.1) [simpleObj T (F .fst), simpleObj T (F .snd)] 0 ≫
          (blockSplit (simpleObj T s) (simpleObj T t) 0
            [simpleObj T (F .fst), simpleObj T (F .snd)]).hom) := by
  refine (stand_root_eq j jt i).trans ((congrArg (· ≫ _) (pairVec_eq_against _)).trans
    ((Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun l _ =>
      (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (_ • ·) ?_))))
  obtain ⟨w, al, k⟩ := l
  simp only [fuseVec, vec, vecIso, unitEnd, whiskerLeftIso_hom, Iso.symm_hom]
  dsimp [insMap, blockSplit]
  simp only [Category.assoc, ← associator_naturality_right, ← whisker_exchange_assoc]
  monoidal

/-- Two ends on the first leg in one fused end, crossed in the sense `!o`: the gauge along the
edge. -/
theorem stand_fst_fusion_along (o : Bool) (j : T.V s (F .fst) e) (jt : T.V t e d)
    (i : T.V d (F .snd) (F .root)) :
    letI := B.braidedCategory
    stand (T := T) .fst (F := F) j
        (vec (P := (.fst, true)) (⟨d, jt, i⟩ : Tree T t (.fst, true) (F .root) e (F .snd))) =
      ∑ l : Fusions T s t (F .fst) d,
        gaugeAlong B o t s (F .fst) d ⟨e, jt, j⟩ l • (vec (P := (.fst, true))
            (⟨d, l.2.2, i⟩ : Tree T l.1 (.fst, true) (F .root) (F .fst) (F .snd)) ≫
          insMap (splitting l.2.1 ≫ (crossing (!o) (simpleObj T s) (simpleObj T t)).hom)
            [simpleObj T (F .fst), simpleObj T (F .snd)] 0 ≫
          (blockSplit (simpleObj T t) (simpleObj T s) 0
            [simpleObj T (F .fst), simpleObj T (F .snd)]).hom ≫
          (swapAdj (simpleObj T s) (simpleObj T t) 0
            [simpleObj T (F .fst), simpleObj T (F .snd)]).hom) := by
  let _ := B.braidedCategory
  refine (stand_fst_eq j jt i).trans ((congrArg (fun f => splitting i ≫ f ▷ _ ≫ _)
    (pairVec_eq_along B o _)).trans ?_)
  simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  refine Finset.sum_congr rfl fun l _ => congrArg (_ • ·) ?_
  obtain ⟨w, al, k⟩ := l
  simp only [fuseVec, pass, vec, vecIso, fstWord, unitEnd, gap]
  dsimp [insMap, blockSplit, swapAdj]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  monoidal

/-- Two ends on the second leg in one fused end, crossed in the sense `!o`: the gauge along the
edge. -/
theorem stand_snd_fusion_along (o : Bool) (j : T.V s (F .snd) e) (jt : T.V t e d)
    (i : T.V (F .fst) d (F .root)) :
    letI := B.braidedCategory
    stand (T := T) .snd (F := F) j
        (vec (P := (.snd, true)) (⟨d, jt, i⟩ : Tree T t (.snd, true) (F .root) (F .fst) e)) =
      ∑ l : Fusions T s t (F .snd) d,
        gaugeAlong B o t s (F .snd) d ⟨e, jt, j⟩ l • (vec (P := (.snd, true))
            (⟨d, l.2.2, i⟩ : Tree T l.1 (.snd, true) (F .root) (F .fst) (F .snd)) ≫
          insMap (splitting l.2.1 ≫ (crossing (!o) (simpleObj T s) (simpleObj T t)).hom)
            [simpleObj T (F .fst), simpleObj T (F .snd)] 1 ≫
          (blockSplit (simpleObj T t) (simpleObj T s) 1
            [simpleObj T (F .fst), simpleObj T (F .snd)]).hom ≫
          (swapAdj (simpleObj T s) (simpleObj T t) 1
            [simpleObj T (F .fst), simpleObj T (F .snd)]).hom) := by
  let _ := B.braidedCategory
  refine (stand_snd_eq j jt i).trans ((congrArg (fun f => splitting i ≫ _ ◁ (f ≫ _))
    (pairVec_eq_along B o _)).trans ?_)
  simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  refine Finset.sum_congr rfl fun l _ => congrArg (_ • ·) ?_
  obtain ⟨w, al, k⟩ := l
  simp only [fuseVec, pass, vec, vecIso, unitEnd, gap]
  dsimp [insMap, blockSplit, swapAdj]
  simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom]
  monoidal

end SplittingVertex

end FusionTheory
