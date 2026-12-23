/-
The seam crossings of merges between travelling strands.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.LocalSeam
import Canon.Lemmas.FoamCategories.BulletClosed.SpreadWeight
import Canon.Lemmas.FoamCategories.BulletClosed.ThinTravel

/-!
# A strand of label one behind a travelling strand

A strand of label `1` stands next to a strand `b`.  Either both travel to the left through zeros
one after the other, or they merge and travel together.  The seam crossings of the two merges
come from diagrams between the two words.

* `FoamCat.travelMerge_congr`: the retraction only sees the labels that are not `0`.
* `FoamCat.seamTravel_weights`: the two words.
* `FoamCat.fromDiagram_seamTravel`: the diagrams.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- The retraction of a travelling strand only sees the labels to the right that are not `0`. -/
theorem travelMerge_congr {R R' : List ℕ} (h : eraseZeros R = eraseZeros R') :
    ∀ (j : ℕ) (P : List ℕ) (A b : ℕ), travelMerge k R P A b j = travelMerge k R' P A b j ∧
      travelSplit k R P A b j = travelSplit k R' P A b j
  | 0, P, A, b => by
    simp only [travelMerge, travelSplit, thickMerge_congr P A h,
      (thickSplit_congr P A h b 0).1, (thickSplit_congr P A h b 0).2, and_self]
  | j + 1, P, A, b => by
    have h' : eraseZeros (List.replicate (j + 1) 0 ++ R) =
        eraseZeros (List.replicate (j + 1) 0 ++ R') := by rw [eraseZeros_append, h, eraseZeros_append]
    simp only [travelMerge, travelSplit, thickMerge_congr P A h', (thickSplit_congr P A h' b 0).1,
      (thickSplit_congr P A h' b 0).2, (travelMerge_congr h j (P ++ [A]) 0 b).1,
      (travelMerge_congr h j (P ++ [A]) 0 b).2, and_self]

variable {j : ℕ} {P : List ℕ} {A b : ℕ} {R : List ℕ} {lam : Fin m → ℤ}

/-- The two words of a strand behind a travelling strand. -/
theorem seamTravel_weights (h : IsBounded n lam)
    (hd : labels lam = P ++ A :: (List.replicate j 0 ++ b :: 1 :: R)) (hA : A + b + 1 ≤ n) :
    WordBounded n (travelWord m P.length 1 (j + 1) ++ travelWord m P.length b j) lam ∧
      WordBounded n (travelWord m P.length (b + 1) j ++ blockAt m (P.length + j + 1) 1) lam ∧
      wordAct (act (glRoot m)) (travelWord m P.length 1 (j + 1) ++ travelWord m P.length b j) lam =
        wordAct (act (glRoot m)) (travelWord m P.length (b + 1) j ++
          blockAt m (P.length + j + 1) 1) lam ∧
      rungWord n (travelWord m P.length 1 (j + 1) ++ travelWord m P.length b j) lam =
        mergeWord P (A + b) 1 ++ travelLadder P A b j ∧
      rungWord n (travelWord m P.length (b + 1) j ++ blockAt m (P.length + j + 1) 1) lam =
        travelLadder P A (b + 1) j ++ mergeWord (P ++ [A]) b 1 := by
  obtain ⟨-, w₁, l₁, r₁⟩ := travelWord_spec (n := n) (j := j) (P := P) (A := A) (b := b)
    (R := 1 :: R) h hd (by omega)
  obtain ⟨-, w₂, l₂, r₂⟩ := travelWord_spec (n := n) (j := j + 1) (P := P) (A := A + b) (b := 1)
    (R := R) w₁.target l₁ (by omega)
  have hlt : P.length + j + 1 < m - 1 := by
    have e := congrArg List.length hd
    simp [labels] at e
    omega
  obtain ⟨w₃, -, l₃, r₃⟩ := rungWord_replicate_of_cut (n := n) (i := ⟨P.length + j + 1, hlt⟩)
    (L := P ++ A :: List.replicate j 0) (by simp; omega) (r := 1) (f := 0) (A := b) (R := R) h
    (by rw [hd]; simp) (by omega)
  have hq : blockAt m (P.length + j + 1) 1 = List.replicate 1 (1, ⟨P.length + j + 1, hlt⟩) := by
    rw [blockAt, dif_pos hlt]
  obtain ⟨-, w₄, l₄, r₄⟩ := travelWord_spec (n := n) (j := j) (P := P) (A := A) (b := b + 1)
    (R := 0 :: R) w₃.target (by rw [l₃]; simp) (by omega)
  refine ⟨(Translation.good_append _ _).2 ⟨w₁, w₂⟩,
    hq ▸ (Translation.good_append _ _).2 ⟨w₃, w₄⟩, ?_, ?_, ?_⟩
  · rw [hq, wordAct_append, wordAct_append]
    refine eq_of_labels_eq w₂.target w₄.target ?_
    rw [l₂, l₄, List.replicate_succ' (n := j + 1), ← Nat.add_assoc]
    simp
  · rw [rungWord_append, r₁, r₂, (travel_one (k := ℤ) (R := R) (j + 1) P (A + b)).1]
  · rw [hq, rungWord_append, r₃, r₄, ladder, eRung_full, Nat.add_zero]
    simp only [ladder, List.append_nil, Nat.add_zero]
    rw [show mergeWord (P ++ A :: List.replicate j 0) b 1 = mergeWord (P ++ [A]) b 1 by
      simp [mergeWord, eraseZeros, List.filter_cons]]

/-- A seam crossing of merges with an empty first edge is the identity. -/
theorem mergeSeams_zero (L : List ℕ) (b : ℕ) (R : List ℕ) (hb : b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [b, 1] ++ R))) (mergeWord L b 1) (mergeWord L b 1)
        (mergeCoassoc k L 0 b 1 R) 1 ∧
      FoamEq k n (some (eraseZeros (L ++ [b, 1] ++ R))) (mergeWord L b 1) (mergeWord L b 1)
        (mergeAssoc k L 0 b 1 R) 1 := by
  have z := (isWebAdjoint_split (k := k) (n := n) L b 1 R hb).zigzag_right
  have e : ∀ π, pieceCell k (L ++ [0]) π R = pieceCell k L π R := fun π =>
    pieceCell_congr π (by simp [eraseZeros]) rfl
  have e' : mergeWord (L ++ [0]) b 1 = mergeWord L b 1 ∧
      splitWord (L ++ [0]) b 1 = splitWord L b 1 := by
    simp [mergeWord, splitWord, eraseZeros]
  constructor <;>
  · simp only [mergeCoassoc, mergeAssoc, placed, pieceCell_eq_one _ _ (π := .cup 0 (b + 1))
      (by simp [FoamPiece.labels]), pieceCell_eq_one _ _ (π := .cup 0 b)
      (by simp [FoamPiece.labels]), pieceCell_eq_one _ _ (π := .coassoc 0 b 1)
      (by simp [FoamPiece.labels]), pieceCell_eq_one _ _ (π := .assoc 0 b 1)
      (by simp [FoamPiece.labels]), pieceCell_eq_one _ _ (π := .unzip 0 b)
      (by simp [FoamPiece.labels]), pieceCell_eq_one _ _ (π := .unzip 0 (b + 1))
      (by simp [FoamPiece.labels]), mergeLeft, mergeRight, e, e'.1, e'.2, zero_add,
      mergeWord_eq_nil _ 0 b (Or.inl rfl), mergeWord_eq_nil _ 0 (b + 1) (Or.inl rfl),
      splitWord_eq_nil _ 0 b (Or.inl rfl), splitWord_eq_nil _ 0 (b + 1) (Or.inl rfl), map_one,
      one_mul, mul_one, List.nil_append, List.append_nil]
    exact z

/-- One more step of the travelling strands: the composite of the foam of a block and the foams
of the travelling strands above it. -/
theorem seamTravel_step (j : ℕ) (P : List ℕ) (A b : ℕ) (R : List ℕ) (hA : A + b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (P ++ [A, b, 1] ++ R)))
        (mergeWord P (A + b) 1 ++ travelLadder P A b (j + 1))
        (travelLadder P A (b + 1) (j + 1) ++ mergeWord (P ++ [A]) b 1)
        (whisk k (mergeWord P (A + b) 1) [] (travelMerge k (1 :: R) P A b (j + 1)) *
            mergeCoassoc k P A b 1 R *
          whisk k [] (mergeWord (P ++ [A]) b 1) (travelSplit k R P A (b + 1) (j + 1)))
        (whisk k [] (travelLadder (P ++ [A]) 0 b j)
            (whisk k (mergeWord P (A + b) 1) [] (thickMerge k P A (1 :: R) b 0) *
              mergeCoassoc k P A b 1 R *
              whisk k [] (mergeWord (P ++ [A]) b 1)
                (thickSplit k P A R (b + 1) 0 * ladderStair k P A R (b + 1) 0)) *
          whisk k (ladder P A (b + 1) 0) []
            (whisk k (mergeWord (P ++ [A]) b 1) [] (travelMerge k (1 :: R) (P ++ [A]) 0 b j) *
              whisk k [] (mergeWord (P ++ [A]) b 1)
                (travelSplit k R (P ++ [A]) 0 (b + 1) j))) ∧
      FoamEq k n (some (eraseZeros (P ++ [A, b, 1] ++ R)))
        (travelLadder P A (b + 1) (j + 1) ++ mergeWord (P ++ [A]) b 1)
        (mergeWord P (A + b) 1 ++ travelLadder P A b (j + 1))
        (whisk k [] (mergeWord (P ++ [A]) b 1) (travelMerge k R P A (b + 1) (j + 1)) *
            mergeAssoc k P A b 1 R *
          whisk k (mergeWord P (A + b) 1) [] (travelSplit k (1 :: R) P A b (j + 1)))
        (whisk k (ladder P A (b + 1) 0) []
            (whisk k [] (mergeWord (P ++ [A]) b 1) (travelMerge k R (P ++ [A]) 0 (b + 1) j) *
              whisk k (mergeWord (P ++ [A]) b 1) [] (travelSplit k (1 :: R) (P ++ [A]) 0 b j)) *
          whisk k [] (travelLadder (P ++ [A]) 0 b j)
            (whisk k [] (mergeWord (P ++ [A]) b 1) (thickMerge k P A R (b + 1) 0) *
              mergeAssoc k P A b 1 R *
              whisk k (mergeWord P (A + b) 1) []
                (thickSplit k P A (1 :: R) b 0 * ladderStair k P A (1 :: R) b 0))) := by
  set o := some (eraseZeros (P ++ [A, b, 1] ++ R)) with ho
  set mA := mergeWord P (A + b) 1 with hmA
  set mB := mergeWord (P ++ [A]) b 1 with hmB
  set lad := ladder P A b 0 with hlad
  set lad' := ladder P A (b + 1) 0 with hlad'
  set tl := travelLadder (P ++ [A]) 0 b j with htl
  set tl' := travelLadder (P ++ [A]) 0 (b + 1) j with htl'
  have eZ : ∀ R₁, eraseZeros (List.replicate (j + 1) 0 ++ R₁) = eraseZeros R₁ := fun R₁ => by
    simp [eraseZeros]
  have hB : wordAct (webAct n) mB o = some (eraseZeros (P ++ [A, b + 1] ++ R)) :=
    (wordAct_twoMerges P A b R hA).2
  have ho₁ : o = ladderLabels P A b 0 (1 :: R) := by simp [ho, ladderLabels]
  have hB₁ : wordAct (webAct n) mB o = ladderLabels P A (b + 1) 0 R := by
    rw [hB]; simp [ladderLabels]
  obtain ⟨tm, ts⟩ := travel_mem (k := k) (n := n) (R := 1 :: R) (j := j) (P := P ++ [A]) (A := 0)
    (b := b) (by omega)
  obtain ⟨-, ts'⟩ := travel_mem (k := k) (n := n) (R := R) (j := j) (P := P ++ [A]) (A := 0)
    (b := b + 1) (by omega)
  rw [mergeWord_eq_nil _ _ _ (Or.inl rfl), (eraseZeros_travel P A b 0).1,
    show some (eraseZeros (P ++ [A, b] ++ 1 :: R)) = o by simp [ho]] at tm ts
  rw [mergeWord_eq_nil _ _ _ (Or.inl rfl), (eraseZeros_travel P A (b + 1) 0).1] at ts'
  have hlt : wordAct (webAct n) tl o = o := by
    have e := wordAct_travelLadder (n := n) (R := 1 :: R) (j := j) (P := P ++ [A]) (A := 0) (b := b)
      (by omega)
    rw [(eraseZeros_travel P A b 0).1,
      show some (eraseZeros (P ++ [A, b] ++ 1 :: R)) = o by simp [ho], zero_add,
      show some (eraseZeros (P ++ [A] ++ [b] ++ 1 :: R)) = o by simp [ho]] at e
    exact e
  have mM : whisk k mA [] (thickMerge k P A (1 :: R) b 0) ∈
      foamCells k n o (mA ++ lad) (mA ++ mergeWord P A b) :=
    whisk_mem _ _ (thickMerge_mem (by omega) (by omega)) (by rw [wordAct_nil, ho₁]) (by simp [lad])
      (by simp [eRung_full])
  have mS : whisk k mA [] (thickSplit k P A (1 :: R) b 0 * ladderStair k P A (1 :: R) b 0) ∈
      foamCells k n o (mA ++ mergeWord P A b) (mA ++ lad) :=
    whisk_mem _ _ (mul_mem_cells (thickSplit_mem (by omega) (by omega))
      (ladderStair_mem (by omega))) (by rw [wordAct_nil, ho₁]) (by simp [eRung_full]) (by simp [lad])
  have mM' : whisk k [] mB (thickMerge k P A R (b + 1) 0) ∈
      foamCells k n o (lad' ++ mB) (mergeWord P A (b + 1) ++ mB) :=
    whisk_mem _ _ (thickMerge_mem (by omega) (by omega)) hB₁ (by simp [lad'])
      (by simp [eRung_full])
  have mS' : whisk k [] mB (thickSplit k P A R (b + 1) 0 * ladderStair k P A R (b + 1) 0) ∈
      foamCells k n o (mergeWord P A (b + 1) ++ mB) (lad' ++ mB) :=
    whisk_mem _ _ (mul_mem_cells (thickSplit_mem (by omega) (by omega))
      (ladderStair_mem (by omega))) hB₁ (by simp [eRung_full]) (by simp [lad'])
  have mD := mul_mem_cells (mul_mem_cells mM (mergeCoassoc_mem P A b 1 R hA)) mS'
  have mU := mul_mem_cells (mul_mem_cells mM' (mergeAssoc_mem P A b 1 R hA)) mS
  have exD : FoamEq k n o (mA ++ lad ++ tl) (lad' ++ mB ++ []) _ _ := FoamEq.exchange tm hlt mD
  have exU : FoamEq k n o (lad' ++ mB ++ []) (mA ++ lad ++ tl) _ _ :=
    FoamEq.exchange ts (wordAct_nil ..) mU
  have g : whisk k lad' mB (travelSplit k R (P ++ [A]) 0 (b + 1) j) ∈
      foamCells k n o (lad' ++ mB) (lad' ++ (tl' ++ mB)) :=
    whisk_mem _ _ ts' hB (by simp) (by simp [tl'])
  obtain ⟨tm', -⟩ := travel_mem (k := k) (n := n) (R := R) (j := j) (P := P ++ [A]) (A := 0)
    (b := b + 1) (by omega)
  rw [mergeWord_eq_nil _ _ _ (Or.inl rfl), (eraseZeros_travel P A (b + 1) 0).1] at tm'
  have g' : whisk k lad' mB (travelMerge k R (P ++ [A]) 0 (b + 1) j) ∈
      foamCells k n o (lad' ++ (tl' ++ mB)) (lad' ++ mB) :=
    whisk_mem _ _ tm' hB (by simp [tl']) (by simp)
  have e₁ := exD.mul_right (by simpa using g)
  have e₂ := FoamEq.mul_left g' (by simpa using exU)
  simp only [travelMerge, travelSplit, thickMerge_congr P A (eZ (1 :: R)),
    thickMerge_congr P A (eZ R), (thickSplit_congr P A (eZ (1 :: R)) b 0).1,
    (thickSplit_congr P A (eZ (1 :: R)) b 0).2, (thickSplit_congr P A (eZ R) (b + 1) 0).1,
    (thickSplit_congr P A (eZ R) (b + 1) 0).2, travelLadder, hmA, hmB, hlad, hlad', htl, htl',
    map_mul, whisk_whisk, whisk_nil, List.append_nil, List.nil_append, List.append_assoc,
    mul_assoc] at e₁ e₂ ⊢
  exact ⟨e₁.symm, e₂⟩

/-- **The seam crossings between travelling strands** come from diagrams, both ways. -/
theorem fromDiagram_seamTravel : ∀ {j : ℕ} {P : List ℕ} {A : ℕ} {lam : Fin m → ℤ},
    IsBounded n lam → labels lam = P ++ A :: (List.replicate j 0 ++ b :: 1 :: R) → 0 < b →
    A + b + 1 ≤ n →
    FromDiagram k n lam (travelWord m P.length 1 (j + 1) ++ travelWord m P.length b j)
        (travelWord m P.length (b + 1) j ++ blockAt m (P.length + j + 1) 1)
        (PresentedBicategory.whisk k (mergeWord P (A + b) 1) []
            (travelMerge k (1 :: R) P A b j) * mergeCoassoc k P A b 1 R *
          PresentedBicategory.whisk k [] (mergeWord (P ++ [A]) b 1)
            (travelSplit k R P A (b + 1) j)) ∧
      FromDiagram k n lam (travelWord m P.length (b + 1) j ++ blockAt m (P.length + j + 1) 1)
        (travelWord m P.length 1 (j + 1) ++ travelWord m P.length b j)
        (PresentedBicategory.whisk k [] (mergeWord (P ++ [A]) b 1)
            (travelMerge k R P A (b + 1) j) * mergeAssoc k P A b 1 R *
          PresentedBicategory.whisk k (mergeWord P (A + b) 1) []
            (travelSplit k (1 :: R) P A b j))
  | 0, P, A, lam, h, hd, hb, hA => by
    have hlt : P.length + 1 < m - 1 := by
      have e := congrArg List.length hd
      simp [labels] at e
      omega
    have e := fromDiagram_localSeam (k := k) (i := ⟨P.length, by omega⟩)
      (j := ⟨P.length + 1, hlt⟩) (L := P) rfl rfl h (by simpa using hd) hb hA
    simpa [travelWord, blockAt, show P.length < m - 1 by omega, hlt, travelMerge, travelSplit,
      List.replicate_one] using e
  | j + 1, P, A, lam, h, hd, hb, hA => by
    have hlt : P.length + j + 2 < m - 1 := by
      have e := congrArg List.length hd
      simp [labels] at e
      omega
    set i : Fin (m - 1) := ⟨P.length, by omega⟩
    set i' : Fin (m - 1) := ⟨P.length + 1, by omega⟩
    have hd' : labels lam = P ++ [A] ++ 0 :: (List.replicate j 0 ++ b :: 1 :: R) := by
      rw [hd]; simp [List.replicate_succ]
    obtain ⟨ihd, ihu⟩ := fromDiagram_seamTravel (j := j) (P := P ++ [A]) (A := 0) h hd' hb
      (by omega)
    obtain ⟨-, -, hlr, hrl, hrr⟩ := seamTravel_weights (j := j) (P := P ++ [A]) (A := 0) h hd'
      (by omega)
    obtain ⟨-, -, -, hxl, hxr⟩ := seamTravel_weights (j := j + 1) (P := P) (A := A) h hd hA
    simp only [List.length_append, List.length_singleton,
      show P.length + 1 + j + 1 = P.length + (j + 1) + 1 by omega] at ihd ihu hlr hrl hrr
    -- the strand of `b` has moved, then the thin one
    obtain ⟨-, wb, lb, rb⟩ := travelWord_spec (n := n) (j := j) (P := P ++ [A]) (A := 0) (b := b)
      (R := 1 :: R) h hd' (by omega)
    rw [List.length_append, List.length_singleton] at wb lb rb
    set Bb := travelWord m (P.length + 1) b j with hBb
    set lamb := wordAct (act (glRoot m)) Bb lam with hlamb
    have hdb : labels lamb = P ++ A :: (b + 0) :: ([] ++ 0 :: (List.replicate j 0 ++ 1 :: R)) := by
      rw [lb]; simp [List.replicate_succ]
    obtain ⟨fd, fu⟩ := fromDiagram_farMove (k := k) (i := i) (L := P) rfl wb.target hdb (by omega)
      (by omega)
    simp only [List.length_nil, Nat.add_zero] at fd fu
    set t := travelWord m ((i : ℕ) + 2) 1 j with ht
    obtain ⟨-, wt, lt, rt⟩ := travelWord_spec (n := n) (j := j) (P := P ++ [A, b]) (A := 0)
      (b := 1) (R := R) wb.target (by rw [hdb]; simp) (by omega)
    rw [show (P ++ [A, b]).length = (i : ℕ) + 2 by simp [i], ← ht] at wt lt rt
    rw [(travel_one (k := k) (R := R) j (P ++ [A, b]) 0).1,
      mergeWord_eq_nil _ _ _ (Or.inl rfl)] at rt
    have hd₁ : labels (wordAct (act (glRoot m)) (t ++ Bb) lam) =
        P ++ A :: b :: 1 :: (List.replicate (j + 1) 0 ++ R) := by
      rw [wordAct_append, ← hlamb, lt]; simp
    have htb : WordBounded n (t ++ Bb) lam := (Translation.good_append _ _).2 ⟨wb, wt⟩
    obtain ⟨cd, cu⟩ := fromDiagram_localSeam (k := k) (i := i) (j := i') (L := P) rfl rfl
      htb.target hd₁ hb hA
    have hR : eraseZeros (List.replicate (j + 1) 0 ++ R) = eraseZeros R := by simp [eraseZeros]
    have hR1 : eraseZeros (1 :: (List.replicate (j + 1) 0 ++ R)) = eraseZeros (1 :: R) := by
      simp [eraseZeros]
    have hZ : mergeCoassoc k P A b 1 (List.replicate (j + 1) 0 ++ R) = mergeCoassoc k P A b 1 R ∧
        mergeAssoc k P A b 1 (List.replicate (j + 1) 0 ++ R) = mergeAssoc k P A b 1 R := by
      have e : ∀ Q π, pieceCell k Q π (List.replicate (j + 1) 0 ++ R) = pieceCell k Q π R :=
        fun Q π => pieceCell_congr π rfl hR
      have e' : ∀ Q π, pieceCell k Q π (1 :: (List.replicate (j + 1) 0 ++ R)) =
          pieceCell k Q π (1 :: R) := fun Q π => pieceCell_congr π rfl hR1
      simp only [mergeCoassoc, mergeAssoc, placed, e, e', and_self]
    rw [thickMerge_congr P A hR1, (thickSplit_congr P A hR (b + 1) 0).1,
      (thickSplit_congr P A hR (b + 1) 0).2, hZ.1] at cd
    rw [thickMerge_congr P A hR, (thickSplit_congr P A hR1 b 0).1,
      (thickSplit_congr P A hR1 b 0).2, hZ.2] at cu
    have hswap : wordAct (act (glRoot m)) ([((1 : ℤˣ), i), (1, i')] ++ List.replicate b (1, i))
        (wordAct (act (glRoot m)) (t ++ Bb) lam) =
        wordAct (act (glRoot m)) (List.replicate (b + 1) (1, i) ++ [((1 : ℤˣ), i')])
          (wordAct (act (glRoot m)) (t ++ Bb) lam) := by
      rw [show [((1 : ℤˣ), i), ((1 : ℤˣ), i')] = [((1 : ℤˣ), i)] ++ [(1, i')] from rfl,
        List.append_assoc, wordAct_append,
        wordAct_append_comm [((1 : ℤˣ), i')] (List.replicate b (1, i)), ← wordAct_append,
        ← List.append_assoc, List.singleton_append, ← List.replicate_succ]
    have T₁d := fd.whisk [((1 : ℤˣ), i), (1, i')] Bb wb (wordAct_append_comm _ _ _)
    have T₁u := fu.whisk [((1 : ℤˣ), i), (1, i')] Bb wb (wordAct_append_comm _ _ _)
    have T₂d := cd.whisk [] (t ++ Bb) htb hswap
    have T₂u := cu.whisk [] (t ++ Bb) htb hswap.symm
    have T₃d := ihd.whisk (List.replicate (b + 1) ((1 : ℤˣ), i)) [] h hlr
    have T₃u := ihu.whisk (List.replicate (b + 1) ((1 : ℤˣ), i)) [] h hlr.symm
    simp only [List.append_nil, List.nil_append, rungWord, wordAct_nil, map_one]
      at T₁d T₁u T₂d T₂u T₃d T₃u
    rw [← hlr] at T₃u
    -- the rungs below the top block
    have hrep : rungWord n (List.replicate (b + 1) ((1 : ℤˣ), i))
        (wordAct (act (glRoot m)) (travelWord m (P.length + 1) 1 (j + 1) ++ Bb) lam) =
        ladder P A (b + 1) 0 := by
      obtain ⟨-, w, l, -⟩ := travelWord_spec (n := n) (j := j + 1) (P := P ++ [A]) (A := 0 + b)
        (b := 1) (R := R) wb.target lb (by omega)
      rw [List.length_append, List.length_singleton] at w l
      rw [wordAct_append, ← hlamb]
      exact (rungWord_replicate_of_cut (i := i) (L := P) (A := A)
        (R := List.replicate (j + 1 + 1) 0 ++ R) rfl (r := b + 1) (f := 0) w.target
        (by rw [l]; simp) (by omega)).2.2.2
    rw [hrep] at T₃d T₃u
    have hx₁ : travelWord m P.length 1 (j + 1 + 1) =
        ((1 : ℤˣ), i) :: travelWord m (P.length + 1) 1 (j + 1) := by
      simp [travelWord, blockAt, show P.length < m - 1 by omega, i]
    have hx₂ : travelWord m (P.length + 1) 1 (j + 1) = ((1 : ℤˣ), i') :: t := by
      simp [travelWord, blockAt, show P.length + 1 < m - 1 by omega, i, i', t]
    have hx₃ : ∀ r, travelWord m P.length r (j + 1) =
        List.replicate r ((1 : ℤˣ), i) ++ travelWord m (P.length + 1) r j := fun r => by
      simp [travelWord, blockAt, show P.length < m - 1 by omega, i]
    rw [hx₁, hx₃ b, hx₃ (b + 1), hx₂, ← hBb]
    rw [hx₂] at T₃d T₃u
    rw [rungWord_append (v := t) (w := Bb), ← hlamb, rt, rb, List.nil_append] at T₂d T₂u
    obtain ⟨z₁, z₂⟩ := mergeSeams_zero (k := k) (n := n) (P ++ [A]) b R (by omega)
    have ho : weightLabels n lam = some (eraseZeros (P ++ [A, b, 1] ++ R)) := by
      rw [weightLabels, if_pos h, hd, (eraseZeros_travel (R := 1 :: R) P A b (j + 1)).2]
      simp
    have hlab : (some (eraseZeros (P ++ [A] ++ [b, 1] ++ R)) : Option (List ℕ)) =
        some (eraseZeros (P ++ [A, b, 1] ++ R)) := by simp
    rw [hlab] at z₁ z₂
    obtain ⟨s₁, s₂⟩ := seamTravel_step (k := k) (n := n) j P A b R hA
    obtain ⟨tm, ts⟩ := travel_mem (k := k) (n := n) (R := 1 :: R) (j := j) (P := P ++ [A]) (A := 0)
      (b := b) (by omega)
    obtain ⟨tm', ts'⟩ := travel_mem (k := k) (n := n) (R := R) (j := j) (P := P ++ [A]) (A := 0)
      (b := b + 1) (by omega)
    rw [mergeWord_eq_nil _ _ _ (Or.inl rfl), (eraseZeros_travel P A b 0).1,
      show some (eraseZeros (P ++ [A, b] ++ 1 :: R)) =
        some (eraseZeros (P ++ [A, b, 1] ++ R)) by simp] at tm ts
    rw [mergeWord_eq_nil _ _ _ (Or.inl rfl), (eraseZeros_travel P A (b + 1) 0).1] at tm' ts'
    set o := some (eraseZeros (P ++ [A, b, 1] ++ R)) with ho'
    set mB := mergeWord (P ++ [A]) b 1 with hmB
    have hB : wordAct (webAct n) mB o = some (eraseZeros (P ++ [A, b + 1] ++ R)) :=
      (wordAct_twoMerges P A b R hA).2
    have mtm : PresentedBicategory.whisk k mB [] (travelMerge k (1 :: R) (P ++ [A]) 0 b j) ∈
        foamCells k n o (mB ++ travelLadder (P ++ [A]) 0 b j) mB :=
      whisk_mem _ _ tm rfl (by simp) (by simp)
    have mts : PresentedBicategory.whisk k mB [] (travelSplit k (1 :: R) (P ++ [A]) 0 b j) ∈
        foamCells k n o mB (mB ++ travelLadder (P ++ [A]) 0 b j) :=
      whisk_mem _ _ ts rfl (by simp) (by simp)
    have mtm' : PresentedBicategory.whisk k [] mB (travelMerge k R (P ++ [A]) 0 (b + 1) j) ∈
        foamCells k n o (travelLadder (P ++ [A]) 0 (b + 1) j ++ mB) mB :=
      whisk_mem _ _ tm' hB (by simp) (by simp)
    have mts' : PresentedBicategory.whisk k [] mB (travelSplit k R (P ++ [A]) 0 (b + 1) j) ∈
        foamCells k n o mB (travelLadder (P ++ [A]) 0 (b + 1) j ++ mB) :=
      whisk_mem _ _ ts' hB (by simp) (by simp)
    have d₁ := ((FoamEq.mul_left mtm z₁).mul_right mts').whisk (o := o) (ladder P A (b + 1) 0) []
      (by rfl) rfl rfl
    have d₂ := ((FoamEq.mul_left mtm' z₂).mul_right mts).whisk (o := o) (ladder P A (b + 1) 0) []
      (by rfl) rfl rfl
    obtain ⟨mM, mS, mM', mS'⟩ :
        PresentedBicategory.whisk k (mergeWord P (A + b) 1) [] (thickMerge k P A (1 :: R) b 0) ∈
          foamCells k n o (mergeWord P (A + b) 1 ++ ladder P A b 0)
            (mergeWord P (A + b) 1 ++ mergeWord P A b) ∧
        PresentedBicategory.whisk k (mergeWord P (A + b) 1) []
            (thickSplit k P A (1 :: R) b 0 * ladderStair k P A (1 :: R) b 0) ∈
          foamCells k n o (mergeWord P (A + b) 1 ++ mergeWord P A b)
            (mergeWord P (A + b) 1 ++ ladder P A b 0) ∧
        PresentedBicategory.whisk k [] mB (thickMerge k P A R (b + 1) 0) ∈
          foamCells k n o (ladder P A (b + 1) 0 ++ mB) (mergeWord P A (b + 1) ++ mB) ∧
        PresentedBicategory.whisk k [] mB
            (thickSplit k P A R (b + 1) 0 * ladderStair k P A R (b + 1) 0) ∈
          foamCells k n o (mergeWord P A (b + 1) ++ mB) (ladder P A (b + 1) 0 ++ mB) := by
      have e₁ : o = ladderLabels P A b 0 (1 :: R) := by simp [ho', ladderLabels]
      have e₂ : wordAct (webAct n) mB o = ladderLabels P A (b + 1) 0 R := by
        rw [hB]; simp [ladderLabels]
      exact ⟨whisk_mem _ _ (thickMerge_mem (by omega) (by omega)) (by rw [wordAct_nil, e₁]) (by simp)
          (by simp [eRung_full]),
        whisk_mem _ _ (mul_mem_cells (thickSplit_mem (by omega) (by omega))
          (ladderStair_mem (by omega))) (by rw [wordAct_nil, e₁]) (by simp [eRung_full]) (by simp),
        whisk_mem _ _ (thickMerge_mem (by omega) (by omega)) e₂ (by simp) (by simp [eRung_full]),
        whisk_mem _ _ (mul_mem_cells (thickSplit_mem (by omega) (by omega))
          (ladderStair_mem (by omega))) e₂ (by simp [eRung_full]) (by simp)⟩
    have hlt : wordAct (webAct n) (travelLadder (P ++ [A]) 0 b j) o = o := by
      have e := wordAct_travelLadder (n := n) (R := 1 :: R) (j := j) (P := P ++ [A]) (A := 0)
        (b := b) (by omega)
      rw [(eraseZeros_travel P A b 0).1, zero_add] at e
      simpa [ho'] using e
    have mD : PresentedBicategory.whisk k [] (travelLadder (P ++ [A]) 0 b j) _ ∈
        foamCells k n o _ _ :=
      whisk_mem _ _ (mul_mem_cells (mul_mem_cells mM (mergeCoassoc_mem P A b 1 R hA)) mS')
        hlt rfl rfl
    have mU : PresentedBicategory.whisk k [] (travelLadder (P ++ [A]) 0 b j) _ ∈
        foamCells k n o _ _ :=
      whisk_mem _ _ (mul_mem_cells (mul_mem_cells mM' (mergeAssoc_mem P A b 1 R hA)) mS)
        hlt rfl rfl
    have hm0 : mergeWord (P ++ [A] ++ [0]) b 1 = mB := by
      simp [hmB, mergeWord, eraseZeros, List.filter_cons]
    simp only [hm0, zero_add] at T₃d T₃u
    simp only [List.cons_append, List.nil_append, List.append_assoc]
      at T₁d T₁u T₂d T₂u T₃d T₃u mD mU d₁ d₂ ⊢
    rw [hx₁, hx₃ b, hx₂] at hxl
    rw [hx₃ (b + 1)] at hxr
    simp only [← hBb, List.cons_append, List.append_assoc] at hxl hxr
    constructor
    · refine ((T₁d.mul T₂d).mul T₃d).congr ?_
      rw [ho, hxl, hxr, one_mul]
      refine s₁.trans (FoamEq.mul_left (by simpa [travelLadder] using mD) ?_)
      simpa [travelLadder, mul_assoc] using d₁.symm
    · refine (T₃u.mul (T₂u.mul T₁u)).congr ?_
      rw [ho, hxl, hxr, mul_one]
      refine s₂.trans (FoamEq.mul_right ?_ (by simpa [travelLadder] using mU))
      simpa [travelLadder, mul_assoc] using d₂.symm

end FoamCat
