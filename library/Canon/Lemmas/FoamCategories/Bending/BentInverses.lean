/-
The bent squares as retracts of thin ladders.
-/
import Canon.Lemmas.FoamCategories.Bending.BentTransfer

/-!
# The bent squares as retracts of thin ladders

The three squares at the uprights `A + 1`, `B + 1` are retracts of thin ladders, where the bent
crossing, caps and cups lift elements of a quiver Hecke algebra. This file gives the retracts and
the lifts of the dotted caps and cups.

* `FoamCat.bentSplitIn`, `FoamCat.bentBackIn`, `FoamCat.bentWeightIn`: the inclusions.
* `FoamCat.lifts_bentCap`, `FoamCat.lifts_bentCup`: the dotted caps and cups.
-/

universe u

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra FoamCat.Strands

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The uprights under the three squares. -/
def bentBase (A B : ℕ) : ℤ × ℤ × ℤ := (((0 : ℕ) : ℤ), ((A + 1 : ℕ) : ℤ), ((B + 1 : ℕ) : ℤ))

variable {L R : List ℕ} {A B : ℕ}

/-- The labels under the three squares. -/
theorem thinLabels_bentBase : thinLabels L R (bentBase A B) = bentLabels L A B R := by
  simp [thinLabels, bentBase, bentLabels, eraseZeros]

variable (k) in
/-- From `E F` into its ladders. -/
def bentSplitIn (L : List ℕ) (A B : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k (eRung L A (B + 1) 1) [] (twoSplits k L 1 A (B + 1) R)

variable (k) in
/-- From `F E` into its ladders. -/
def bentBackIn (L : List ℕ) (A B : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k [] (eRung L (A + 1) B 1) (twoSplits k L 1 (A + 1) B R)

variable (k) in
/-- From the identity into its ladders. -/
abbrev bentWeightIn (L : List ℕ) (A B : ℕ) (R : List ℕ) : FoamCell k :=
  twoSplits k L 0 (A + 1) (B + 1) R

/-- The uprights of the block of the colour `1` over one of the colour `0`. -/
theorem shift_zeroBlock (r q z : ℕ) :
    (((0 : ℕ) : ℤ), ((r + q : ℕ) : ℤ), (z : ℤ)) + wordShift (List.replicate r 0) =
      ((r : ℤ), (q : ℤ), (z : ℤ)) := by
  have := (isUprights_zero (k := ℚ) (n := r + q) (L := []) (R := []) z).shift_replicate r 0 q
  simpa using this

/-- The ladder of the word of `E F`. -/
theorem thinWord_splitBent (hA : A + 1 ≤ n) (hB : B + 2 ≤ n) :
    thinWord n L (splitBent A B).1 (bentBase A B) =
      eRung L A (B + 1) 1 ++ twoLadders L 1 A (B + 1) := by
  have h₀ : bentBase A B = (((0 : ℕ) : ℤ), ((A + 1 : ℕ) : ℤ), ((B + 1 : ℕ) : ℤ)) := rfl
  have e₁ := (isUprights_one (k := ℚ) (n := n) (L := L) (R := []) A).shift_replicate (B + 1) 1 0
  simp only [Nat.add_zero] at e₁
  rw [show (splitBent A B).1 = [0] ++ (List.replicate (B + 1) 1 ++ List.replicate A 0) from rfl,
    thinWord_append,
    thinWord_append, h₀, shift_zeroBlock,
    (isUprights_zero (k := ℚ) (n := n) (L := L) (R := []) (B + 1)).thinWord_replicate
      (r := A) (A := 0) (f := 1) (by omega) (by omega),
    wordShift_append, add_comm (wordShift (List.replicate (B + 1) 1)), ← add_assoc,
    shift_zeroBlock, e₁, thinWord_one,
    thinRung_zero (a := A) (b := B + 1) rfl (by push_cast; ring) (by omega) (by omega)]
  have e₂ := (isUprights_one (k := ℚ) (n := n) (L := L) (R := []) A).thinWord_replicate
    (r := B + 1) (A := 1) (f := 0) (by omega) (by omega)
  simp only [Nat.add_zero] at e₂
  rw [e₂]

/-- The ladder of the word of `F E`. -/
theorem thinWord_backBent (hA : A + 2 ≤ n) (hB : B + 1 ≤ n) :
    thinWord n L (backBent A B).1 (bentBase A B) =
      twoLadders L 1 (A + 1) B ++ eRung L (A + 1) B 1 := by
  have e₀ : bentBase A B + wordShift [1] =
      (((0 : ℕ) : ℤ), ((A + 1 + 1 : ℕ) : ℤ), (B : ℤ)) := by
    simp [bentBase, colourShift]
  have e₂ := (isUprights_one (k := ℚ) (n := n) (L := L) (R := []) (A + 1)).thinWord_replicate
    (r := B) (A := 1) (f := 0) (by omega) (by omega)
  simp only [Nat.add_zero] at e₂
  rw [show (backBent A B).1 = List.replicate B 1 ++ (List.replicate (A + 1) 0 ++ [1]) from rfl,
    thinWord_append, thinWord_append, wordShift_append,
    add_comm (wordShift (List.replicate (A + 1) 0)), ← add_assoc, e₀, shift_zeroBlock,
    (isUprights_zero (k := ℚ) (n := n) (L := L) (R := []) B).thinWord_replicate
      (r := A + 1) (A := 0) (f := 1) (by omega) (by omega), thinWord_one, e₂]
  simp only [bentBase]
  rw [thinRung_one (x := 0) (b := A + 1) (c := B) (by simp) (by simp) (by simp) (by omega)
    (by omega), eRung_append_zero, List.append_assoc]

/-- The ladder of the word of the identity. -/
theorem thinWord_weightBent (hA : A + 1 ≤ n) (hB : B + 1 ≤ n) :
    thinWord n L (weightBent A B).1 (bentBase A B) = twoLadders L 0 (A + 1) (B + 1) := by
  have e₀ := shift_zeroBlock (A + 1) 0 (B + 1)
  have e₁ := (isUprights_zero (k := ℚ) (n := n) (L := L) (R := []) (B + 1)).thinWord_replicate
    (r := A + 1) (A := 0) (f := 0) (by omega) (by omega)
  have e₂ := (isUprights_one (k := ℚ) (n := n) (L := L) (R := []) (A + 1)).thinWord_replicate
    (r := B + 1) (A := 0) (f := 0) (by omega) (by omega)
  simp only [Nat.add_zero] at e₀ e₁ e₂
  rw [show (weightBent A B).1 = List.replicate (B + 1) 1 ++ List.replicate (A + 1) 0 from rfl,
    thinWord_append, bentBase, e₁, e₀, e₂]

/-- The word of `F E` does not fit next to a full left upright. -/
theorem not_wordFits_backBent (hA : A + 1 = n) : ¬ WordFits n (backBent A B).1 (bentBase A B) := by
  intro h
  have e : (backBent A B).1 = List.replicate B 1 ++ List.replicate A 0 ++ ([0] ++ [1]) := by
    simp [backBent, List.replicate_succ']
  rw [e] at h
  have h' := (wordFits_append n ([0] ++ [1]) (bentBase A B) _).1 h
  have := h'.1.2
  simp [bentBase, colourShift, RungFits] at this
  omega

/-- The word of `E F` does not fit next to a full right upright. -/
theorem not_wordFits_splitBent (hB : B + 1 = n) :
    ¬ WordFits n (splitBent A B).1 (bentBase A B) := by
  intro h
  have e₁ := (isUprights_one (k := ℚ) (n := B + 2) (L := []) (R := []) A).shift_replicate
    (B + 1) 1 0
  simp only [Nat.add_zero] at e₁
  have := h.2
  rw [wordShift_append, add_comm (wordShift (List.replicate (B + 1) 1)), ← add_assoc,
    show bentBase A B = (((0 : ℕ) : ℤ), ((A + 1 : ℕ) : ℤ), ((B + 1 : ℕ) : ℤ)) from rfl,
    shift_zeroBlock, e₁] at this
  simp [RungFits] at this
  omega

section Retracts

variable {Γ : Quiver.{0} (Fin 2)}

/-- The retract of two blocks with its inclusion in the ladders of the outer letters. -/
theorem exists_isRetractAt_blocks_of_eq [IsDomain k] {ν : Multiset (Fin 2)} [Fintype (WordOf ν)]
    {Λ : Type}
    [DecidableEq Λ] {col : Λ → Fin 2} {a : ℤ × ℤ × ℤ} {y : WordOf ν} {u v : List (Fin 2)}
    {hR : ThinRelationsHold k n L R (orientedDatum (k := k) Γ)} {q A B : ℕ}
    (hy : y.1 = u ++ (List.replicate B 1 ++ (List.replicate A 0 ++ v)))
    (hv : a + wordShift v = (((0 : ℕ) : ℤ), ((A + q : ℕ) : ℤ), (B : ℤ))) (hfit : WordFits n v a)
    (hA : A + q ≤ n) (hB : q + B ≤ n) (e : Naming ν col) (he : e.seq = Seq.ofWord y.1 y.2)
    {w : ℕ → Λ} (hev : ∀ p : Fin (Multiset.card ν), e.name p = w p) {S : Set ℕ}
    (hS : ∀ p, p ∈ S ↔ (u.length ≤ p ∧ p + 1 < u.length + B) ∨
      (u.length + B ≤ p ∧ p + 1 < u.length + B + A))
    (hcol : ∀ p ∈ S, col (w p) = col (w (p + 1))) {W : WebsFrom k n (thinLabels L R a)}
    {U V : List WebStep} (hU : thinWord n L u ((A : ℤ), ((q + B : ℕ) : ℤ), ((0 : ℕ) : ℤ)) = U)
    (hV : thinWord n L v a = V) (hW : W.word = U ++ twoRungsWeb L q A B ++ V)
    (hι : whisk k U V (twoSplits k L q A B R) ∈
      foamCells k n (thinLabels L R a) W.word (thinWord n L y.1 a)) :
    ∃ π P, IsRetractAt (thinModel a hR ν).action
      (intoWord a hR y (W := W) (WebsFrom.hom _ hι)) π P ∧ IsProjector e S P := by
  subst hU hV
  exact exists_isRetractAt_blocks hy hv hfit hA hB e he hev hS hcol hW hι

/-- The inclusion of `E F` is a foam. -/
theorem bentSplitIn_mem (hA : A + 1 ≤ n) (hB : B + 2 ≤ n) :
    bentSplitIn k L A B R ∈ foamCells k n (bentLabels L A B R)
      (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
      (eRung L A (B + 1) 1 ++ twoLadders L 1 A (B + 1)) := by
  have h := twoSplits_mem (k := k) (n := n) (L := L) (q := 1) (A := A) (B := B + 1) (R := R)
    (by omega) (by omega)
  rw [show ladderLabels L 0 A 1 ((B + 1) :: R) = bentLabels L A B R by
    simp [ladderLabels, bentLabels, eraseZeros]] at h
  exact whisk_mem _ _ h (wordAct_nil _) (by simp [twoRungsWeb_one]) (by simp)

/-- The inclusion of `F E` is a foam. -/
theorem bentBackIn_mem (hA : A + 2 ≤ n) (hB : B + 1 ≤ n) :
    bentBackIn k L A B R ∈ foamCells k n (bentLabels L A B R)
      (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1)
      (twoLadders L 1 (A + 1) B ++ eRung L (A + 1) B 1) := by
  have h := twoSplits_mem (k := k) (n := n) (L := L) (q := 1) (A := A + 1) (B := B) (R := R)
    (by omega) (by omega)
  refine whisk_mem _ _ h ?_ (by simp [twoRungsWeb_one]) (by simp)
  rw [bentLabels, Nat.add_comm B 1, wordAct_eRung L (A + 1) B 1 R (by omega)]
  simp [ladderLabels, eraseZeros]

/-- The inclusion of the identity is a foam. -/
theorem bentWeightIn_mem (hA : A + 1 ≤ n) (hB : B + 1 ≤ n) :
    bentWeightIn k L A B R ∈ foamCells k n (bentLabels L A B R) []
      (twoLadders L 0 (A + 1) (B + 1)) := by
  have h := twoSplits_mem (k := k) (n := n) (L := L) (q := 0) (A := A + 1) (B := B + 1) (R := R)
    (by omega) (by omega)
  rw [show ladderLabels L 0 (A + 1) 0 ((B + 1) :: R) = bentLabels L A B R by
    simp [ladderLabels, bentLabels, eraseZeros]] at h
  simpa [twoRungsWeb, eRung, mergeWord_eq_nil, splitWord_eq_nil] using h

/-- A foam out of a bent square, read over the uprights of its ladders. -/
theorem mem_thinCells {x z : List WebStep} {m : FoamCell k}
    (h : m ∈ foamCells k n (bentLabels L A B R) x z) {w : List WebStep} (hw : w = z) :
    m ∈ foamCells k n (thinLabels L R (bentBase A B)) x w := by
  rw [thinLabels_bentBase, hw]
  exact h

/-- A class of a foam between webs over the uprights of the ladders. -/
abbrev bentHom {x z : List WebStep} {m : FoamCell k}
    (h : m ∈ foamCells k n (bentLabels L A B R) x z) :
    (⟨x⟩ : WebsFrom k n (thinLabels L R (bentBase A B))) ⟶ ⟨z⟩ :=
  WebsFrom.hom m (mem_thinCells h rfl)

variable [Fintype (WordOf (bentLetters A B))]
  {hR : ThinRelationsHold k n L R (orientedDatum (k := k) Γ)}
  {eS eB eW : Naming (bentLetters A B) (bentColour A B)}
  {wS wB wW : ℕ → Fin (A + 1 + (B + 1))}

/-- The retract `E F`. -/
theorem exists_isRetractAt_bentSplit [IsDomain k] (hA : A + 1 ≤ n) (hB : B + 2 ≤ n)
    (he : eS.seq = Seq.ofWord (splitBent A B).1 (splitBent A B).2)
    (hev : ∀ p, eS.name p = wS p)
    (hcol : ∀ p ∈ splitBlocks (A + 1) (B + 1),
      bentColour A B (wS p) = bentColour A B (wS (p + 1))) :
    ∃ π P, IsRetractAt (thinModel (bentBase A B) hR _).action
      (intoWord (bentBase A B) hR (splitBent A B)
        (W := ⟨eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1⟩)
        (WebsFrom.hom (bentSplitIn k L A B R)
          (mem_thinCells (bentSplitIn_mem hA hB) (thinWord_splitBent hA hB)))) π P ∧
      IsProjector eS (splitBlocks (A + 1) (B + 1)) P := by
  refine exists_isRetractAt_blocks_of_eq (u := [0]) (v := []) (q := 1) (A := A) (B := B + 1)
    (by simp [splitBent]) (by simp [bentBase]) trivial hA (by omega) eS he hev
    (fun p => ?_) hcol ?_ (thinWord_nil _ _ _) ?_ _
  · simp only [splitBlocks, Set.mem_ofPred_eq, List.length_singleton]
    omega
  · rw [thinWord_one, thinRung_zero (a := A) (b := B + 1) rfl (by push_cast; ring) (by omega)
      (by omega)]
  · simp [twoRungsWeb_one]

/-- The retract `F E`. -/
theorem exists_isRetractAt_bentBack [IsDomain k] (hA : A + 2 ≤ n) (hB : B + 1 ≤ n)
    (he : eB.seq = Seq.ofWord (backBent A B).1 (backBent A B).2)
    (hev : ∀ p, eB.name p = wB p)
    (hcol : ∀ p ∈ backBlocks (A + 1) (B + 1),
      bentColour A B (wB p) = bentColour A B (wB (p + 1))) :
    ∃ π P, IsRetractAt (thinModel (bentBase A B) hR _).action
      (intoWord (bentBase A B) hR (backBent A B)
        (W := ⟨fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1⟩)
        (WebsFrom.hom (bentBackIn k L A B R)
          (mem_thinCells (bentBackIn_mem hA hB) (thinWord_backBent hA hB)))) π P ∧
      IsProjector eB (backBlocks (A + 1) (B + 1)) P := by
  refine exists_isRetractAt_blocks_of_eq (u := []) (v := [1]) (q := 1) (A := A + 1) (B := B)
    (by simp [backBent]) ?_ ⟨trivial, ?_⟩ hA (by omega) eB he hev
    (fun p => ?_) hcol (thinWord_nil _ _ _) ?_ ?_ _
  · simp [bentBase, colourShift]
  · simp [bentBase, RungFits]
    omega
  · simp only [backBlocks, Set.mem_ofPred_eq, List.length_nil]
    omega
  · rw [thinWord_one]
    simp only [bentBase]
    rw [thinRung_one (x := 0) (b := A + 1) (c := B) (by simp) (by simp) (by simp) (by omega)
      (by omega), eRung_append_zero]
  · simp [twoRungsWeb_one]

/-- The retract of the identity. -/
theorem exists_isRetractAt_bentWeight [IsDomain k] (hA : A + 1 ≤ n) (hB : B + 1 ≤ n)
    (he : eW.seq = Seq.ofWord (weightBent A B).1 (weightBent A B).2)
    (hev : ∀ p, eW.name p = wW p)
    (hcol : ∀ p ∈ weightBlocks (A + 1) (B + 1),
      bentColour A B (wW p) = bentColour A B (wW (p + 1))) :
    ∃ π P, IsRetractAt (thinModel (bentBase A B) hR _).action
      (intoWord (bentBase A B) hR (weightBent A B) (W := ⟨[]⟩)
        (WebsFrom.hom (bentWeightIn k L A B R)
          (mem_thinCells (bentWeightIn_mem hA hB) (thinWord_weightBent hA hB)))) π P ∧
      IsProjector eW (weightBlocks (A + 1) (B + 1)) P := by
  have hwhisk : whisk k [] [] (bentWeightIn k L A B R) = bentWeightIn k L A B R := by
    rw [whisk_nil]
  obtain ⟨π, P, h, hP⟩ := exists_isRetractAt_blocks_of_eq (Γ := Γ) (hR := hR) (u := []) (v := [])
    (q := 0) (A := A + 1) (B := B + 1) (y := weightBent A B) (a := bentBase A B)
    (W := (⟨[]⟩ : WebsFrom k n (thinLabels L R (bentBase A B))))
    (S := weightBlocks (A + 1) (B + 1)) (U := []) (V := [])
    (by simp [weightBent]) (by simp [bentBase]) trivial (by omega) (by omega) eW he hev
    (fun p => by simp only [weightBlocks, Set.mem_ofPred_eq, List.length_nil]; omega)
    hcol (thinWord_nil _ _ _) (thinWord_nil _ _ _)
    (by simp [twoRungsWeb, eRung, mergeWord_eq_nil, splitWord_eq_nil])
    (hwhisk.symm ▸ mem_thinCells (bentWeightIn_mem hA hB) (thinWord_weightBent hA hB))
  simp only [hwhisk] at h
  exact ⟨π, P, h, hP⟩

/-- **The dotted caps lift their elements.** -/
theorem lifts_bentCap [IsDomain k] (hA : A + 1 ≤ n) (hB : B + 2 ≤ n)
    (he : eS.seq = Seq.ofWord (splitBent A B).1 (splitBent A B).2)
    (hm : ∀ l, bentCap k L A (B + 1) R l ∈ foamCells k n (bentLabels L A B R)
      (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1) []) (l : ℕ) (h : 0 < _) :
    Lifts (thinModel (bentBase A B) hR _).action
      (intoWord (bentBase A B) hR (splitBent A B)
        (W := ⟨eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1⟩)
        (WebsFrom.hom (bentSplitIn k L A B R)
          (mem_thinCells (bentSplitIn_mem hA hB) (thinWord_splitBent hA hB))))
      (intoWord (bentBase A B) hR (weightBent A B) (W := ⟨[]⟩)
        (WebsFrom.hom (bentWeightIn k L A B R)
          (mem_thinCells (bentWeightIn_mem hA (by omega)) (thinWord_weightBent hA (by omega)))))
      (capElt Γ eS.seq ⟨0, h⟩ (A + 1) (B + 1) l)
      ((Mat_.embedding _).map (bentHom (hm l))) := by
  have hv : bentBase A B + wordShift (List.replicate A 0) =
      ((A : ℤ), ((1 : ℕ) : ℤ), ((B + 1 + 0 : ℕ) : ℤ)) :=
    shift_zeroBlock A 1 (B + 1)
  have hfit : WordFits n (List.replicate A 0) (bentBase A B) :=
    (isUprights_zero (k := k) (n := n) (L := L) (R := R) (B + 1)).wordFits_replicate
      (r := A) (A := 0) (f := 1) (by omega) (by omega)
  have hlad : thinWord n L (List.replicate A 0) (bentBase A B) = ladder L 0 A 1 :=
    (isUprights_zero (k := k) (n := n) (L := L) (R := R) (B + 1)).thinWord_replicate
      (r := A) (A := 0) (f := 1) (by omega) (by omega)
  have hU := isUprights_one (k := k) (n := n) (L := L) (R := R) A
  have hs : bentBase A B + wordShift (List.replicate (B + 1) 1 ++ List.replicate A 0) =
      ((A : ℤ), ((B + 1 + 1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) := by
    rw [wordShift_append, add_comm (wordShift (List.replicate (B + 1) 1)), ← add_assoc, hv,
      hU.shift_replicate]
    simp [Nat.add_comm 1 (B + 1)]
  have hfit' : WordFits n (0 :: (List.replicate (B + 1) 1 ++ List.replicate A 0))
      (bentBase A B) := by
    refine ⟨?_, ?_⟩
    · rw [wordFits_append, hv]
      exact ⟨hfit, hU.wordFits_replicate (by omega) (by omega)⟩
    · rw [hs, RungFits]
      omega
  -- the dots
  have d₀ := draws_dot (a := bentBase A B) (hR := hR) (y := splitBent A B) (u := [])
    (v := List.replicate (B + 1) 1 ++ List.replicate A 0) (s := 0) rfl (p := ⟨0, h⟩) rfl he hfit'
  have g₀ : thinGenFoam L R k ((0, none) : HalfGen (Fin 2))
      ((A : ℤ), ((B + 1 + 1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) = dotFoam k L A (B + 1) R := by
    rw [(isUprights_zero (k := k) (n := n) (L := L) (R := R) 0).dot A (B + 1),
      dotFoam_cons_zero]
  have hlab : thinWord n L (List.replicate (B + 1) 1 ++ List.replicate A 0) (bentBase A B) =
      twoLadders L 1 A (B + 1) := by
    rw [thinWord_append, hv, hU.thinWord_replicate (by omega) (by omega), hlad]
  rw [hs, g₀, hlab, thinWord_nil] at d₀
  have d₁ := (draws_idem (a := bentBase A B) (hR := hR) (splitBent A B)).mul (d₀.pow l)
  rw [one_mul, wordIdem_of_eq (splitBent A B).2, ← he] at d₁
  -- the crossings
  have d₂ := draws_crossUpPass (k := k) (n := n) (L := L) (R := R) (hR := hR) hfit (r := B + 1)
    (f := 0) (u := []) (y := splitBent A B) (z := weightBent A B) rfl
    (by simp [weightBent, List.replicate_succ]) hv hA (by omega) (by omega)
  rw [hlad, thinWord_nil] at d₂
  have hblock : IsBlockAt k n L R (bentBase A B) 0 L ((B + 1) :: R)
      (fun A g => ((A : ℤ), ((g : ℤ), ((B + 1 : ℕ) : ℤ)))) (weightBent A B).1
      (List.replicate (B + 1) 1) (A + 1) [] 0 0 :=
    ⟨isUprights_zero (B + 1), by simp [weightBent], by simp [bentBase], trivial, by omega,
      by omega⟩
  have d₃ := hblock.draws_passDown (hR := hR)
  have hlad₁ := (isUprights_one (k := k) (n := n) (L := L) (R := R) (A + 1)).thinWord_replicate
    (r := B + 1) (A := 0) (f := 0) (by omega) (by omega)
  simp only [blockFoam, thinWord_nil, Nat.zero_add, Nat.add_zero, List.length_replicate] at d₃ hlad₁
  rw [hlad₁] at d₃
  have d := d₁.mul (d₂.mul d₃)
  have e := twoSplits_mul_cap (k := k) (n := n) (L := L) (R := R) hA hB l
  have hg : bentCap k L A (B + 1) R l ∈ foamCells k n (thinLabels L R (bentBase A B))
      (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1) [] := mem_thinCells (hm l) rfl
  refine lifts_word (y := splitBent A B) (z := weightBent A B) ?_
    (mem_thinCells (bentSplitIn_mem hA hB) (thinWord_splitBent hA hB))
    (mem_thinCells (bentWeightIn_mem hA (by omega)) (thinWord_weightBent hA (by omega))) hg ?_
    (m := whisk k [] (twoLadders L 1 A (B + 1)) (dotFoam k L A (B + 1) R) ^ l *
      (whisk k [] (ladder L 0 A 1) (crossUpPass k L A R (B + 1) 0) *
        whisk k (ladder (L ++ [A + 1]) 0 (B + 1) 0) []
          (passDown k L 0 ((B + 1) :: R) A 0)))
  · rw [capElt]
    simpa using d
  · rw [thinLabels_bentBase, thinWord_weightBent hA (by omega)]
    exact e

/-- **The dotted cups lift their elements.** -/
theorem lifts_bentCup [IsDomain k] (hA : A + 2 ≤ n) (hB : B + 1 ≤ n)
    (he : eB.seq = Seq.ofWord (backBent A B).1 (backBent A B).2)
    (hm : ∀ l, bentCup k L (A + 1) B R l ∈ foamCells k n (bentLabels L A B R) []
      (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1)) (l : ℕ) (h : A + 1 + (B + 1) - 1 < _) :
    Lifts (thinModel (bentBase A B) hR _).action
      (intoWord (bentBase A B) hR (weightBent A B) (W := ⟨[]⟩)
        (WebsFrom.hom (bentWeightIn k L A B R)
          (mem_thinCells (bentWeightIn_mem (by omega) hB) (thinWord_weightBent (by omega) hB))))
      (intoWord (bentBase A B) hR (backBent A B)
        (W := ⟨fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1⟩)
        (WebsFrom.hom (bentBackIn k L A B R)
          (mem_thinCells (bentBackIn_mem hA hB) (thinWord_backBent hA hB))))
      (unitElt Γ eB.seq ⟨A + 1 + (B + 1) - 1, h⟩ (A + 1) (B + 1) l)
      ((Mat_.embedding _).map (bentHom (hm l))) := by
  have d₀ := draws_crossDownPass (k := k) (n := n) (L := L) (R := R) (hR := hR)
    (a := bentBase A B) (v := []) trivial (c := B) (r := A + 1) (q := 0)
    (u := List.replicate B 1) (y := weightBent A B) (z := backBent A B)
    (by simp [weightBent, List.replicate_succ']) rfl (by simp [bentBase]) hB (by omega)
  have hlad := (isUprights_one (k := k) (n := n) (L := L) (R := R) (A + 1)).thinWord_replicate
    (r := B) (A := 1) (f := 0) (by omega) (by omega)
  simp only [thinWord_nil, List.length_replicate, Nat.add_zero, Nat.zero_add] at d₀ hlad
  rw [hlad] at d₀
  have hback : thinWord n L [1] (bentBase A B) = eRung L (A + 1) B 1 := by
    rw [thinWord_one]
    simp only [bentBase]
    rw [thinRung_one (x := 0) (b := A + 1) (c := B) (by simp) (by simp) (by simp) (by omega)
      (by omega), eRung_append_zero]
  have hfit : WordFits n [1] (bentBase A B) := ⟨trivial, by simp [bentBase, RungFits]; omega⟩
  have d₁ := draws_dot (a := bentBase A B) (hR := hR) (y := backBent A B)
    (u := List.replicate B 1 ++ List.replicate (A + 1) 0) (v := []) (s := 1)
    (by simp [backBent]) (p := ⟨A + 1 + (B + 1) - 1, h⟩) (by simp; omega) he hfit
  have g₁ : thinGenFoam L R k ((1, none) : HalfGen (Fin 2)) (bentBase A B) =
      dotFoam k L (A + 1) B R := by
    rw [bentBase, (isUprights_one (k := k) (n := n) (L := L) (R := R) 0).dot (A + 1) B,
      dotFoam_append_zero]
  have e₁ : bentBase A B + wordShift [1] = (((0 : ℕ) : ℤ), ((A + 1 + 1 : ℕ) : ℤ), (B : ℤ)) := by
    simp [bentBase, colourShift]
  rw [e₁, thinWord_nil, wordShift_nil, add_zero, g₁, thinWord_append, shift_zeroBlock,
    (isUprights_zero (k := k) (n := n) (L := L) (R := R) B).thinWord_replicate
      (r := A + 1) (A := 0) (f := 1) (by omega) (by omega), hlad] at d₁
  have d₂ := (draws_idem (a := bentBase A B) (hR := hR) (backBent A B)).mul (d₁.pow l)
  rw [one_mul, wordIdem_of_eq (backBent A B).2, ← he] at d₂
  have d := d₀.mul d₂
  have hg : bentCup k L (A + 1) B R l ∈ foamCells k n (thinLabels L R (bentBase A B)) []
      (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) := mem_thinCells (hm l) rfl
  refine lifts_word (y := weightBent A B) (z := backBent A B) ?_
    (mem_thinCells (bentWeightIn_mem (by omega) hB) (thinWord_weightBent (by omega) hB))
    (mem_thinCells (bentBackIn_mem hA hB) (thinWord_backBent hA hB)) hg ?_
    (m := whisk k (ladder (L ++ [A + 1]) 1 B 0) [] (crossDownPass k L B R (A + 1) 0) *
      whisk k (twoLadders L 1 (A + 1) B) [] (dotFoam k L (A + 1) B R) ^ l)
  · rw [unitElt]
    simpa [twoLadders] using d
  · rw [thinLabels_bentBase, thinWord_backBent hA hB]
    exact twoSplits_mul_cup hA hB l

end Retracts

end FoamCat
