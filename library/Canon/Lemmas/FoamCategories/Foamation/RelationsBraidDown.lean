/-
The braid relations of two colours `i`, `i + 1`, twice `i + 1`, at every weight.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.PairPastRungDown
import Canon.Lemmas.FoamCategories.Foamation.BraidLayers

/-!
# Three strands `E_i`, `E_{i+1}`, `E_{i+1}`

* `FoamCat.firstDown_of_cut`, `FoamCat.secondDown_of_cut`: the foams at the orders with `E_i`
  applied last, resp. first, in terms of the labels.
* `FoamCat.braidHolds_pair_down`: the braid relation between `E_{i+1} E_{i+1} E_i` and
  `E_i E_{i+1} E_{i+1}`.
* `FoamCat.braid_sameEnds_down`: on `E_{i+1} E_i E_{i+1}` the two sides differ by `1`.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k] {lam : Fin m → ℤ} {i j : Fin (m - 1)}
  {L R : List ℕ} {A e f c : ℕ}

/-- The ladders and crossings through `E_i E_{i+1} E_{i+1}` in terms of the labels. -/
theorem firstDown_of_cut (hij : (j : ℕ) = i + 1) (hL : L.length = i)
    (hd : labels lam = L ++ A :: e :: (c + 2) :: R)
    (hx : WordBounded n [((1 : ℤˣ), i), (1, j), (1, j)] lam)
    (hy : WordBounded n [((1 : ℤˣ), j), (1, i), (1, j)] lam) :
    weightLabels n lam = some (eraseZeros (L ++ [A, e, c + 2] ++ R)) ∧
      rungWord n [((1 : ℤˣ), i), (1, j), (1, j)] lam =
        upWeb L A e c ++ eRung (L ++ [A]) e (1 + c) 1 ∧
      rungWord n [((1 : ℤˣ), j), (1, i), (1, j)] lam = braidWebDown L A e c ∧
      crossLayer n k [(1, i)] j j [] lam =
        whisk k (eRung L A (e + 1) 1) [] (eeCrossing k (L ++ [A]) e c R) ∧
      crossLayer n k [] i j [(1, j)] lam =
        whisk k [] (eRung (L ++ [A]) e (1 + c) 1) (crossUpFoam k L A e c R) ∧
      crossLayer n k [] j i [(1, j)] lam =
        whisk k [] (eRung (L ++ [A]) e (1 + c) 1) (crossDownFoam k L A e c R) := by
  obtain ⟨h₀, hbj, hbjj, hbijj⟩ := wordBounded_three_iff.1 hx
  obtain ⟨-, -, hbij, hbjij⟩ := wordBounded_three_iff.1 hy
  have nj : ∀ x, (L ++ [x]).length = (j : ℕ) := fun x => by simp; omega
  have hd₁ : labels lam = (L ++ [A]) ++ e :: (c + 1 + 1) :: R := hd.trans (by simp)
  obtain ⟨wj, ej⟩ := rungWord_of_cut (nj A) hd₁ h₀ hbj
  have ej' : labels (act (glRoot m) (1, j) lam) = L ++ A :: (e + 1) :: (c + 1) :: R :=
    ej.trans (by simp)
  obtain ⟨wij, eij⟩ := rungWord_of_cut hL ej' hbj hbij
  obtain ⟨wjij, -⟩ := rungWord_of_cut (nj (A + 1)) (a := e) (b := c) (R := R)
    (eij.trans (by simp)) hbij hbjij
  obtain ⟨wjj, ejj⟩ := rungWord_of_cut (nj A) ej hbj hbjj
  obtain ⟨wijj, -⟩ := rungWord_of_cut (L := L) (a := A) (b := e + 1) (R := c :: R) hL
    (ejj.trans (by simp)) hbjj hbijj
  obtain ⟨cij, cji⟩ := crossFoam_adjacent_of_cut k hij hL ej'
  have cjj := crossFoam_same_of_cut k (L := L ++ [A]) (a := e) (b := c) (R := R) (nj A) hd₁
  refine ⟨by rw [weightLabels, if_pos h₀, hd]; simp, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rungWord_cons _ [_, _], rungWord_cons _ [_], wordAct_cons, wordAct_nil, wj, wjj,
      wijj, upWeb, List.append_assoc, Nat.add_comm 1 c]
  · simp only [rungWord_cons _ [_, _], rungWord_cons _ [_], wordAct_cons, wordAct_nil, wj, wij,
      wjij, braidWebDown, downWeb, List.append_assoc, Nat.add_comm 1 c]
  · simp only [crossLayer, rungWord_nil, wordAct_cons, wordAct_nil, wijj, cjj, crossSameFoam_eq]
  · simp only [crossLayer, rungWord_nil, wordAct_cons, wordAct_nil, wj, cij, Nat.add_comm 1 c]
  · simp only [crossLayer, rungWord_nil, wordAct_cons, wordAct_nil, wj, cji, Nat.add_comm 1 c]

/-- The ladders and crossings through `E_{i+1} E_{i+1} E_i` in terms of the labels. -/
theorem secondDown_of_cut (hij : (j : ℕ) = i + 1) (hL : L.length = i)
    (hd : labels lam = L ++ A :: (f + 1) :: (c + 2) :: R)
    (hx : WordBounded n [((1 : ℤˣ), j), (1, j), (1, i)] lam) :
    weightLabels n lam = some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)) ∧
      rungWord n [((1 : ℤˣ), j), (1, j), (1, i)] lam =
        eRung (L ++ [A + 1]) (f + 1) c 1 ++ downWeb L A f (1 + c) ∧
      crossLayer n k [] j j [(1, i)] lam =
        whisk k [] (eRung L A f 1) (eeCrossing k (L ++ [A + 1]) f c R) ∧
      crossLayer n k [(1, j)] i j [] lam =
        whisk k (eRung (L ++ [A + 1]) (f + 1) c 1) [] (crossUpFoam k L A f (1 + c) R) ∧
      crossLayer n k [(1, j)] j i [] lam =
        whisk k (eRung (L ++ [A + 1]) (f + 1) c 1) [] (crossDownFoam k L A f (1 + c) R) := by
  obtain ⟨h₀, hbi, hbji, hbjji⟩ := wordBounded_three_iff.1 hx
  have nj : ∀ x, (L ++ [x]).length = (j : ℕ) := fun x => by simp; omega
  obtain ⟨wi, ei⟩ := rungWord_of_cut hL hd h₀ hbi
  have ei' : labels (act (glRoot m) (1, i) lam) = (L ++ [A + 1]) ++ f :: (c + 1 + 1) :: R :=
    ei.trans (by simp)
  obtain ⟨wji, eji⟩ := rungWord_of_cut (nj (A + 1)) ei' hbi hbji
  obtain ⟨wjji, -⟩ := rungWord_of_cut (nj (A + 1)) eji hbji hbjji
  have hd' : labels lam = L ++ A :: (f + 1) :: (c + 1 + 1) :: R := hd
  obtain ⟨cij, cji⟩ := crossFoam_adjacent_of_cut k hij hL hd'
  have cjj := crossFoam_same_of_cut k (L := L ++ [A + 1]) (a := f) (b := c) (R := R) (nj _) ei'
  have u := act_E_comm i j lam
  refine ⟨by rw [weightLabels, if_pos h₀, hd]; simp, ?_, ?_, ?_, ?_⟩
  · simp only [rungWord_cons _ [_, _], rungWord_cons _ [_], wordAct_cons, wordAct_nil, wi, wji,
      wjji, downWeb, Nat.add_comm 1 c]
  · simp only [crossLayer, rungWord_nil, wordAct_cons, wordAct_nil, wi, cjj, crossSameFoam_eq]
  · simp only [crossLayer, rungWord_nil, wordAct_cons, wordAct_nil, u, wjji, cij, Nat.add_comm 1 c]
  · simp only [crossLayer, rungWord_nil, wordAct_cons, wordAct_nil, wjji, cji, Nat.add_comm 1 c]

/-- The braid relation between `E_{i+1} E_{i+1} E_i` and `E_i E_{i+1} E_{i+1}`, in both
directions. -/
theorem braidHolds_pair_down (hij : (j : ℕ) = i + 1)
    (hx : WordBounded n [((1 : ℤˣ), j), (1, j), (1, i)] lam)
    (hy : WordBounded n [((1 : ℤˣ), i), (1, j), (1, j)] lam) :
    BraidHolds n k j j i lam ∧ BraidHolds n k i j j lam := by
  have hne : j ≠ i := fun h => by subst h; omega
  obtain ⟨hjij, -⟩ := wordBounded_reversed hne hx hy
  obtain ⟨h₀, hi, -, -⟩ := wordBounded_three_iff.1 hx
  obtain ⟨-, hj, hjj, -⟩ := wordBounded_three_iff.1 hy
  obtain ⟨L, A, B, C, R, hd, hL⟩ := exists_cut_three (lam := lam) hij
  have hB := (isBounded_E_iff hL hd h₀).1 hi
  have hd₁ : labels lam = (L ++ [A]) ++ B :: C :: R := hd.trans (by simp)
  have hC := (isBounded_E_iff (i := j) (by simp; omega) hd₁ h₀).1 hj
  obtain ⟨C', rfl⟩ : ∃ c, C = c + 1 := ⟨C - 1, by omega⟩
  obtain ⟨-, ej⟩ := rungWord_of_cut (i := j) (by simp; omega) hd₁ h₀ hj
  have hC' := (isBounded_E_iff (i := j) (by simp; omega) ej hj).1 hjj
  obtain ⟨c, rfl⟩ : ∃ c, C' = c + 1 := ⟨C' - 1, by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, B = f + 1 := ⟨B - 1, by omega⟩
  have hA : A + 1 ≤ n := hB.1
  have hf : f + 3 ≤ n := hC'.1
  have hc : c + 2 ≤ n := by
    have e := (toNat_of_cut (i := j) (by simp; omega) hd₁).2.2.1
    have := h₀ (rightUpright j)
    omega
  obtain ⟨o₁, x₁, -, d₁, p₁, p₁'⟩ := firstDown_of_cut (k := k) hij hL hd hy hjij
  obtain ⟨-, x₂, d₂, p₂, p₂'⟩ := secondDown_of_cut (k := k) hij hL hd hx
  constructor
  · have h := braid_jji (k := k) (L := L) (c := c) (R := R) hA hf hc
    simpa only [BraidHolds, braidLeft, braidRight, o₁, x₁, x₂, d₁, d₂, p₁', p₂'] using h
  · have h := braid_ijj (k := k) (L := L) (c := c) (R := R) hA hf hc
    simpa only [BraidHolds, braidLeft, braidRight, o₁, x₁, x₂, d₁, d₂, p₁, p₂] using h.symm

open scoped Classical in
/-- On `E_{i+1} E_i E_{i+1}` the side through `E_i E_{i+1} E_{i+1}` minus the side through
`E_{i+1} E_{i+1} E_i` is `1`; a side through an unbounded weight is zero. -/
theorem braid_sameEnds_down (hij : (j : ℕ) = i + 1)
    (hx : WordBounded n [((1 : ℤˣ), j), (1, i), (1, j)] lam) :
    FoamEq k n (weightLabels n lam) (rungWord n [((1 : ℤˣ), j), (1, i), (1, j)] lam)
      (rungWord n [((1 : ℤˣ), j), (1, i), (1, j)] lam)
      ((if WordBounded n [((1 : ℤˣ), i), (1, j), (1, j)] lam then braidLeft n k j i j lam else 0) -
        if WordBounded n [((1 : ℤˣ), j), (1, j), (1, i)] lam then braidRight n k j i j lam else 0)
      1 := by
  obtain ⟨h₀, hj, hij', hjij⟩ := wordBounded_three_iff.1 hx
  obtain ⟨L, A, e, C, R, hd, hL⟩ := exists_cut_three (lam := lam) hij
  have hd₁ : labels lam = (L ++ [A]) ++ e :: C :: R := hd.trans (by simp)
  have hC := (isBounded_E_iff (i := j) (by simp; omega) hd₁ h₀).1 hj
  obtain ⟨C', rfl⟩ : ∃ c, C = c + 1 := ⟨C - 1, by omega⟩
  obtain ⟨-, ej⟩ := rungWord_of_cut (i := j) (by simp; omega) hd₁ h₀ hj
  have ej' : labels (act (glRoot m) (1, j) lam) = L ++ A :: (e + 1) :: C' :: R :=
    ej.trans (by simp)
  have hA := (isBounded_E_iff hL ej' hj).1 hij'
  obtain ⟨-, eij⟩ := rungWord_of_cut hL ej' hj hij'
  have hC' := (isBounded_E_iff (L := L ++ [A + 1]) (a := e) (b := C') (R := R) (i := j)
    (by simp; omega) (eij.trans (by simp)) hij').1 hjij
  obtain ⟨c, rfl⟩ : ∃ c, C' = c + 1 := ⟨C' - 1, by omega⟩
  have hA' : A + 1 ≤ n := hA.1
  have hc : c + 2 ≤ n := by
    have e := (toNat_of_cut (i := j) (by simp; omega) hd₁).2.2.1
    have := h₀ (rightUpright j)
    omega
  have hhi : IsBounded n (act (glRoot m) (1, i) lam) ↔ 1 ≤ e := by
    rw [isBounded_E_iff hL hd h₀]
    omega
  have hhjj : IsBounded n (act (glRoot m) (1, j) (act (glRoot m) (1, j) lam)) ↔ e + 2 ≤ n := by
    rw [isBounded_E_iff (i := j) (by simp; omega) ej hj]
    omega
  have hfirst : WordBounded n [((1 : ℤˣ), i), (1, j), (1, j)] lam ↔ e + 2 ≤ n := by
    rw [wordBounded_three_iff, hhjj]
    refine ⟨fun h => h.2.2.1, fun h => ⟨h₀, hj, h, by rwa [act_E_comm i j]⟩⟩
  have hsecond : WordBounded n [((1 : ℤˣ), j), (1, j), (1, i)] lam ↔ 1 ≤ e := by
    rw [wordBounded_three_iff, hhi]
    refine ⟨fun h => h.2.1, fun h => ⟨h₀, h, by rwa [act_E_comm], by rwa [act_E_comm j i]⟩⟩
  by_cases h₁ : e + 2 ≤ n
  · obtain ⟨o₁, -, y₁, d₁, p₁, p₁'⟩ := firstDown_of_cut (k := k) hij hL hd (hfirst.2 h₁) hx
    rcases Nat.eq_zero_or_pos e with rfl | he
    · rw [if_pos (hfirst.2 h₁), if_neg (fun h => absurd (hsecond.1 h) (by omega)), sub_zero, o₁, y₁]
      simpa [braidLeft, braidFirstDown, d₁, p₁, p₁'] using
        braidDown_bottom (k := k) (L := L) (c := c) (R := R) hA' (show 2 ≤ n by omega) hc
    · obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
      obtain ⟨-, -, d₂, p₂, p₂'⟩ := secondDown_of_cut (k := k) hij hL hd (hsecond.2 he)
      rw [if_pos (hfirst.2 h₁), if_pos (hsecond.2 he), o₁, y₁]
      simpa [braidLeft, braidRight, braidFirstDown, braidSecondDown, d₁, p₁, p₁', d₂, p₂, p₂']
        using braidDown (k := k) (L := L) (c := c) (R := R) hA' (show f + 3 ≤ n by omega) hc
  · have hb : e + 1 ≤ n := by
      have := hC.1
      omega
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    obtain ⟨o₂, -, d₂, p₂, p₂'⟩ := secondDown_of_cut (k := k) hij hL hd (hsecond.2 (by omega))
    have y₂ : rungWord n [((1 : ℤˣ), j), (1, i), (1, j)] lam = braidWebDown L A (f + 1) c := by
      have nj : ∀ x, (L ++ [x]).length = (j : ℕ) := fun x => by simp; omega
      obtain ⟨wj, -⟩ := rungWord_of_cut (nj A) hd₁ h₀ hj
      obtain ⟨wij, -⟩ := rungWord_of_cut hL ej' hj hij'
      obtain ⟨wjij, -⟩ := rungWord_of_cut (nj (A + 1)) (a := f + 1) (b := c) (R := R)
        (eij.trans (by simp)) hij' hjij
      simp only [rungWord_cons _ [_, _], rungWord_cons _ [_], wordAct_cons, wordAct_nil, wj, wij,
        wjij, braidWebDown, downWeb, List.append_assoc, Nat.add_comm 1 c]
    rw [if_neg (fun h => h₁ (hfirst.1 h)), if_pos (hsecond.2 (by omega)), zero_sub, o₂, y₂]
    have h := (braidDown_top (k := k) (L := L) (c := c) (R := R) hA' (show f + 2 = n by omega)
      hc).smul (-1 : k)
    simpa [braidRight, braidSecondDown, d₂, p₂, p₂'] using h

end FoamCat
