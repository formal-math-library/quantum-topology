/-
The braid relations of two colours `i`, `i + 1`, twice `i`, at every weight.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.PairPastRungUp
import Canon.Lemmas.FoamCategories.Foamation.BraidLayers

/-!
# Three strands `E_i`, `E_i`, `E_{i+1}`

* `FoamCat.firstUp_of_cut`, `FoamCat.secondUp_of_cut`: the foams at the orders with `E_{i+1}`
  applied first, resp. last, in terms of the labels.
* `FoamCat.braidHolds_pair_up`: the braid relation between `E_i E_i E_{i+1}` and
  `E_{i+1} E_i E_i`.
* `FoamCat.braid_sameEnds_up`: on `E_i E_{i+1} E_i` the two sides differ by `-1`.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k] {lam : Fin m → ℤ} {i j : Fin (m - 1)}
  {L R : List ℕ} {A e f c : ℕ}

/-- The ladders and crossings through `E_i E_i E_{i+1}` in terms of the labels. -/
theorem firstUp_of_cut (hij : (j : ℕ) = i + 1) (hL : L.length = i)
    (hd : labels lam = L ++ A :: (e + 1) :: (c + 1) :: R)
    (hx : WordBounded n [((1 : ℤˣ), i), (1, i), (1, j)] lam)
    (hy : WordBounded n [((1 : ℤˣ), i), (1, j), (1, i)] lam) :
    weightLabels n lam = some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R)) ∧
      rungWord n [((1 : ℤˣ), i), (1, i), (1, j)] lam = eRung L (A + 1) e 1 ++ upWeb L A e c ∧
      rungWord n [((1 : ℤˣ), i), (1, j), (1, i)] lam = braidWeb L A e c ∧
      crossLayer n k [] i i [(1, j)] lam =
        whisk k [] (eRung (L ++ [A]) (e + 1) c 1) (eeCrossing k L A e (c :: R)) ∧
      crossLayer n k [(1, i)] i j [] lam =
        whisk k (eRung L (A + 1) e 1) [] (crossUpFoam k L A e c R) ∧
      crossLayer n k [(1, i)] j i [] lam =
        whisk k (eRung L (A + 1) e 1) [] (crossDownFoam k L A e c R) := by
  obtain ⟨h₀, hbj, hbij, hbiij⟩ := wordBounded_three_iff.1 hx
  obtain ⟨-, hbi, hbji, -⟩ := wordBounded_three_iff.1 hy
  have hd₁ : labels lam = (L ++ [A]) ++ (e + 1) :: (c + 1) :: R := hd.trans (by simp)
  obtain ⟨wj, ej⟩ := rungWord_of_cut (by simp; omega) hd₁ h₀ hbj
  obtain ⟨wi, ei⟩ := rungWord_of_cut hL hd h₀ hbi
  have ej' : labels (act (glRoot m) (1, j) lam) = L ++ A :: (e + 2) :: c :: R := ej.trans (by simp)
  obtain ⟨wij, eij⟩ := rungWord_of_cut (L := L) (a := A) (b := e + 1) (R := c :: R) hL ej' hbj hbij
  obtain ⟨wji, -⟩ := rungWord_of_cut (L := L ++ [A + 1]) (a := e) (b := c) (R := R)
    (i := j) (by simp; omega) (ei.trans (by simp)) hbi hbji
  obtain ⟨wiij, -⟩ := rungWord_of_cut (L := L) (a := A + 1) (b := e) (R := c :: R) hL eij hbij hbiij
  obtain ⟨cij, cji⟩ := crossFoam_adjacent_of_cut k hij hL hd
  have cii := crossFoam_same_of_cut k (L := L) (a := A) (b := e) (R := c :: R) hL ej'
  have u := act_E_comm j i lam
  refine ⟨by rw [weightLabels, if_pos h₀, hd]; simp, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rungWord_cons _ [_, _], rungWord_cons _ [_], wordAct_cons, wordAct_nil, wj, wij,
      wiij, upWeb]
  · simp only [rungWord_cons _ [_, _], rungWord_cons _ [_], wordAct_cons, wordAct_nil, wi, wji,
      u, wiij, braidWeb, downWeb]
  · simp only [crossLayer, rungWord_nil, wordAct_cons, wordAct_nil, wj, cii, crossSameFoam_eq]
  · simp only [crossLayer, rungWord_nil, wordAct_cons, wordAct_nil, wiij, cij]
  · simp only [crossLayer, rungWord_nil, wordAct_cons, wordAct_nil, u, wiij, cji]

/-- The ladders and crossings through `E_{i+1} E_i E_i` in terms of the labels. -/
theorem secondUp_of_cut (hij : (j : ℕ) = i + 1) (hL : L.length = i)
    (hd : labels lam = L ++ A :: (f + 2) :: (c + 1) :: R)
    (hx : WordBounded n [((1 : ℤˣ), j), (1, i), (1, i)] lam)
    (hy : WordBounded n [((1 : ℤˣ), i), (1, j), (1, i)] lam) :
    weightLabels n lam = some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)) ∧
      rungWord n [((1 : ℤˣ), j), (1, i), (1, i)] lam =
        downWeb L (A + 1) f c ++ eRung L A (1 + f) 1 ∧
      rungWord n [((1 : ℤˣ), i), (1, j), (1, i)] lam = braidWeb L A (f + 1) c ∧
      crossLayer n k [(1, j)] i i [] lam =
        whisk k (eRung (L ++ [A + 2]) f c 1) [] (eeCrossing k L A f ((c + 1) :: R)) ∧
      crossLayer n k [] i j [(1, i)] lam =
        whisk k [] (eRung L A (1 + f) 1) (crossUpFoam k L (A + 1) f c R) ∧
      crossLayer n k [] j i [(1, i)] lam =
        whisk k [] (eRung L A (1 + f) 1) (crossDownFoam k L (A + 1) f c R) := by
  obtain ⟨h₀, hbi, hbii, hbjii⟩ := wordBounded_three_iff.1 hx
  obtain ⟨-, -, hbji, hbiji⟩ := wordBounded_three_iff.1 hy
  have hd' : labels lam = L ++ A :: (f + 1 + 1) :: (c + 1) :: R := hd
  obtain ⟨wi, ei⟩ := rungWord_of_cut hL hd' h₀ hbi
  have ei' : labels (act (glRoot m) (1, i) lam) = L ++ (A + 1) :: (f + 1) :: (c + 1) :: R := ei
  obtain ⟨wii, eii⟩ := rungWord_of_cut hL ei' hbi hbii
  obtain ⟨wji, eji⟩ := rungWord_of_cut (L := L ++ [A + 1]) (a := f + 1) (b := c) (R := R)
    (i := j) (by simp; omega) (ei'.trans (by simp)) hbi hbji
  obtain ⟨wjii, -⟩ := rungWord_of_cut (L := L ++ [A + 2]) (a := f) (b := c) (R := R)
    (i := j) (by simp; omega) (eii.trans (by simp)) hbii hbjii
  obtain ⟨wiji, -⟩ := rungWord_of_cut (L := L) (a := A + 1) (b := f + 1) (R := c :: R) hL
    (eji.trans (by simp)) hbji hbiji
  obtain ⟨cij, cji⟩ := crossFoam_adjacent_of_cut k hij hL ei'
  have cii := crossFoam_same_of_cut k (L := L) (a := A) (b := f) (R := (c + 1) :: R) hL hd
  refine ⟨by rw [weightLabels, if_pos h₀, hd]; simp, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rungWord_cons _ [_, _], rungWord_cons _ [_], wordAct_cons, wordAct_nil, wi, wii,
      wjii, downWeb, List.append_assoc]
    simp [Nat.add_comm 1 f]
  · simp only [rungWord_cons _ [_, _], rungWord_cons _ [_], wordAct_cons, wordAct_nil, wi, wji,
      wiji, braidWeb, downWeb]
  · simp only [crossLayer, rungWord_nil, wordAct_cons, wordAct_nil, wjii, cii, crossSameFoam_eq]
  · simp only [crossLayer, rungWord_nil, wordAct_cons, wordAct_nil, wi, cij, Nat.add_comm 1 f]
  · simp only [crossLayer, rungWord_nil, wordAct_cons, wordAct_nil, wi, cji, Nat.add_comm 1 f]

/-- The braid relation between `E_i E_i E_{i+1}` and `E_{i+1} E_i E_i`, in both directions. -/
theorem braidHolds_pair_up (hij : (j : ℕ) = i + 1)
    (hx : WordBounded n [((1 : ℤˣ), i), (1, i), (1, j)] lam)
    (hy : WordBounded n [((1 : ℤˣ), j), (1, i), (1, i)] lam) :
    BraidHolds n k i i j lam ∧ BraidHolds n k j i i lam := by
  have hne : i ≠ j := fun h => by subst h; omega
  obtain ⟨hiji, -⟩ := wordBounded_reversed hne hx hy
  obtain ⟨h₀, hj, hij', hiij⟩ := wordBounded_three_iff.1 hx
  obtain ⟨-, hi, hii, -⟩ := wordBounded_three_iff.1 hy
  obtain ⟨L, A, B, C, R, hd, hL⟩ := exists_cut_three (lam := lam) hij
  have hB := (isBounded_E_iff hL hd h₀).1 hi
  have hC := (isBounded_E_iff (L := L ++ [A]) (a := B) (b := C) (R := R) (by simp; omega)
    (hd.trans (by simp)) h₀).1 hj
  obtain ⟨B', rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  obtain ⟨-, ei⟩ := rungWord_of_cut hL hd h₀ hi
  have hB' := (isBounded_E_iff hL ei hi).1 hii
  obtain ⟨f, rfl⟩ : ∃ f, B' = f + 1 := ⟨B' - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, C = c + 1 := ⟨C - 1, by omega⟩
  have hA : A + 2 ≤ n := hB'.1
  have hf : f + 3 ≤ n := hC.1
  obtain ⟨o₁, x₁, y₁, d₁, p₁, p₁'⟩ := firstUp_of_cut (k := k) hij hL hd hx hiji
  obtain ⟨-, x₂, -, d₂, p₂, p₂'⟩ := secondUp_of_cut (k := k) hij hL hd hy hiji
  constructor
  · have h := braid_iij (k := k) (L := L) (c := c) (R := R) hA hf
    simpa only [BraidHolds, braidLeft, braidRight, o₁, x₁, x₂, d₁, d₂, p₁, p₂] using h
  · have h := braid_jii (k := k) (L := L) (c := c) (R := R) hA hf
    simpa only [BraidHolds, braidLeft, braidRight, o₁, x₁, x₂, d₁, d₂, p₁', p₂'] using h.symm

open scoped Classical in
/-- On `E_i E_{i+1} E_i` the side through `E_{i+1} E_i E_i` minus the side through
`E_i E_i E_{i+1}` is `-1`; a side through an unbounded weight is zero. -/
theorem braid_sameEnds_up (hij : (j : ℕ) = i + 1)
    (hx : WordBounded n [((1 : ℤˣ), i), (1, j), (1, i)] lam) :
    FoamEq k n (weightLabels n lam) (rungWord n [((1 : ℤˣ), i), (1, j), (1, i)] lam)
      (rungWord n [((1 : ℤˣ), i), (1, j), (1, i)] lam)
      ((if WordBounded n [((1 : ℤˣ), j), (1, i), (1, i)] lam then braidLeft n k i j i lam else 0) -
        if WordBounded n [((1 : ℤˣ), i), (1, i), (1, j)] lam then braidRight n k i j i lam else 0)
      (-1) := by
  obtain ⟨h₀, hi, hji, hiji⟩ := wordBounded_three_iff.1 hx
  obtain ⟨L, A, B, C, R, hd, hL⟩ := exists_cut_three (lam := lam) hij
  have hB := (isBounded_E_iff hL hd h₀).1 hi
  obtain ⟨e, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  obtain ⟨-, ei⟩ := rungWord_of_cut hL hd h₀ hi
  have ei' : labels (act (glRoot m) (1, i) lam) = (L ++ [A + 1]) ++ e :: C :: R :=
    ei.trans (by simp)
  have hC := (isBounded_E_iff (i := j) (by simp; omega) ei' hi).1 hji
  obtain ⟨c, rfl⟩ : ∃ c, C = c + 1 := ⟨C - 1, by omega⟩
  obtain ⟨-, eji⟩ := rungWord_of_cut (i := j) (by simp; omega) ei' hi hji
  have hA := (isBounded_E_iff (L := L) (a := A + 1) (b := e + 1) (R := c :: R) hL
    (eji.trans (by simp)) hji).1 hiji
  have hA2 : A + 2 ≤ n := hA.1
  have hhj : IsBounded n (act (glRoot m) (1, j) lam) ↔ e + 2 ≤ n := by
    rw [isBounded_E_iff (L := L ++ [A]) (a := e + 1) (b := c + 1) (R := R) (by simp; omega)
      (hd.trans (by simp)) h₀]
    omega
  have hhii : IsBounded n (act (glRoot m) (1, i) (act (glRoot m) (1, i) lam)) ↔ 1 ≤ e := by
    rw [isBounded_E_iff hL ei hi]
    omega
  have hfirst : WordBounded n [((1 : ℤˣ), i), (1, i), (1, j)] lam ↔ e + 2 ≤ n := by
    rw [wordBounded_three_iff, hhj]
    refine ⟨fun h => h.2.1, fun h => ⟨h₀, h, by rwa [act_E_comm], by rwa [act_E_comm i j]⟩⟩
  have hsecond : WordBounded n [((1 : ℤˣ), j), (1, i), (1, i)] lam ↔ 1 ≤ e := by
    rw [wordBounded_three_iff, hhii]
    refine ⟨fun h => h.2.2.1, fun h => ⟨h₀, hi, h, by rwa [act_E_comm j i]⟩⟩
  by_cases h₁ : e + 2 ≤ n
  · obtain ⟨o₁, -, y₁, d₁, p₁, p₁'⟩ := firstUp_of_cut (k := k) hij hL hd (hfirst.2 h₁) hx
    rcases Nat.eq_zero_or_pos e with rfl | he
    · rw [if_neg (fun h => absurd (hsecond.1 h) (by omega)), if_pos (hfirst.2 h₁)]
      have h := (braidUp_bottom (k := k) (L := L) (c := c) (R := R) hA2).smul (-1 : k)
      rw [o₁, y₁]
      simpa [braidRight, braidFirst, d₁, p₁, p₁'] using h
    · obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
      obtain ⟨-, -, -, d₂, p₂, p₂'⟩ := secondUp_of_cut (k := k) hij hL hd (hsecond.2 he) hx
      rw [if_pos (hsecond.2 he), if_pos (hfirst.2 h₁)]
      have h := (braidUp (k := k) (L := L) (c := c) (R := R) hA2 (show f + 3 ≤ n by omega)).smul
        (-1 : k)
      rw [o₁, y₁]
      simpa [braidLeft, braidRight, braidFirst, braidSecond, d₁, p₁, p₁', d₂, p₂, p₂'] using h
  · have hb : e + 1 ≤ n := by omega
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    obtain ⟨o₂, -, y₂, d₂, p₂, p₂'⟩ :=
      secondUp_of_cut (k := k) hij hL hd (hsecond.2 (by omega)) hx
    rw [if_pos (hsecond.2 (by omega)), if_neg (fun h => h₁ (hfirst.1 h)), sub_zero, o₂, y₂]
    simpa [braidLeft, braidSecond, d₂, p₂, p₂'] using
      braidUp_top (k := k) (L := L) (c := c) (R := R) hA2 (show f + 2 = n by omega)

end FoamCat
