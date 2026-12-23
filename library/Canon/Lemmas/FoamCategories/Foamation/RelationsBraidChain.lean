/-
The braid relation of three consecutive colours at every weight.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.BraidDown
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.BraidUp
import Canon.Lemmas.FoamCategories.Foamation.BraidLayers

/-!
# Three consecutive colours

* `FoamCat.exists_chain_cut`: the labels when all orders of `i`, `i + 1`, `i + 2` go through
  bounded weights.
* `FoamCat.braidHolds_chain`: the braid relation holds for the six orders.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k] {lam : Fin m → ℤ} {i j l : Fin (m - 1)}

/-- The labels around three consecutive colours. -/
theorem exists_chain_cut (hij : (j : ℕ) = i + 1) (hjl : (l : ℕ) = j + 1) (h₀ : IsBounded n lam)
    (hi : IsBounded n (act (glRoot m) (1, i) lam)) (hj : IsBounded n (act (glRoot m) (1, j) lam))
    (hl : IsBounded n (act (glRoot m) (1, l) lam)) :
    ∃ L a b c d R, labels lam = L ++ a :: (b + 1) :: (c + 1) :: (d + 1) :: R ∧
      L.length = (i : ℕ) ∧ a + 1 ≤ n ∧ b + 2 ≤ n ∧ c + 2 ≤ n := by
  obtain ⟨L, A, B, C, D, R, hd, hL⟩ :=
    exists_cut_four (lam := lam) (i := i) (j := l) (by omega)
  have hi' := (isBounded_E_iff hL hd h₀).1 hi
  have hj' := (isBounded_E_iff (L := L ++ [A]) (a := B) (b := C) (R := D :: R) (by simp; omega)
    (hd.trans (by simp)) h₀).1 hj
  have hl' := (isBounded_E_iff (L := L ++ [A, B]) (a := C) (b := D) (R := R) (by simp; omega)
    (hd.trans (by simp)) h₀).1 hl
  exact ⟨L, A, B - 1, C - 1, D - 1, R, by
    rw [hd, Nat.sub_add_cancel hi'.2, Nat.sub_add_cancel hj'.2, Nat.sub_add_cancel hl'.2],
    hL, hi'.1, by omega, by omega⟩

/-- The four braid relations of three consecutive colours from which the other two follow. -/
theorem braidHolds_chain_four (hij : (j : ℕ) = i + 1) (hjl : (l : ℕ) = j + 1)
    (hx : WordBounded n [((1 : ℤˣ), i), (1, j), (1, l)] lam)
    (hy : WordBounded n [((1 : ℤˣ), l), (1, j), (1, i)] lam) :
    BraidHolds n k i j l lam ∧ BraidHolds n k i l j lam ∧ BraidHolds n k l j i lam ∧
      BraidHolds n k j l i lam := by
  have hil : i ≠ l := fun h => by subst h; omega
  obtain ⟨hilj, -, hjli, -⟩ := wordBounded_reversed hil hx hy
  obtain ⟨h₀, hl, hjl', hijl⟩ := wordBounded_three_iff.1 hx
  obtain ⟨-, hi, hji, hlji⟩ := wordBounded_three_iff.1 hy
  obtain ⟨-, hj, hlj', hilj'⟩ := wordBounded_three_iff.1 hilj
  obtain ⟨-, -, hli', hjli'⟩ := wordBounded_three_iff.1 hjli
  obtain ⟨L, a, b, c, d, R, hd, hL, ha, hb, hc⟩ := exists_chain_cut hij hjl h₀ hi hj hl
  have nj : ∀ x, (L ++ [x]).length = (j : ℕ) := fun x => by simp; omega
  have nl : ∀ x y, (L ++ [x, y]).length = (l : ℕ) := fun x y => by simp; omega
  have hdj : labels lam = (L ++ [a]) ++ (b + 1) :: (c + 1) :: (d + 1) :: R := hd.trans (by simp)
  have hdl : labels lam = (L ++ [a, b + 1]) ++ (c + 1) :: (d + 1) :: R := hd.trans (by simp)
  -- one letter
  obtain ⟨wl, el⟩ := rungWord_of_cut (nl a (b + 1)) hdl h₀ hl
  obtain ⟨wj, ej⟩ := rungWord_of_cut (nj a) hdj h₀ hj
  obtain ⟨wi, ei⟩ := rungWord_of_cut hL hd h₀ hi
  -- the second letter
  obtain ⟨wli, eli⟩ := rungWord_of_cut (L := L ++ [a + 1, b]) (a := c + 1) (b := d) (R := R)
    (nl _ _) (ei.trans (by simp)) hi hli'
  obtain ⟨wji, eji⟩ := rungWord_of_cut (L := L ++ [a + 1]) (a := b) (b := c) (R := (d + 1) :: R)
    (nj _) (ei.trans (by simp)) hi hji
  obtain ⟨wlj, elj⟩ := rungWord_of_cut (L := L ++ [a, b + 2]) (a := c) (b := d) (R := R)
    (nl _ _) (ej.trans (by simp)) hj hlj'
  obtain ⟨wjl, ejl⟩ := rungWord_of_cut (L := L ++ [a]) (a := b + 1) (b := c + 1) (R := d :: R)
    (nj _) (el.trans (by simp)) hl hjl'
  -- the third letter
  obtain ⟨wijl, -⟩ := rungWord_of_cut (L := L) (a := a) (b := b + 1) (R := (c + 1) :: d :: R) hL
    (ejl.trans (by simp)) hjl' hijl
  obtain ⟨wjli, -⟩ := rungWord_of_cut (L := L ++ [a + 1]) (a := b) (b := c + 1) (R := d :: R)
    (nj _) (eli.trans (by simp)) hli' hjli'
  obtain ⟨wlji, -⟩ := rungWord_of_cut (L := L ++ [a + 1, b + 1]) (a := c) (b := d) (R := R)
    (nl _ _) (eji.trans (by simp)) hji hlji
  -- the crossings
  obtain ⟨cij, cji⟩ := crossFoam_adjacent_of_cut k (lam := lam) hij hL (a := a) (b := b) (c := c)
    (R := (d + 1) :: R) hd
  obtain ⟨cij₁, cji₁⟩ := crossFoam_adjacent_of_cut k hij hL (a := a) (b := b) (c := c + 1)
    (R := d :: R) (el.trans (by simp))
  obtain ⟨cjl, clj⟩ := crossFoam_adjacent_of_cut k (lam := lam) hjl (nj a) (a := b + 1) (b := c)
    (c := d) (R := R) hdj
  obtain ⟨cjl₁, clj₁⟩ := crossFoam_adjacent_of_cut k hjl (nj (a + 1)) (a := b) (b := c) (c := d)
    (R := R) (ei.trans (by simp))
  have hdf : labels lam = L ++ a :: (b + 1) :: ([] ++ (c + 1) :: (d + 1) :: R) := hd
  have ejf : labels (act (glRoot m) (1, j) lam) =
      L ++ a :: (b + 1 + 1) :: ([] ++ c :: (d + 1) :: R) := ej.trans (by simp)
  have nf : ∀ x y, (L ++ x :: y :: ([] : List ℕ)).length = (l : ℕ) := nl
  have cil := crossFoam_far_of_cut k hL (nf _ _) hdf
  have cli := crossFoam_farInv_of_cut k hL (nf _ _) hdf
  have cil₁ := crossFoam_far_of_cut k hL (nf _ _) ejf
  have cli₁ := crossFoam_farInv_of_cut k hL (nf _ _) ejf
  have ho : weightLabels n lam =
      some (eraseZeros (L ++ [a, b + 1, c + 1, d + 1] ++ R)) := by
    rw [weightLabels, if_pos h₀, hd]; simp
  have uil := act_E_comm i l lam
  have ulj := act_E_comm l j lam
  have uij := act_E_comm i j lam
  rw [← ulj] at wijl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e := braid_ijl (k := k) (L := L) (d := d) (R := R) ha hb hc
    simp only [BraidHolds, braidLeft, braidRight, crossLayer, rungWord_cons _ [_, _],
      rungWord_cons _ [_], rungWord_nil, wordAct_cons, wordAct_nil, ho, uil, ← ulj, uij, wl, wi, wj,
      wjl, wji, wijl, wlji, wjli, cij, cij₁, cjl, cjl₁, cil, cil₁] at e ⊢
    simpa [Nat.add_assoc] using e
  · have e := braid_ilj (k := k) (L := L) (d := d) (R := R) ha hb hc
    simp only [BraidHolds, braidLeft, braidRight, crossLayer, rungWord_cons _ [_, _],
      rungWord_cons _ [_], rungWord_nil, wordAct_cons, wordAct_nil, ho, uil, ← ulj, uij, wl, wi, wj,
      wli, wlj, wijl, wlji, wjli, cij, cij₁, clj, clj₁, cil, cil₁] at e ⊢
    simpa [Nat.add_assoc] using e.symm
  · have e := braid_lji (k := k) (L := L) (d := d) (R := R) ha hb hc
    simp only [BraidHolds, braidLeft, braidRight, crossLayer, rungWord_cons _ [_, _],
      rungWord_cons _ [_], rungWord_nil, wordAct_cons, wordAct_nil, ho, uil, ← ulj, uij, wl, wi, wj,
      wjl, wji, wijl, wlji, wjli, cji, cji₁, clj, clj₁, cli, cli₁] at e ⊢
    simpa [Nat.add_assoc] using e
  · have e := braid_jli (k := k) (L := L) (d := d) (R := R) ha hb hc
    simp only [BraidHolds, braidLeft, braidRight, crossLayer, rungWord_cons _ [_, _],
      rungWord_cons _ [_], rungWord_nil, wordAct_cons, wordAct_nil, ho, uil, ← ulj, uij, wl, wi, wj,
      wli, wlj, wijl, wlji, wjli, cji, cji₁, cjl, cjl₁, cli, cli₁] at e ⊢
    simpa [Nat.add_assoc] using e

/-- The braid relation holds for the six orders of three consecutive colours. -/
theorem braidHolds_chain (hij : (j : ℕ) = i + 1) (hjl : (l : ℕ) = j + 1)
    (hx : WordBounded n [((1 : ℤˣ), i), (1, j), (1, l)] lam)
    (hy : WordBounded n [((1 : ℤˣ), l), (1, j), (1, i)] lam) :
    BraidHolds n k i j l lam ∧ BraidHolds n k i l j lam ∧ BraidHolds n k l j i lam ∧
      BraidHolds n k j l i lam ∧ BraidHolds n k l i j lam ∧ BraidHolds n k j i l lam := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := braidHolds_chain_four (k := k) hij hjl hx hy
  obtain ⟨hilj, hjil, hjli, hlij⟩ :=
    wordBounded_reversed (fun h : i = l => by subst h; omega) hx hy
  exact ⟨h₁, h₂, h₃, h₄,
    h₂.swap_left (.inl (by omega)) (fun h : i = j => by subst h; omega) hilj hjli,
    h₄.swap_right (.inr (by omega)) (fun h : j = i => by subst h; omega) hjli hilj⟩

end FoamCat
