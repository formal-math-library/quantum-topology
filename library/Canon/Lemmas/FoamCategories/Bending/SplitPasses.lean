/-
A thin rung passes a splitting of a thick rung of the neighbouring colour.
-/
import Canon.Lemmas.FoamCategories.Bending.BlockValues
import Canon.Lemmas.FoamCategories.Bending.BottomSplit
import Canon.Lemmas.FoamCategories.Bending.CrossDrawing

/-!
# A thin rung past the splitting of a thick rung

The crossings of a rung with a ladder of the other colour commute with the crossings inside the
ladder, so passing a thick rung and splitting it is splitting it and passing its rungs.

* `FoamCat.thickSplit_mul_crossUpPass`, `FoamCat.thickSplit_mul_crossDownPass`.
-/

universe u

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra FoamCat.Strands MvPolynomial

noncomputable section

namespace FoamCat

namespace Strands

variable {σ : Type*} [DecidableEq σ] {k : Type*} [CommRing k]

/-- A word on the names from the next one on is the word moved up by one. -/
theorem wordDemazure_succ_names (v : ℕ → σ) : ∀ (l : List ℕ) (f : MvPolynomial σ k),
    wordDemazure (fun p => v (p + 1)) l f = wordDemazure v (l.map (· + 1)) f
  | [], _ => rfl
  | a :: l, f => by
    simp only [List.map_cons, wordDemazure, LinearMap.comp_apply, wordDemazure_succ_names v l f]

variable {I : Type*}

/-- The product of the factors of one strand with a block does not see an exchange in the
block. -/
theorem rename_swap_prod_crossFactor (F : I → I → MvPolynomial (Fin 2) k) (c d : I) {v : ℕ → σ}
    {N : ℕ} (hv : Set.InjOn v (Set.Iio N)) {r b : ℕ} (hr : r < N) (hb : 1 ≤ b) (hb' : b < r) :
    rename (Equiv.swap (v b) (v (b + 1)))
        (∏ j ∈ Finset.range r, crossFactor F c d (X (v (j + 1))) (X (v 0))) =
      ∏ j ∈ Finset.range r, crossFactor F c d (X (v (j + 1))) (X (v 0) : MvPolynomial σ k) := by
  obtain ⟨i, rfl⟩ : ∃ i, b = i + 1 := ⟨b - 1, by omega⟩
  rw [map_prod]
  conv_rhs => rw [← prod_swap_succ _ hb']
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  have hne : ∀ a a', a < N → a' < N → a ≠ a' → v a ≠ v a' := fun a a' ha ha' h e => h (hv ha ha' e)
  rw [rename_crossFactor', rename_X, rename_X,
    Equiv.swap_apply_of_ne_of_ne (hne 0 (i + 1) (by omega) (by omega) (by omega))
      (hne 0 (i + 1 + 1) (by omega) (by omega) (by omega))]
  congr 2
  rcases eq_or_ne j i with rfl | h1
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
  rcases eq_or_ne j (i + 1) with rfl | h2
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
    Equiv.swap_apply_of_ne_of_ne (hne (j + 1) (i + 1) (by omega) (by omega) (by omega))
      (hne (j + 1) (i + 1 + 1) (by omega) (by omega) (by omega))]

end Strands

variable {k : Type u} [CommRing k] [IsDomain k] {n : ℕ} {L R : List ℕ}
  {Γ : Quiver.{0} (Fin 2)}

/-- **A strand past a block commutes with the crossings of the block.** -/
theorem longWord_mul_rightWord {ν : Multiset (Fin 2)} {c d : Fin 2} (hne : c ≠ d) {m : ℕ}
    (hy : ((c :: List.replicate m d : List (Fin 2)) : Multiset (Fin 2)) = ν) :
    tauWord (orientedDatum (k := k) Γ) (ν := ν) (rightWord 0 m) *
        tauWord (orientedDatum Γ) (longWord 1 m) *
          wordIdem (orientedDatum Γ) ν (c :: List.replicate m d) =
      tauWord (orientedDatum Γ) (longWord 0 m) * tauWord (orientedDatum Γ) (rightWord 0 m) *
          wordIdem (orientedDatum Γ) ν (c :: List.replicate m d) := by
  classical
  have hcard : Multiset.card ν = m + 1 := by
    rw [card_of_word hy]
    simp
  let s := Seq.ofWord (c :: List.replicate m d) hy
  let e : Naming ν s.1 := ⟨Equiv.refl _, s.2⟩
  have he : e.seq = s := rfl
  let v : ℕ → Fin (Multiset.card ν) := fun p =>
    ⟨p % Multiset.card ν, Nat.mod_lt _ (by omega)⟩
  have hev : ∀ p : Fin (Multiset.card ν), e.name p = v p := fun p =>
    Fin.ext (Nat.mod_eq_of_lt p.isLt).symm
  have hv : Set.InjOn v (Set.Iio (Multiset.card ν)) := fun i hi j hj h => by
    simpa [v, Nat.mod_eq_of_lt (Set.mem_Iio.1 hi), Nat.mod_eq_of_lt (Set.mem_Iio.1 hj)] using h
  have h0 : s.1 (v 0) = c :=
    Seq.ofWord_apply hy (u := []) (v := List.replicate m d) rfl _ (by simp [v])
  have hj : ∀ j, 1 ≤ j → j ≤ m → s.1 (v j) = d := fun j h1 h2 =>
    Seq.ofWord_apply hy (u := c :: List.replicate (j - 1) d) (v := List.replicate (m - j) d)
      (s := d)
      (by
        simp only [List.cons_append, ← List.replicate_succ, List.replicate_append_replicate,
          show j - 1 + (m - j + 1) = m by omega]) _
      (by simp [v, Nat.mod_eq_of_lt (show j < Multiset.card ν by omega)]; omega)
  obtain ⟨e', hu', hv', -, hP⟩ := acts_moveRight_of_ne (k := k) (Γ := Γ) hne m 0 e (by omega)
    (v 0) (fun j => v (j + 1)) (hev _) h0
    (fun j h => by rw [hev]; simp [Nat.add_comm 1 j])
    fun j h => hj _ (by omega) (by omega)
  have hev' : ∀ p : Fin (Multiset.card ν), e'.name p = v (p + 1) := fun p => by
    rcases Nat.lt_or_ge p.1 m with h | h
    · rw [← hv' _ h]
      congr 1
      exact Fin.ext (by simp)
    · have hp : p.1 = m := by have := p.isLt; omega
      rw [show p = ⟨0 + m, by omega⟩ from Fin.ext (by simp [hp]), hu']
      exact Fin.ext (by simp [v, hcard])
  have hL := acts_tauWord_same (Γ := Γ) (k := k) hev (l := longWord 1 m) fun b hb => by
    have h := mem_longWord hb
    exact ⟨by omega, (hj b h.1 (by omega)).trans (hj (b + 1) (by omega) (by omega)).symm⟩
  have hL' := acts_tauWord_same (Γ := Γ) (k := k) (e := e') (v := fun p => v (p + 1)) hev'
    (l := longWord 0 m) fun b hb => by
      have h := mem_longWord hb
      exact ⟨by omega, (hj (b + 1) (by omega) (by omega)).trans
        (hj (b + 1 + 1) (by omega) (by omega)).symm⟩
  rw [wordIdem_of_eq hy, show Seq.ofWord (c :: List.replicate m d) hy = e.seq from he.symm]
  refine mul_idem_eq_of_acts (hL.mul hP) (hP.mul hL') fun f => ?_
  rw [wordDemazure_succ_names, ← longWord_succ_start,
    wordDemazure_invariant_mul (v := v)
      (fun b hb => ne_succ hv (by have := mem_longWord hb; omega)) fun b hb => by
        have h := mem_longWord hb
        exact rename_swap_prod_crossFactor (arrowFactor Γ) c d hv (by omega) h.1 (by omega)]

variable {p r f q c : ℕ}

/-- **Splitting a thick rung, then passing its rungs with a rung of the left colour.** -/
theorem thickSplit_mul_crossUpPass (hp : p + 1 ≤ n) (hr : r + 2 ≤ n) (hf : r + 1 + f ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [p, 1, r + 1 + f] ++ R)))
      (eRung L p (r + 1) 1 ++ eRung (L ++ [p]) 1 f (r + 1))
      (ladder (L ++ [p + 1]) 0 (r + 1) f ++ eRung L p 0 1)
      (whisk k (eRung L p (r + 1) 1) [] (thickSplit k (L ++ [p]) 1 R (r + 1) f) *
        crossUpPass k L p R (r + 1) f)
      (thickUp k L p (r + 1) f R *
        whisk k [] (eRung L p 0 1) (thickSplit k (L ++ [p + 1]) 0 R (r + 1) f)) := by
  classical
  obtain ⟨Γ, -, -, hG⟩ := exists_thinRelationsHold k n
  let m := r + 1
  let ν : Multiset (Fin 2) := ((0 :: List.replicate m 1 : List (Fin 2)) : Multiset (Fin 2))
  have : Fintype (WordOf ν) := Fintype.ofEquiv _ seqEquivWord
  let y : WordOf ν := ⟨0 :: List.replicate m 1, rfl⟩
  let z : WordOf ν := ⟨List.replicate m 1 ++ [0],
    Multiset.coe_eq_coe.2 (List.perm_append_singleton _ _)⟩
  let a : ℤ × ℤ × ℤ := ((p : ℤ), ((1 : ℕ) : ℤ), ((m + f : ℕ) : ℤ))
  let hR := hG L R
  let T := eRung L p m 1
  let E := eRung L p 0 1
  let o := some (eraseZeros (L ++ [p, 1, m + f] ++ R))
  have hfit : WordFits n [(0 : Fin 2)] a :=
    ⟨trivial, by simp [a, RungFits]; omega⟩
  have hby : IsBlockAt k n L R a 1 (L ++ [p]) R (fun A g => ((p : ℤ), ((A : ℤ), (g : ℤ)))) y.1
      [0] m [] 1 f :=
    ⟨isUprights_one p, by simp [y], by simp [a], trivial, by omega, hf⟩
  have hbz : IsBlockAt k n L R a 1 (L ++ [p + 1]) R
      (fun A g => (((p + 1 : ℕ) : ℤ), ((A : ℤ), (g : ℤ)))) z.1 [] m [0] 0 f :=
    ⟨isUprights_one (p + 1), by simp [z], by simp [a, colourShift], hfit, by omega, hf⟩
  have hT : thinWord n L [0] (((p : ℤ), (((1 + m : ℕ)) : ℤ), (f : ℤ))) = T := by
    rw [thinWord_one, thinRung_zero rfl (b := m) (by push_cast; ring) hp (by omega)]
  have hE : thinWord n L [0] a = E := by
    rw [thinWord_one, thinRung_zero rfl (b := 0) (by simp) hp (by omega)]
  have hlab : thinLabels L R a = o := by
    simp only [thinLabels, a, o, Int.toNat_natCast]
  have hly : thinWord n L y.1 a = T ++ ladder (L ++ [p]) 1 m f := by
    rw [hby.thinWord_eq, hT]
    simp
  have hlz : thinWord n L z.1 a = ladder (L ++ [p + 1]) 0 m f ++ E := by
    rw [hbz.thinWord_eq, hE]
    simp
  have dy := hby.draws_longCross (hR := hR)
  have dz := hbz.draws_longCross (hR := hR)
  have dP := draws_crossUpPass (hR := hR) (p := p) (v := []) (a := a) trivial (r := m) (f := f)
    (u := []) (y := y) (z := z) (by simp [y]) (by simp [z]) (by simp [a]) hp hr hf
  simp only [blockFoam, hT, hE, thinWord_nil, List.length_nil, List.length_singleton,
    whisk_nil] at dy dz dP
  have key := (dy.mul dP).foamEq (dP.mul dz)
    (longWord_mul_rightWord (Γ := Γ) (by decide) rfl)
  rw [hlab, hly, hlz] at key
  -- merging and splitting on both sides
  have hw : wordAct (webAct n) E o = ladderLabels (L ++ [p + 1]) 0 m f R := by
    rw [← hE, ← hlab, hbz.labels_below]
  have hw₀ : wordAct (webAct n) [] o = ladderLabels (L ++ [p]) 1 m f R := by
    rw [wordAct_nil]
    simp [o, ladderLabels]
  have hS := whisk_mem (k := k) T []
    (thickSplit_mem (k := k) (n := n) (L := L ++ [p]) (A := 1) (R := R) (r := m) (f := f)
      (by omega) hf) hw₀ (o := o) rfl rfl
  have hM := whisk_mem (k := k) T []
    (thickMerge_mem (k := k) (n := n) (L := L ++ [p]) (A := 1) (R := R) (r := m) (f := f)
      (by omega) hf) hw₀ (o := o) rfl rfl
  have hst := whisk_mem (k := k) T []
    (ladderStair_mem (k := k) (n := n) (L := L ++ [p]) (A := 1) (R := R) (r := m) (f := f)
      (by omega)) hw₀ (o := o) rfl rfl
  have hS' := whisk_mem (k := k) [] E
    (thickSplit_mem (k := k) (n := n) (L := L ++ [p + 1]) (A := 0) (R := R) (r := m) (f := f)
      (by omega) hf) hw rfl rfl
  have hP := crossUpPass_mem (k := k) (n := n) (L := L) (p := p) (R := R) (r := m) (f := f)
    hp hr hf
  have hUm := thickUp_mem (k := k) (n := n) L p m f R hp hr hf
  have e₁ := (thickMerge_mul_thickUp (k := k) (n := n) (L := L) (p := p) (R := R) (r := r)
    (f := f) hp hr hf).mul_right hS'
  have e₂ := FoamEq.mul_left hP ((thickMerge_mul_thickSplit (k := k) (n := n)
    (L := L ++ [p + 1]) (A := 0) (R := R) (r := m) (f := f) (by omega) hf).whisk [] E hw rfl rfl)
  have e₃ := ((thickMerge_mul_thickSplit (k := k) (n := n) (L := L ++ [p]) (A := 1) (R := R)
    (r := m) (f := f) (by omega) hf).whisk (o := o) T [] hw₀
    rfl rfl).mul_right (z := ladder (L ++ [p + 1]) 0 m f ++ E) (by simpa [T, E, o] using hP)
  -- merging can be cancelled
  have hid := (thickSplit_mul_stair_mul_thickMerge (k := k) (n := n) (L := L ++ [p]) (A := 1)
    (R := R) (r := m) (f := f) (by omega) hf).whisk (o := o) T []
    hw₀ rfl rfl
  simp only [T, E, m, o, map_mul, map_one, List.nil_append, List.append_nil, mul_assoc]
    at e₁ e₂ e₃ key hid hS hS' hM hst hP hUm ⊢
  have eM := e₃.trans (key.trans (e₂.symm.trans e₁.symm))
  have h₁ := FoamEq.mul_left (mul_mem_cells hS hst) eM
  have h₂ := hid.mul_right (mul_mem_cells hS hP)
  have h₃ := hid.mul_right (mul_mem_cells hUm hS')
  simp only [one_mul, mul_assoc] at h₁ h₂ h₃
  exact h₂.symm.trans (h₁.trans h₃)

/-- **Splitting a thick rung, then passing its rungs with a rung of the right colour.** -/
theorem thickSplit_mul_crossDownPass (hc : c + 1 ≤ n) (hq : r + q + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [r + 1 + q, c + 1] ++ R)))
      (eRung (L ++ [r + 1]) q c 1 ++ eRung L 0 q (r + 1))
      (ladder L 0 (r + 1) (1 + q) ++ eRung L (r + 1 + q) c 1)
      (whisk k (eRung (L ++ [r + 1]) q c 1) [] (thickSplit k L 0 ((c + 1) :: R) (r + 1) q) *
        crossDownPass k L c R (r + 1) q)
      (thickDown k L (r + 1) q c R *
        whisk k [] (eRung L (r + 1 + q) c 1) (thickSplit k L 0 (c :: R) (r + 1) (1 + q))) := by
  classical
  obtain ⟨Γ, -, -, hG⟩ := exists_thinRelationsHold k n
  let m := r + 1
  let ν : Multiset (Fin 2) := ((1 :: List.replicate m 0 : List (Fin 2)) : Multiset (Fin 2))
  have : Fintype (WordOf ν) := Fintype.ofEquiv _ seqEquivWord
  let y : WordOf ν := ⟨1 :: List.replicate m 0, rfl⟩
  let z : WordOf ν := ⟨List.replicate m 0 ++ [1],
    Multiset.coe_eq_coe.2 (List.perm_append_singleton _ _)⟩
  let a : ℤ × ℤ × ℤ := (((0 : ℕ) : ℤ), ((m + q : ℕ) : ℤ), ((c + 1 : ℕ) : ℤ))
  let hR := hG L R
  let T := eRung (L ++ [m]) q c 1
  let E := eRung L (m + q) c 1
  let o := some (eraseZeros (L ++ [m + q, c + 1] ++ R))
  have hfit : WordFits n [(1 : Fin 2)] a :=
    ⟨trivial, by simp [a, RungFits, m]; omega⟩
  have hby : IsBlockAt k n L R a 0 L ((c + 1) :: R)
      (fun A g => ((A : ℤ), ((g : ℤ), ((c + 1 : ℕ) : ℤ)))) y.1 [1] m [] 0 q :=
    ⟨isUprights_zero (c + 1), by simp [y], by simp [a], trivial, by omega, by omega⟩
  have hbz : IsBlockAt k n L R a 0 L (c :: R)
      (fun A g => ((A : ℤ), ((g : ℤ), (c : ℤ)))) z.1 [] m [1] 0 (1 + q) :=
    ⟨isUprights_zero c, by simp [z], by simp [a, colourShift]; omega, hfit, by omega, by omega⟩
  have hT : thinWord n L [1] ((((0 + m : ℕ)) : ℤ), (q : ℤ), ((c + 1 : ℕ) : ℤ)) = T := by
    rw [thinWord_one, thinRung_one (x := m) (b := q) (c := c) (by simp) rfl (by push_cast; ring)
      (by omega) (by omega)]
  have hE : thinWord n L [1] a = E := by
    rw [thinWord_one, thinRung_one (x := 0) (b := m + q) (c := c) (by simp) rfl
      (by push_cast; ring) (by omega) (by omega)]
    simp [E, eRung, mergeWord, splitWord, eraseZeros]
  have hlab : thinLabels L R a = o := by
    simp only [thinLabels, a, o, Int.toNat_natCast]
    simp [eraseZeros]
  have hly : thinWord n L y.1 a = T ++ ladder L 0 m q := by
    rw [hby.thinWord_eq, hT]
    simp
  have hlz : thinWord n L z.1 a = ladder L 0 m (1 + q) ++ E := by
    rw [hbz.thinWord_eq, hE]
    simp
  have dy := hby.draws_longCross (hR := hR)
  have dz := hbz.draws_longCross (hR := hR)
  have dP := draws_crossDownPass (hR := hR) (c := c) (v := []) (a := a) trivial (r := m) (q := q)
    (u := []) (y := y) (z := z) (by simp [y]) (by simp [z]) (by simp [a]) hc (by omega)
  simp only [blockFoam, hT, hE, thinWord_nil, List.length_nil, List.length_singleton,
    whisk_nil] at dy dz dP
  have key := (dy.mul dP).foamEq (dP.mul dz)
    (longWord_mul_rightWord (Γ := Γ) (by decide) rfl)
  rw [hlab, hly, hlz] at key
  -- merging and splitting on both sides
  have hw : wordAct (webAct n) E o = ladderLabels L 0 m (1 + q) (c :: R) := by
    rw [← hE, ← hlab, hbz.labels_below]
  have ho : ladderLabels L 0 m q ((c + 1) :: R) = o := by
    simp [ladderLabels, o, eraseZeros]
  have hw₀ : wordAct (webAct n) [] o = ladderLabels L 0 m q ((c + 1) :: R) := by
    rw [wordAct_nil, ho]
  have hS := whisk_mem (k := k) T []
    (thickSplit_mem (k := k) (n := n) (L := L) (A := 0) (R := (c + 1) :: R) (r := m) (f := q)
      (by omega) (by omega)) hw₀ rfl rfl
  have hM := whisk_mem (k := k) T []
    (thickMerge_mem (k := k) (n := n) (L := L) (A := 0) (R := (c + 1) :: R) (r := m) (f := q)
      (by omega) (by omega)) hw₀ rfl rfl
  have hst := whisk_mem (k := k) T []
    (ladderStair_mem (k := k) (n := n) (L := L) (A := 0) (R := (c + 1) :: R) (r := m) (f := q)
      (by omega)) hw₀ rfl rfl
  have hS' := whisk_mem (k := k) [] E
    (thickSplit_mem (k := k) (n := n) (L := L) (A := 0) (R := c :: R) (r := m) (f := 1 + q)
      (by omega) (by omega)) hw rfl rfl
  have hP := crossDownPass_mem (k := k) (n := n) (L := L) (c := c) (R := R) (r := m) (q := q)
    hc (by omega)
  have hUm := thickDown_mem (k := k) (n := n) L q m c R hc (by omega)
  rw [← eRung_empty L q m, ← eRung_empty L (1 + q) m] at hUm
  have e₁ := (thickMerge_mul_thickDown (k := k) (n := n) (L := L) (c := c) (R := R) (r := r)
    (q := q) hc hq).mul_right hS'
  have e₂ := FoamEq.mul_left hP ((thickMerge_mul_thickSplit (k := k) (n := n)
    (L := L) (A := 0) (R := c :: R) (r := m) (f := 1 + q) (by omega) (by omega)).whisk [] E hw
      rfl rfl)
  have e₃ := ((thickMerge_mul_thickSplit (k := k) (n := n) (L := L) (A := 0) (R := (c + 1) :: R)
    (r := m) (f := q) (by omega) (by omega)).whisk (o := o) T [] hw₀
    rfl rfl).mul_right (z := ladder L 0 m (1 + q) ++ E) (by simpa [T, E, o] using hP)
  -- merging can be cancelled
  have hid := (thickSplit_mul_stair_mul_thickMerge (k := k) (n := n) (L := L) (A := 0)
    (R := (c + 1) :: R) (r := m) (f := q) (by omega) (by omega)).whisk (o := o) T [] hw₀ rfl rfl
  simp only [T, E, m, o, map_mul, map_one, List.nil_append, List.append_nil, mul_assoc]
    at e₁ e₂ e₃ key hid hS hS' hM hst hP hUm ⊢
  have eM := e₃.trans (key.trans (e₂.symm.trans e₁.symm))
  have h₁ := FoamEq.mul_left (mul_mem_cells hS hst) eM
  have h₂ := hid.mul_right (mul_mem_cells hS hP)
  have h₃ := hid.mul_right (mul_mem_cells hUm hS')
  simp only [one_mul, mul_assoc] at h₁ h₂ h₃
  exact h₂.symm.trans (h₁.trans h₃)

end FoamCat
