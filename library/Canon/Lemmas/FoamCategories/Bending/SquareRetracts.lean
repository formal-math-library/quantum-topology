/-
The webs of two thick rungs as retracts of thin ladders.
-/
import Canon.Lemmas.FoamCategories.Bending.BlockDrawing
import Canon.Lemmas.FoamCategories.Bending.BlockValues
import Canon.Lemmas.FoamCategories.Bending.SquareTransfer

/-!
# Two thick rungs as a retract of their ladders

Two thick rungs standing one above the other, the lower of the colour `0` into an empty upright,
the upper of the colour `1` out of the whole right upright, are a retract of their ladders. Inside
a thin word this makes the web with two thick rungs a retract of the ladder of the word.

* `FoamCat.FoamEq.stack_mul`: composites of two foams standing one above the other.
* `FoamCat.twoSplits`, `FoamCat.twoMerges`: between the two rungs and their ladders.
* `FoamCat.exists_isRetractAt_blocks`: the retract, with the projector of the two blocks.
-/

universe u

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra FoamCat.Strands MvPolynomial

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- **Foams standing one above the other** are composed each for itself. -/
theorem FoamEq.stack_mul {o o' : Option (List ℕ)} {s t t' x y z : List WebStep}
    {p p' q q' : FoamCell k} (hx : wordAct (webAct n) x o = o')
    (hp : p ∈ foamCells k n o' s t)
    (hp' : p' ∈ foamCells k n o' t t') (hq : q ∈ foamCells k n o x y)
    (hq' : q' ∈ foamCells k n o y z) :
    FoamEq k n o (s ++ x) (t' ++ z)
      (PresentedBicategory.whisk k [] x p * PresentedBicategory.whisk k t [] q *
        (PresentedBicategory.whisk k [] y p' * PresentedBicategory.whisk k t' [] q'))
      (PresentedBicategory.whisk k [] x (p * p') * PresentedBicategory.whisk k t' [] (q * q')) := by
  have e := (FoamEq.mul_left (whisk_mem [] x hp hx (X := s ++ x) (Y := t ++ x) rfl rfl)
    (FoamEq.exchange hq hx hp').symm).mul_right
    (whisk_mem t' [] hq' (wordAct_nil _) (X := t' ++ y) (Y := t' ++ z) (by simp) (by simp))
  simp only [map_mul, mul_assoc] at e ⊢
  exact e

/-- Equal foams standing one above the other. -/
theorem FoamEq.stack {o o' : Option (List ℕ)} {s t x y : List WebStep}
    {p p' q q' : FoamCell k} (hx : wordAct (webAct n) x o = o')
    (hp : p ∈ foamCells k n o' s t) (ep : FoamEq k n o' s t p p')
    (hq : q ∈ foamCells k n o x y) (eq' : FoamEq k n o x y q q') :
    FoamEq k n o (s ++ x) (t ++ y)
      (PresentedBicategory.whisk k [] x p * PresentedBicategory.whisk k t [] q)
      (PresentedBicategory.whisk k [] x p' * PresentedBicategory.whisk k t [] q') :=
  (ep.whisk [] x hx rfl rfl).mul (whisk_mem _ _ hp hx rfl rfl)
    (eq'.whisk t [] (wordAct_nil _) (by simp) (by simp))
    (whisk_mem t [] hq (wordAct_nil _) (by simp) (by simp))

variable (k) (L : List ℕ) (q A B : ℕ) (R : List ℕ)

/-- The ladders of two thick rungs. -/
abbrev twoLadders : List WebStep :=
  ladder (L ++ [A]) q B 0 ++ ladder L 0 A q

/-- Two thick rungs, the lower into an empty upright. -/
abbrev twoRungsWeb : List WebStep :=
  eRung (L ++ [A]) q 0 B ++ eRung L 0 q A

/-- The splitting of two thick rungs into their ladders. -/
def twoSplits : FoamCell k :=
  whisk k [] (eRung L 0 q A) (thickSplit k (L ++ [A]) q R B 0) *
    whisk k (ladder (L ++ [A]) q B 0) [] (thickSplit k L 0 (B :: R) A q)

/-- The staircases and mergings of the ladders into two thick rungs. -/
def twoMerges : FoamCell k :=
  whisk k [] (ladder L 0 A q)
      (ladderStair k (L ++ [A]) q R B 0 * thickMerge k (L ++ [A]) q R B 0) *
    whisk k (eRung (L ++ [A]) q 0 B) []
      (ladderStair k L 0 (B :: R) A q * thickMerge k L 0 (B :: R) A q)

variable {k L q A B R}

/-- The labels between the two rungs. -/
theorem wordAct_lower (hA : A ≤ n) :
    wordAct (webAct n) (eRung L 0 q A) (ladderLabels L 0 A q (B :: R)) =
        ladderLabels (L ++ [A]) q B 0 R ∧
      wordAct (webAct n) (ladder L 0 A q) (ladderLabels L 0 A q (B :: R)) =
        ladderLabels (L ++ [A]) q B 0 R := by
  rw [wordAct_eRung_ladder (by omega), wordAct_ladder (by omega)]
  simp [ladderLabels]

/-- Splitting two rungs is a foam. -/
theorem twoSplits_mem (hA : A + q ≤ n) (hB : q + B ≤ n) :
    twoSplits k L q A B R ∈ foamCells k n (ladderLabels L 0 A q (B :: R))
      (twoRungsWeb L q A B) (twoLadders L q A B) :=
  mul_mem_cells
    (whisk_mem _ _ (thickSplit_mem hB (by omega)) (wordAct_lower (by omega)).1 rfl rfl)
    (whisk_mem _ _ (thickSplit_mem (by omega) hA) (wordAct_nil _) (by simp) (by simp))

/-- Merging two ladders is a foam. -/
theorem twoMerges_mem (hA : A + q ≤ n) (hB : q + B ≤ n) :
    twoMerges k L q A B R ∈ foamCells k n (ladderLabels L 0 A q (B :: R))
      (twoLadders L q A B) (twoRungsWeb L q A B) :=
  mul_mem_cells
    (whisk_mem _ _ (mul_mem_cells (ladderStair_mem hB) (thickMerge_mem hB (by omega)))
      (wordAct_lower (by omega)).2 rfl rfl)
    (whisk_mem _ _ (mul_mem_cells (ladderStair_mem (by omega)) (thickMerge_mem (by omega) hA))
      (wordAct_nil _) (by simp) (by simp))

/-- Splitting and merging two rungs. -/
theorem twoSplits_mul_twoMerges (hA : A + q ≤ n) (hB : q + B ≤ n) :
    FoamEq k n (ladderLabels L 0 A q (B :: R)) (twoRungsWeb L q A B) (twoRungsWeb L q A B)
      (twoSplits k L q A B R * twoMerges k L q A B R) 1 := by
  have hS₂ := thickSplit_mem (k := k) (n := n) (L := L ++ [A]) (A := q) (R := R) (r := B) (f := 0)
    hB (by omega)
  have hS₁ := thickSplit_mem (k := k) (n := n) (L := L) (A := 0) (R := B :: R) (r := A) (f := q)
    (by omega) hA
  have hM₂ := mul_mem_cells
    (ladderStair_mem (k := k) (n := n) (L := L ++ [A]) (A := q) (R := R) (r := B) (f := 0) hB)
    (thickMerge_mem hB (by omega))
  have hM₁ := mul_mem_cells
    (ladderStair_mem (k := k) (n := n) (L := L) (A := 0) (R := B :: R) (r := A) (f := q)
      (by omega))
    (thickMerge_mem (by omega) hA)
  have e₂ := thickSplit_mul_stair_mul_thickMerge (k := k) (n := n) (L := L ++ [A]) (A := q)
    (R := R) (r := B) (f := 0) hB (by omega)
  have e₁ := thickSplit_mul_stair_mul_thickMerge (k := k) (n := n) (L := L) (A := 0)
    (R := B :: R) (r := A) (f := q) (by omega) hA
  rw [mul_assoc] at e₁ e₂
  have hw := wordAct_lower (n := n) (L := L) (q := q) (B := B) (R := R) (A := A) (by omega)
  refine (FoamEq.stack_mul hw.1 hS₂ hM₂ hS₁ hM₁).trans ?_
  refine (FoamEq.stack hw.1 (mul_mem_cells hS₂ hM₂) e₂ (mul_mem_cells hS₁ hM₁) e₁).trans ?_
  rw [map_one, map_one, one_mul]

/-- Merging and splitting two rungs. -/
theorem twoMerges_mul_twoSplits (hA : A + q ≤ n) (hB : q + B ≤ n) :
    FoamEq k n (ladderLabels L 0 A q (B :: R)) (twoLadders L q A B) (twoLadders L q A B)
      (twoMerges k L q A B R * twoSplits k L q A B R)
      (whisk k [] (ladder L 0 A q) (ladderStair k (L ++ [A]) q R B 0) *
          whisk k (ladder (L ++ [A]) q B 0) [] (ladderStair k L 0 (B :: R) A q) *
        (whisk k (ladder (L ++ [A]) q B 0) [] (longCross k L 0 (B :: R) A q) *
          whisk k [] (ladder L 0 A q) (longCross k (L ++ [A]) q R B 0))) := by
  have hS₂ := thickSplit_mem (k := k) (n := n) (L := L ++ [A]) (A := q) (R := R) (r := B) (f := 0)
    hB (by omega)
  have hS₁ := thickSplit_mem (k := k) (n := n) (L := L) (A := 0) (R := B :: R) (r := A) (f := q)
    (by omega) hA
  have hT₂ := ladderStair_mem (k := k) (n := n) (L := L ++ [A]) (A := q) (R := R) (r := B) (f := 0)
    hB
  have hT₁ := ladderStair_mem (k := k) (n := n) (L := L) (A := 0) (R := B :: R) (r := A) (f := q)
    (by omega)
  have hM₂ := thickMerge_mem (k := k) (n := n) (L := L ++ [A]) (A := q) (R := R) (r := B) (f := 0)
    hB (by omega)
  have hM₁ := thickMerge_mem (k := k) (n := n) (L := L) (A := 0) (R := B :: R) (r := A) (f := q)
    (by omega) hA
  have l₂ := thickMerge_mul_thickSplit (k := k) (n := n) (L := L ++ [A]) (A := q) (R := R)
    (r := B) (f := 0) hB (by omega)
  have l₁ := thickMerge_mul_thickSplit (k := k) (n := n) (L := L) (A := 0) (R := B :: R)
    (r := A) (f := q) (by omega) hA
  have hl₂ := l₂.mem_cells (mul_mem_cells hM₂ hS₂)
  have hl₁ := l₁.mem_cells (mul_mem_cells hM₁ hS₁)
  have hw := wordAct_lower (n := n) (L := L) (q := q) (B := B) (R := R) (A := A) (by omega)
  refine (FoamEq.stack_mul hw.2 (mul_mem_cells hT₂ hM₂) hS₂ (mul_mem_cells hT₁ hM₁)
    hS₁).trans ?_
  rw [mul_assoc (ladderStair k (L ++ [A]) q R B 0), mul_assoc (ladderStair k L 0 (B :: R) A q)]
  refine (FoamEq.stack hw.2 (mul_mem_cells hT₂ (mul_mem_cells hM₂ hS₂))
    (FoamEq.mul_left hT₂ l₂) (mul_mem_cells hT₁ (mul_mem_cells hM₁ hS₁))
    (FoamEq.mul_left hT₁ l₁)).trans ?_
  refine (FoamEq.stack_mul hw.2 hT₂ hl₂ hT₁ hl₁).symm.trans ?_
  exact FoamEq.mul_left
    (mul_mem_cells (whisk_mem _ _ hT₂ hw.2 rfl rfl)
      (whisk_mem _ _ hT₁ (wordAct_nil _) (by simp) (by simp)))
    (FoamEq.exchange hl₁ hw.2 hl₂)

section Retract

variable {Γ : Quiver.{0} (Fin 2)} {Λ : Type*} [DecidableEq Λ] {col : Λ → Fin 2}
  {a : ℤ × ℤ × ℤ} {ν : Multiset (Fin 2)} [Fintype (WordOf ν)]
  {hR : ThinRelationsHold k n L R (orientedDatum (k := k) Γ)} {y : WordOf ν}
  {u v : List (Fin 2)} [IsDomain k]

/-- **The web of two thick rungs is a retract** of the ladder of its word, with the projector of
the two blocks. -/
theorem exists_isRetractAt_blocks
    (hy : y.1 = u ++ (List.replicate B 1 ++ (List.replicate A 0 ++ v)))
    (hv : a + wordShift v = (((0 : ℕ) : ℤ), ((A + q : ℕ) : ℤ), (B : ℤ))) (hfit : WordFits n v a)
    (hA : A + q ≤ n) (hB : q + B ≤ n) (e : Naming ν col) (he : e.seq = Seq.ofWord y.1 y.2)
    {w : ℕ → Λ} (hev : ∀ p : Fin (Multiset.card ν), e.name p = w p) {S : Set ℕ}
    (hS : ∀ p, p ∈ S ↔ (u.length ≤ p ∧ p + 1 < u.length + B) ∨
      (u.length + B ≤ p ∧ p + 1 < u.length + B + A))
    (hcol : ∀ p ∈ S, col (w p) = col (w (p + 1))) {W : WebsFrom k n (thinLabels L R a)}
    (hW : W.word = thinWord n L u ((A : ℤ), ((q + B : ℕ) : ℤ), ((0 : ℕ) : ℤ)) ++
      twoRungsWeb L q A B ++ thinWord n L v a)
    (hι : whisk k (thinWord n L u ((A : ℤ), ((q + B : ℕ) : ℤ), ((0 : ℕ) : ℤ))) (thinWord n L v a)
      (twoSplits k L q A B R) ∈ foamCells k n (thinLabels L R a) W.word (thinWord n L y.1 a)) :
    ∃ π P, IsRetractAt (thinModel a hR ν).action
      (intoWord a hR y (W := W) (WebsFrom.hom _ hι)) π P ∧ IsProjector e S P := by
  classical
  have h₀ : IsBlockAt k n L R a 0 L (B :: R) (fun A g => ((A : ℤ), ((g : ℤ), (B : ℤ)))) y.1
      (u ++ List.replicate B 1) A v 0 q :=
    ⟨isUprights_zero B, by rw [hy, List.append_assoc], by simpa using hv, hfit, by omega, hA⟩
  have h₁ : IsBlockAt k n L R a 1 (L ++ [A]) R (fun A' g => ((A : ℤ), ((A' : ℤ), (g : ℤ)))) y.1 u B
      (List.replicate A 0 ++ v) q 0 := by
    refine ⟨isUprights_one A, hy, ?_, h₀.fits_block, hB, by omega⟩
    rw [h₀.shift_above]
    simp
  let U := thinWord n L u ((A : ℤ), ((q + B : ℕ) : ℤ), ((0 : ℕ) : ℤ))
  let V := thinWord n L v a
  let bw : FoamCell k →ₐ[k] FoamCell k := whisk k U V
  have hlab : wordAct (webAct n) V (thinLabels L R a) = ladderLabels L 0 A q (B :: R) :=
    h₀.labels_below
  have hlow : thinWord n L (List.replicate A 0 ++ v) a = ladder L 0 A q ++ V := by
    rw [thinWord_append, h₀.start, h₀.uprights.thinWord_replicate h₀.left_le h₀.right_le]
  have hup : thinWord n L (u ++ List.replicate B 1) ((((0 + A : ℕ) : ℤ)), ((q : ℤ), (B : ℤ))) =
      U ++ ladder (L ++ [A]) q B 0 := by
    have := h₁.uprights.shift_replicate B q 0
    have := h₁.uprights.thinWord_replicate (r := B) (A := q) (f := 0) hB (by omega)
    simp only [Nat.zero_add, Nat.add_zero] at *
    rw [thinWord_append]
    simp_all [U]
  have hyw : thinWord n L y.1 a = U ++ twoLadders L q A B ++ V := by
    rw [h₁.thinWord_eq, hlow]
    simp [U, twoLadders]
  have hb₀ : ∀ m, blockFoam k n L a (fun A g => ((A : ℤ), ((g : ℤ), (B : ℤ))))
      (u ++ List.replicate B 1) A v 0 q m = bw (whisk k (ladder (L ++ [A]) q B 0) [] m) :=
    fun m => by
    simp [blockFoam, bw, whisk_whisk, ← hup, V]
  have hb₁ : ∀ m, blockFoam k n L a (fun A' g => ((A : ℤ), ((A' : ℤ), (g : ℤ)))) u B
      (List.replicate A 0 ++ v) q 0 m = bw (whisk k [] (ladder L 0 A q) m) := fun m => by
    simp [blockFoam, bw, whisk_whisk, hlow, U]
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := IsBlockAt.exists_draws_stair (hR := hR) e he hev h₀
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := IsBlockAt.exists_draws_stair (hR := hR) e he hev h₁
  have hlen : (u ++ List.replicate B (1 : Fin 2)).length = u.length + B := by simp
  rw [hlen] at hδ₀'
  have d₀ := h₀.draws_longCross (hR := hR)
  have d₁ := h₁.draws_longCross (hR := hR)
  rw [hlen] at d₀
  rw [hb₀] at hδ₀ d₀
  rw [hb₁] at hδ₁ d₁
  have hcard : u.length + B + A ≤ Multiset.card ν := by
    rw [card_of_word y.2, hy]
    simp only [List.length_append, List.length_replicate]
    omega
  have hP := isProjector_twoBlocks (Γ := Γ) (k := k) (e := e) (v := w) hev (p₁ := u.length)
    (r₁ := B) (p₂ := u.length + B) (r₂ := A) le_rfl hcard (S := S) hS hcol (δ := δ₀ * δ₁)
    ((hδ₁'.mul hδ₀').congr fun g => by ring)
  have hid : idem (orientedDatum (k := k) Γ) e.seq = wordIdem (orientedDatum Γ) ν y.1 := by
    rw [wordIdem_of_eq y.2, he]
  have dP := ((draws_idem y).mul ((hδ₁.mul hδ₀).mul (d₀.mul d₁))).mul (draws_idem (hR := hR) y)
  rw [one_mul, mul_one, ← tauWord_append, ← hid] at dP
  have hπ : bw (twoMerges k L q A B R) ∈
      foamCells k n (thinLabels L R a) (thinWord n L y.1 a) W.word :=
    whisk_mem _ _ (twoMerges_mem hA hB) hlab hyw.symm hW.symm
  refine ⟨_, _, isRetractAt_word dP ?_ hπ hι ?_ ?_, hP⟩
  · rw [← hid, mul_assoc, mul_assoc, idem_mul_idem]
  · have := (twoSplits_mul_twoMerges (k := k) (R := R) hA hB).whisk U V hlab hW.symm hW.symm
    simpa [bw, U, V] using this
  · have := (twoMerges_mul_twoSplits (k := k) (R := R) hA hB).whisk U V hlab hyw.symm hyw.symm
    simpa [bw, U, V] using this

end Retract

end FoamCat
