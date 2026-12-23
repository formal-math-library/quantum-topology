/-
The two orders of the factors of the idempotent of a divided power.
-/
import Canon.Lemmas.KacMoody.DividedPowerIdempotent

/-!
# The crossing of all the strands and the staircase of dots, in both orders

On a block of `n` parallel strands of one colour, the idempotent of Khovanov and Lauda is the
crossing `L` of all the strands followed by the staircase of dots `S`, times the sign of the
block. The nil Hecke relations give `L ≫ S ≫ L = ± L`, so that the product in the other order,
`S ≫ L`, is an idempotent too (up to the same sign), and `L` and `S` are mutually inverse
isomorphisms between the images of the two idempotents. The degrees of `L` and `S` are
`-n (n - 1) d_i` and `n (n - 1) d_i`.

* `KacMoody.long_comp_stair_comp_long`: `L ≫ S ≫ L = ± L` on the 1-morphism of a sequence of
  one letter.
* `KacMoody.divIdem_single`: the idempotent of a sequence of one letter is `± L ≫ S`.
* `KacMoody.longCross_mem_homogeneousPart`, `KacMoody.stairDots_mem_homogeneousPart`: the
  degrees.
-/

namespace KacMoody

universe u v w w'
open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KLRAlgebra

variable {I : Type u} {X : Type v} [AddCommGroup X]

section Order

variable {k : Type w} [CommRing k] {α : I → X} {Ex : Type w'} {regEx : Ex → X}
  {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

include hR in
/-- On a block of `n` upward strands of colour `i`, the crossing of all the strands, the
staircase of dots and the crossing again compose to the crossing of all the strands. -/
theorem toEnd_long_mul_stair_mul_long_up
    {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
    (f : a ⟶ b) (i : I) (hQ0 : Q i i = 0) (n : ℕ)
    (hf : f.1 = [] ++ List.replicate n (1, i) ++ []) :
    toEnd f (longCross k α a.as 1 i n [] []) * toEnd f (stairDots k α a.as 1 i n [] []) *
        toEnd f (longCross k α a.as 1 i n [] []) =
      toEnd f (longCross k α a.as 1 i n [] []) := by
  have hN := isNilHecke_blockUp f i [] [] n Q hR hQ0 hf
  rw [toEnd_stairDots f 1 i [] [] n hf, toEnd_longCross f 1 i [] [] n hf]
  exact hN.mul_nilStair_mul_nilLong le_rfl (nilLong (blockCross f 1 i [] [] n) n)
    fun a ha => hN.nilLong_mul_cross ha le_rfl

include hR in
/-- On a block of `n` downward strands of colour `i`, the crossing of all the strands, the
staircase of dots and the crossing again compose to the crossing of all the strands times the
sign `(-1) ^ (n (n - 1) / 2)`. -/
theorem toEnd_long_mul_stair_mul_long_down (lam mu : X)
    (f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu)
    (i : I) (hQ0 : Q i i = 0) (n : ℕ) (hf : f.1 = [] ++ List.replicate n (-1, i) ++ []) :
    toEnd f (longCross k α lam (-1) i n [] []) * toEnd f (stairDots k α lam (-1) i n [] []) *
        toEnd f (longCross k α lam (-1) i n [] []) =
      ((-1 : k) ^ n.choose 2) • toEnd f (longCross k α lam (-1) i n [] []) := by
  have hx : lam = wtUp α i mu n := by
    have h1 : wordAct (act α) f.1 lam = mu := f.2
    rw [hf] at h1
    have h2 : ∀ (m : ℕ) (z : X), wordAct (act α) (List.replicate m ((-1 : ℤˣ), i)) z =
        z - m • α i := by
      intro m z
      induction m generalizing z with
      | zero => simp
      | succ m ih =>
        rw [List.replicate_succ, wordAct_cons, ih, act]
        simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, succ_nsmul]
        abel
    simp only [List.nil_append, List.append_nil] at h1
    rw [h2] at h1
    rw [wtUp_eq, ← h1]
    abel
  subst hx
  obtain rfl : f = Fb α regEx domEx codEx R i mu n := Subtype.ext (hf.trans (Fb_val' ..).symm)
  have hN := isNilHecke_Fb (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i mu n hQ0
  have h1 := hN.mul_nilStair_mul_nilLong le_rfl
    (nilLong (fun r => -blockCross (Fb α regEx domEx codEx R i mu n) (-1) i [] [] n r) n)
    fun a ha => hN.nilLong_mul_cross ha le_rfl
  have e1 := toEnd_stairDots (Fb α regEx domEx codEx R i mu n) (-1) i [] [] n hf
  have e2 := toEnd_longCross (Fb α regEx domEx codEx R i mu n) (-1) i [] [] n hf
  rw [nilLong_neg, ← neg_one_pow_smul (k := k), smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, ← e1, ← e2] at h1
  exact h1

/-- The crossing of all the strands of a block is a span of diagrams from the plain sequence of
the letter `(ε, i, n)` to itself. -/
theorem longCross_mem_cells_single (ε : ℤˣ) (i : I) (n : ℕ) (lam : X) :
    longCross k α lam ε i n [] [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (plainWord [(ε, i, n)]) (plainWord [(ε, i, n)]) := by
  have h := longCross_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam ε i n [] []
  simpa [plainWord] using h

/-- The staircase of dots of a block is a span of diagrams from the plain sequence of the
letter `(ε, i, n)` to itself. -/
theorem stairDots_mem_cells_single (ε : ℤˣ) (i : I) (n : ℕ) (lam : X) :
    stairDots k α lam ε i n [] [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (plainWord [(ε, i, n)]) (plainWord [(ε, i, n)]) := by
  have h := stairDots_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam ε i n [] []
  simpa [plainWord] using h

/-- The idempotent of a sequence of one letter `(ε, i, n)` is the crossing of all the strands
followed by the staircase of dots, times the sign of the block. -/
theorem divIdem_single (ε : ℤˣ) (i : I) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, n)] = mu) :
    (KacMoody.divIdem [(ε, i, n)] lam mu hw : (divHom [(ε, i, n)] lam mu hw :
      (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
        (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) ⟶ divHom [(ε, i, n)] lam mu hw) =
      (if ε = 1 then (1 : k) else (-1) ^ n.choose 2) •
        (cell (divHom [(ε, i, n)] lam mu hw) (divHom [(ε, i, n)] lam mu hw)
            (longCross k α lam ε i n [] []) (longCross_mem_cells_single ε i n lam) ≫
          cell (divHom [(ε, i, n)] lam mu hw) (divHom [(ε, i, n)] lam mu hw)
            (stairDots k α lam ε i n [] []) (stairDots_mem_cells_single ε i n lam)) :=
  cell_congr (by simp [seqIdem, blockIdem, plainWord])

include hR in
/-- On the 1-morphism of a sequence of one letter `(ε, i, n)`, the crossing of all the strands,
then the staircase of dots, then the crossing again is the crossing of all the strands, times
the sign of the block. -/
theorem long_comp_stair_comp_long (ε : ℤˣ) (i : I) (hQ0 : Q i i = 0) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, n)] = mu) :
    (cell (divHom [(ε, i, n)] lam mu hw) (divHom [(ε, i, n)] lam mu hw)
          (longCross k α lam ε i n [] []) (longCross_mem_cells_single ε i n lam) ≫
        cell (divHom [(ε, i, n)] lam mu hw) (divHom [(ε, i, n)] lam mu hw)
          (stairDots k α lam ε i n [] []) (stairDots_mem_cells_single ε i n lam) ≫
        cell (divHom [(ε, i, n)] lam mu hw) (divHom [(ε, i, n)] lam mu hw)
          (longCross k α lam ε i n [] []) (longCross_mem_cells_single ε i n lam) :
      (divHom [(ε, i, n)] lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
        (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) ⟶ divHom
            [(ε, i, n)] lam mu hw) =
      (if ε = 1 then (1 : k) else (-1) ^ n.choose 2) •
        cell (divHom [(ε, i, n)] lam mu hw) (divHom [(ε, i, n)] lam mu hw)
          (longCross k α lam ε i n [] []) (longCross_mem_cells_single ε i n lam) := by
  set f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
    (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu :=
    divHom [(ε, i, n)] lam mu hw with hfdef
  have hf : f.1 = [] ++ List.replicate n (ε, i) ++ [] := by
    simp [hfdef, divHom, plainWord, homMk]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have h1 := toEnd_long_mul_stair_mul_long_up Q hR f i hQ0 n hf
    rw [toEnd_of_mem f (longCross_mem_cells_single 1 i n lam),
      toEnd_of_mem f (stairDots_mem_cells_single 1 i n lam)] at h1
    rw [if_pos rfl, one_smul]
    exact h1
  · have h1 := toEnd_long_mul_stair_mul_long_down Q hR lam mu f i hQ0 n hf
    rw [toEnd_of_mem f (longCross_mem_cells_single (-1) i n lam),
      toEnd_of_mem f (stairDots_mem_cells_single (-1) i n lam)] at h1
    rw [if_neg (by decide)]
    exact h1


section Degree

variable (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ} (exDeg : Ex → ℤ)
  (hα : ∀ i j, h i (α j) = C.cartan i j)

include hα

/-- The staircase of dots on `m` strands of colour `i` has degree `m (m - 1) d_i`. -/
theorem stairDots_mem_homogeneousPart (lam : X) (ε : ℤˣ) (i : I) (m : ℕ)
    (u v : List (Letter I)) :
    stairDots k α lam ε i m u v ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg)
      ((m.choose 2 : ℤ) * (2 * (C.d i : ℤ))) := by
  rw [← sum_range_stair]
  exact list_prod_mem_homogeneousPart _ _ _ fun r _ =>
    pow_mem_homogeneousPart (strandDot_mem_homogeneousPart C exDeg hα lam ε i _ _) _

/-- The crossing of all the strands of a block of `m` strands of colour `i` has degree
`-m (m - 1) d_i`. -/
theorem longCross_mem_homogeneousPart (lam : X) (ε : ℤˣ) (i : I) (m : ℕ)
    (u v : List (Letter I)) :
    longCross k α lam ε i m u v ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg)
      ((m.choose 2 : ℤ) * (-(2 * (C.d i : ℤ)))) := by
  rw [← sum_range_long]
  exact list_prod_mem_homogeneousPart _ _ _ fun j _ =>
    list_prod_mem_homogeneousPart _ _ _ fun r _ =>
      strandCross_mem_homogeneousPart C exDeg hα lam ε i _ _

end Degree

end Order

end KacMoody
