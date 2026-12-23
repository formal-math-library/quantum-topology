/-
The diagrams of the differentials of Rickard complexes.
-/
import Canon.KacMoody.Grading
import Canon.Lemmas.KacMoody.DividedPowerOrder

/-!
# The diagrams of the differentials of Rickard complexes

A term of a Rickard complex is the image of the idempotents on two blocks, `a` strands of sign
`ε` on the left and `b` strands of sign `-ε` on the right, all of colour `i`
(`FoamCat.twoBlock`). The differentials join the terms for `(a, b)` and `(a + 1, b + 1)`: the
middle part of one is a cup between the blocks (`FoamCat.cupGen`), the middle part of the other
(`FoamCat.capDiagram`) splits a strand off each block and closes the two by a cap
(`FoamCat.capGen`). This file has these diagrams, the words between which they go and their
degrees.
-/

universe u v w

open PresentedBicategory KacMoody

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X]

/-- The signed sequence with a block of `a` letters `(ε, i)` on the left and a block of `b`
letters `(-ε, i)` on the right. -/
def twoBlock (ε : ℤˣ) (i : I) (a b : ℕ) : List (ℤˣ × I × ℕ) :=
  [(ε, i, a), (-ε, i, b)]

/-- The plain sequence of two blocks is the two runs of equal letters. -/
theorem plainWord_twoBlock (ε : ℤˣ) (i : I) (a b : ℕ) :
    plainWord (twoBlock ε i a b) = List.replicate a (ε, i) ++ List.replicate b (-ε, i) := by
  simp [plainWord, twoBlock]

/-- The weight of two blocks is `(a - b) ε α_i`. -/
theorem wtDiv_twoBlock (α : I → X) (ε : ℤˣ) (i : I) (a b : ℕ) :
    QuantumGroup.Udot.wtDiv α (twoBlock ε i a b) = (((a : ℤ) - b) * (ε : ℤ)) • α i := by
  simp only [QuantumGroup.Udot.wtDiv, twoBlock, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, Units.val_neg, mul_neg, neg_smul, sub_mul, sub_smul]
  rw [sub_eq_add_neg]

/-- The cup from the empty word to `(ε, i) (-ε, i)`: `η'_i` if `ε = 1` and `η_i` if `ε = -1`. -/
def cupGen (ε : ℤˣ) (i : I) : X → Gen I X (LeftGen I X) :=
  if ε = 1 then Gen.lunit i else Gen.unit i

/-- The cap from `(ε, i) (-ε, i)` to the empty word: `ε_i` if `ε = 1` and `ε'_i` if `ε = -1`. -/
def capGen (ε : ℤˣ) (i : I) : X → Gen I X (LeftGen I X) :=
  if ε = 1 then Gen.counit i else Gen.lcounit i

section Scalars

variable {k : Type w} [CommRing k] (c : X → I → kˣ)

/-- The scalar of a cup in the region `μ` that gives the normalisation of Cautis and Lauda:
`η'_i` is divided by the bubble parameter. -/
def cupScale (ε : ℤˣ) (i : I) (μ : X) : kˣ :=
  if ε = 1 then (c μ i)⁻¹ else 1

/-- The scalar of a cap in the region `μ` that gives the normalisation of Cautis and Lauda:
`ε'_i` is multiplied by the bubble parameter. -/
def capScale (ε : ℤˣ) (i : I) (μ : X) : kˣ :=
  if ε = 1 then 1 else c μ i

end Scalars

variable (k : Type w) [CommRing k] (α : I → X)

/-- The crossing of all the strands of a block, with the sign `(-1) ^ (m (m - 1) / 2)` on
downward strands. -/
def signedLong (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)) :
    PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  (if ε = 1 then (1 : k) else (-1) ^ m.choose 2) • longCross k α lam ε i m u v

/-- A cup between a block of `a` letters `(ε, i)` and a block of `b` letters `(-ε, i)`. -/
def cupDiagram (lam : X) (ε : ℤˣ) (i : I) (a b : ℕ) :
    PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  gen k α lam (List.replicate a (ε, i)) (cupGen ε i) (List.replicate b (-ε, i))

/-- The crossing of all the strands of each of the two blocks of `a + 1` and `b + 1` strands, the
cap on the two strands next to each other, and the staircase of dots on each of the two blocks
of `a` and `b` strands that remain. -/
def capDiagram (lam : X) (ε : ℤˣ) (i : I) (a b : ℕ) :
    PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  signedLong k α lam ε i (a + 1) [] (List.replicate (b + 1) (-ε, i)) *
      signedLong k α lam (-ε) i (b + 1) (List.replicate (a + 1) (ε, i)) [] *
    gen k α lam (List.replicate a (ε, i)) (capGen ε i) (List.replicate b (-ε, i)) *
    (stairDots k α lam ε i a [] (List.replicate b (-ε, i)) *
      stairDots k α lam (-ε) i b (List.replicate a (ε, i)) [])

variable {k α}

/-- The idempotent of two blocks is the product of the idempotents of the blocks. -/
theorem seqIdem_twoBlock (lam : X) (ε : ℤˣ) (i : I) (a b : ℕ) :
    (seqIdem k α lam (twoBlock ε i a b) [] : PreCell k (Letter I) (Gen I X (LeftGen I X))) =
      blockIdem k α lam ε i a [] (List.replicate b (-ε, i)) *
        blockIdem k α lam (-ε) i b (List.replicate a (ε, i)) [] := by
  simp [twoBlock, seqIdem, plainWord]

/-- The idempotent of a block is its signed crossing followed by its staircase. -/
theorem blockIdem_eq_signedLong_mul (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)) :
    blockIdem k α lam ε i m u v =
      signedLong k α lam ε i m u v * stairDots k α lam ε i m u v := by
  rw [blockIdem, signedLong, smul_mul_assoc]

section Cells

variable (lam : X) (ε : ℤˣ) (i : I) (u v : List (Letter I))

/-- The cup between two words is a span of diagrams. -/
theorem gen_cupGen_mem_cells :
    gen k α lam u (cupGen ε i) v ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (u ++ [] ++ v) (u ++ [(ε, i), (-ε, i)] ++ v) := by
  rw [List.append_nil]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa [cupGen] using gen_lunit_mem_cells (k := k) (α := α) lam u i v
  · simpa [cupGen] using gen_unit_mem_cells (k := k) (α := α) (regEx := leftReg)
      (domEx := leftDom) (codEx := leftCod) lam u i v

/-- The cap between two words is a span of diagrams. -/
theorem gen_capGen_mem_cells :
    gen k α lam u (capGen ε i) v ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (u ++ [(ε, i), (-ε, i)] ++ v) (u ++ [] ++ v) := by
  rw [List.append_nil u]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa [capGen] using gen_counit_mem_cells (k := k) (α := α) (regEx := leftReg)
      (domEx := leftDom) (codEx := leftCod) lam u i v
  · simpa [capGen] using gen_lcounit_mem_cells (k := k) (α := α) lam u i v

/-- A pair of letters `(ε, i) (-ε, i)` does not change the weight. -/
theorem wordAct_pair (μ : X) :
    wordAct (act α) [(ε, i), (-ε, i)] μ = wordAct (act α) [] μ := by
  simp [act]

omit [AddCommGroup X] in
/-- Two letters next to each other between two blocks join one each. -/
theorem replicate_pair (a b : ℕ) :
    List.replicate a (ε, i) ++ [(ε, i), (-ε, i)] ++ List.replicate b (-ε, i) =
      List.replicate (a + 1) (ε, i) ++ List.replicate (b + 1) (-ε, i) := by
  simp [List.replicate_succ' (n := a), List.replicate_succ (n := b)]

/-- The cup between the two blocks is a span of diagrams. -/
theorem cupDiagram_mem_cells (a b : ℕ) :
    cupDiagram k α lam ε i a b ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (List.replicate a (ε, i) ++ List.replicate b (-ε, i))
      (List.replicate (a + 1) (ε, i) ++ List.replicate (b + 1) (-ε, i)) := by
  unfold cupDiagram
  simpa only [List.append_nil, replicate_pair] using
    gen_cupGen_mem_cells (k := k) (α := α) lam ε i (List.replicate a (ε, i))
      (List.replicate b (-ε, i))

/-- The signed crossing of a block is a span of diagrams. -/
theorem signedLong_mem_cells (m : ℕ) :
    signedLong k α lam ε i m u v ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (u ++ List.replicate m (ε, i) ++ v)
      (u ++ List.replicate m (ε, i) ++ v) :=
  Submodule.smul_mem _ _ (longCross_mem_cells lam ε i m u v)

/-- The middle part of a differential with a cap is a span of diagrams. -/
theorem capDiagram_mem_cells (a b : ℕ) :
    capDiagram k α lam ε i a b ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (List.replicate (a + 1) (ε, i) ++ List.replicate (b + 1) (-ε, i))
      (List.replicate a (ε, i) ++ List.replicate b (-ε, i)) := by
  have h1 := signedLong_mem_cells (k := k) (α := α) lam ε i []
    (List.replicate (b + 1) (-ε, i)) (a + 1)
  have h2 := signedLong_mem_cells (k := k) (α := α) lam (-ε) i (List.replicate (a + 1) (ε, i))
    [] (b + 1)
  have h3 := gen_capGen_mem_cells (k := k) (α := α) lam ε i (List.replicate a (ε, i))
    (List.replicate b (-ε, i))
  have h4 := stairDots_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) lam ε i a [] (List.replicate b (-ε, i))
  have h5 := stairDots_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) lam (-ε) i b (List.replicate a (ε, i)) []
  rw [replicate_pair, List.append_nil] at h3
  simp only [List.nil_append, List.append_nil] at h1 h2 h4 h5
  exact mul_mem_cells (mul_mem_cells (mul_mem_cells h1 h2) h3) (mul_mem_cells h4 h5)

end Cells

section Degree

variable (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ}
  (hα : ∀ i j, h i (α j) = C.cartan i j)

include hα

/-- The weight of `b` letters of one kind. -/
theorem coroot_wordAct_replicate (ε : ℤˣ) (i : I) (b : ℕ) (lam : X) :
    h i (wordAct (act α) (List.replicate b (ε, i)) lam) = h i lam + 2 * b * (ε : ℤ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.replicate_succ, wordAct_cons, coroot_act hα, ih, C.cartan_diag]
    push_cast
    ring

/-- The cup between blocks of `a` and `b` strands has degree `d_i (1 + a + b)` when
`ε ⟨h_i, λ⟩ = b - a`. -/
theorem cupDiagram_mem_homogeneousPart (lam : X) (ε : ℤˣ) (i : I) (a b : ℕ)
    (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) :
    cupDiagram k α lam ε i a b ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h))
      ((C.d i : ℤ) * (1 + a + b)) := by
  have hw := coroot_wordAct_replicate C hα (-ε) i b lam
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) ?_
    simp only [cupGen, if_true, Gen.lunit, Gen.extra, Gen.deg, leftDeg]
    rw [hw]
    push_cast at hab ⊢
    linear_combination (-(C.d i : ℤ)) * hab
  · refine mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) ?_
    simp only [cupGen, show ¬((-1 : ℤˣ) = 1) by decide, if_false, Gen.unit, Gen.deg]
    rw [hw]
    push_cast at hab ⊢
    linear_combination (-(C.d i : ℤ)) * hab

/-- The middle part of a differential with a cap has degree `d_i (1 - a - b)` when
`ε ⟨h_i, λ⟩ = b - a`. -/
theorem capDiagram_mem_homogeneousPart (lam : X) (ε : ℤˣ) (i : I) (a b : ℕ)
    (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) :
    capDiagram k α lam ε i a b ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h))
      ((C.d i : ℤ) * (1 - a - b)) := by
  have hw := coroot_wordAct_replicate C hα (-ε) i b lam
  have hg : gen k α lam (List.replicate a (ε, i)) (capGen ε i) (List.replicate b (-ε, i)) ∈
      PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) ((C.d i : ℤ) * (1 + a + b)) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · refine mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) ?_
      simp only [capGen, if_true, Gen.counit, Gen.deg]
      rw [hw]
      push_cast at hab ⊢
      linear_combination (-(C.d i : ℤ)) * hab
    · refine mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) ?_
      simp only [capGen, show ¬((-1 : ℤˣ) = 1) by decide, if_false, Gen.lcounit, Gen.extra,
        Gen.deg, leftDeg]
      rw [hw]
      push_cast at hab ⊢
      linear_combination (-(C.d i : ℤ)) * hab
  refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
    (mul_mem_homogeneousPart
      (Submodule.smul_mem _ _ (longCross_mem_homogeneousPart C _ hα lam ε i (a + 1) _ _))
      (Submodule.smul_mem _ _ (longCross_mem_homogeneousPart C _ hα lam (-ε) i (b + 1) _ _))) hg)
    (mul_mem_homogeneousPart (stairDots_mem_homogeneousPart C _ hα lam ε i a _ _)
      (stairDots_mem_homogeneousPart C _ hα lam (-ε) i b _ _))) ?_
  simp only [Nat.choose_succ_succ', Nat.choose_one_right]
  push_cast
  ring

end Degree

end FoamCat
