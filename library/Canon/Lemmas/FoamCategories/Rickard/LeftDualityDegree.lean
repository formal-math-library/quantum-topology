/-
The degrees of the units and counits of left duality.
-/
import Canon.Lemmas.FoamCategories.Rickard.LeftDuality

/-!
# Degrees of the left duality of two blocks

For a word of two blocks `(ε, i) ^ a (-ε, i) ^ b` from `λ` with `ε ⟨h_i, λ⟩ = b - a`, the word of a
divided power complex of Chuang, Rouquier and Rickard, the unit and the counit of
`FoamCat.leftAdj` have degree zero.
-/

universe u v w

open CategoryTheory Bicategory PresentedBicategory KacMoody

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {c : X → I → kˣ} (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ}
  (hα : ∀ i j, h i (α j) = C.cartan i j)

/-- The dual word of a block of parallel strands. -/
theorem dualWord_replicate (ε : ℤˣ) (i : I) (n : ℕ) :
    dualWord (List.replicate n (ε, i)) = List.replicate n (-ε, i) := by
  simp [dualWord, dualLetter]

include hα

/-- The nested cups of a block of `n` strands have degree `d_i (n ^ 2 - n ε ⟨h_i, μ⟩)`. -/
theorem nestCup_replicate_mem_homogeneousPart (μ : X) (ε : ℤˣ) (i : I) (n : ℕ) :
    nestCup α c μ (List.replicate n (ε, i)) ∈
      PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h))
        ((C.d i : ℤ) * (n ^ 2 - n * ((ε : ℤ) * h i μ))) := by
  induction n generalizing μ with
  | zero => exact mem_homogeneousPart_of_eq one_mem_homogeneousPart (by simp)
  | succ n ih =>
    have h1 : letterCup α c μ (ε, i) ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h))
        ((C.d i : ℤ) * (1 - (ε : ℤ) * h i μ)) := by
      refine Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) ?_)
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simp [cupGen, Gen.lunit, Gen.extra, Gen.deg, leftDeg, wordAct]
      · simp [cupGen, Gen.unit, Gen.deg, wordAct]
    refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart h1 (whisk_mem_homogeneousPart _ _
      (ih (act α (dualLetter (ε, i)) μ)))) ?_
    have h2 : ((ε : ℤ) * ε) = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl
    rw [coroot_act hα, dualLetter, C.cartan_diag]
    push_cast
    linear_combination (2 * n * (C.d i : ℤ)) * h2

/-- The nested caps of a block of `n` strands have degree `d_i (n ^ 2 + n ε ⟨h_i, μ⟩)`. -/
theorem nestCap_replicate_mem_homogeneousPart (μ : X) (ε : ℤˣ) (i : I) (n : ℕ) :
    nestCap α c μ (List.replicate n (ε, i)) ∈
      PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h))
        ((C.d i : ℤ) * (n ^ 2 + n * ((ε : ℤ) * h i μ))) := by
  induction n with
  | zero => exact mem_homogeneousPart_of_eq one_mem_homogeneousPart (by simp)
  | succ n ih =>
    have h1 (ν : X) : letterCap α c ν (ε, i) ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h))
        ((C.d i : ℤ) * (1 + (ε : ℤ) * h i ν)) := by
      refine Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) ?_)
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simp [capGen, Gen.lcounit, Gen.extra, Gen.deg, leftDeg, wordAct]
      · simp [capGen, Gen.counit, Gen.deg, wordAct, sub_eq_add_neg]
    refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (whisk_mem_homogeneousPart _ _ (h1 _)) ih) ?_
    have h2 : ((ε : ℤ) * ε) = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl
    rw [coroot_wordAct_replicate C hα]
    push_cast
    linear_combination (2 * n * (C.d i : ℤ)) * h2

variable {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsBubbleCompatible α h Q c)]
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  {a b : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
    (relU α h Q c)} {f : b ⟶ a} {g : a ⟶ b} (hf : f.1 = dualWord g.1) {ε : ℤˣ} {i : I} {m n : ℕ}
  (hg : g.1 = List.replicate m (ε, i) ++ List.replicate n (-ε, i))
  (hmn : (ε : ℤ) * h i a.as = (n : ℤ) - m)

include hg hmn

/-- The unit of the left duality of two blocks has degree zero. -/
theorem leftAdj_unit_mem :
    (leftAdj f g hf).unit ∈ (U.grading k α h Q c C hα hQ0 hQ).deg _ _ 0 := by
  refine mk_mem_grading_deg _ _ _ ?_
  rw [hg, nestCup_append, dualWord_replicate]
  refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
    (nestCup_replicate_mem_homogeneousPart C hα _ ε i m) (whisk_mem_homogeneousPart _ _
      (nestCup_replicate_mem_homogeneousPart C hα _ (-ε) i n))) ?_
  have h1 : h i b.as = h i a.as + 2 * n * ((-ε : ℤˣ) : ℤ) + 2 * m * (ε : ℤ) := by
    rw [← g.2, hg, wordAct_append, coroot_wordAct_replicate C hα, coroot_wordAct_replicate C hα]
  have h2 : ((ε : ℤ) * ε) = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl
  rw [coroot_wordAct_replicate C hα, h1]
  push_cast
  linear_combination ((C.d i : ℤ) * (n - m)) * hmn +
    ((C.d i : ℤ) * ((n - m) * (2 * m - 2 * n) - 2 * m * n)) * h2

/-- The counit of the left duality of two blocks has degree zero. -/
theorem leftAdj_counit_mem :
    (leftAdj f g hf).counit ∈ (U.grading k α h Q c C hα hQ0 hQ).deg _ _ 0 := by
  refine mk_mem_grading_deg _ _ _ ?_
  rw [hg, nestCap_append]
  refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (whisk_mem_homogeneousPart _ _
    (nestCap_replicate_mem_homogeneousPart C hα _ ε i m))
      (nestCap_replicate_mem_homogeneousPart C hα _ (-ε) i n)) ?_
  have h2 : ((ε : ℤ) * ε) = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl
  rw [coroot_wordAct_replicate C hα]
  push_cast
  linear_combination ((C.d i : ℤ) * (m - n)) * hmn - (2 * (C.d i : ℤ) * m * n) * h2

end FoamCat
