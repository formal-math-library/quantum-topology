/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean
  Copyright (c) 2025 Yuma Mizuno. Authors: Yuma Mizuno, Joël Riou
-/
/-
The idempotent `e_w` of a divided-power 1-morphism is an idempotent of degree zero.
-/
import Canon.KacMoody.Grading
import Canon.Lemmas.KacMoody.DividedPower
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The 2-morphism `e_w` is an idempotent of degree zero

Let `w` be a signed sequence with divided powers. This file proves that the 2-endomorphism
`e_w` (`KacMoody.divIdem`) of the 1-morphism `E_ŵ 1_λ` is an idempotent
(`KacMoody.divIdem_comp_self`), in any 2-category presented with the generators `KacMoody.Gen`
whose relations contain the common ones for a matrix `Q` with `Q i i = 0`, and that it has
degree zero for the grading by the degrees of the generators
(`KacMoody.divIdem_mem_grading_deg`).

For a block of downward strands, the letters `E_i` and `F_i` are dual
(`KacMoody.adjEF`), taking mates for the composite duality between `E_i ^ n` and `F_i ^ n`
reverses the order of composition and of the strands, and the mates of the dots and crossings
of `E_i ^ n` are the dots and crossings of `F_i ^ n` (`KacMoody.conjugateEquiv_blockDot`,
`KacMoody.conjugateEquiv_blockCross`). Hence the dots and the opposites of the crossings of
downward strands satisfy the relations of the nilHecke ring (`KacMoody.isNilHecke_Fb`), which
accounts for the sign `(-1) ^ (m (m - 1) / 2)` in `e_{-i, m}`.
-/

namespace KacMoody

open CategoryTheory Bicategory PresentedBicategory KLRAlgebra

universe u v w w'

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

section Mates

/-- Taking mates is additive in a locally preadditive 2-category. -/
theorem conjugateEquiv_add {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [LocallyPreadditive B] {c d : B} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁)
    (adj₂ : l₂ ⊣ r₂) (x y : l₂ ⟶ l₁) :
    conjugateEquiv adj₁ adj₂ (x + y) = conjugateEquiv adj₁ adj₂ x + conjugateEquiv adj₁ adj₂ y := by
  simp only [conjugateEquiv_apply', LocallyPreadditive.whiskerLeft_add,
    LocallyPreadditive.add_whiskerRight, Preadditive.comp_add, Preadditive.add_comp]

/-- The mate of the inverse of the associator is the inverse of the associator. -/
theorem conjugateEquiv_associator_inv {B : Type*} [Bicategory B] {a b c d : B} {l₁ : a ⟶ b}
    {r₁ : b ⟶ a} (adj₁ : l₁ ⊣ r₁) {l₂ : b ⟶ c} {r₂ : c ⟶ b} (adj₂ : l₂ ⊣ r₂) {l₃ : c ⟶ d}
    {r₃ : d ⟶ c} (adj₃ : l₃ ⊣ r₃) :
    conjugateEquiv ((adj₁.comp adj₂).comp adj₃) (adj₁.comp (adj₂.comp adj₃)) (α_ _ _ _).inv =
      (α_ _ _ _).inv := by
  have h := Bicategory.conjugateEquiv_comm ((adj₁.comp adj₂).comp adj₃)
    (adj₁.comp (adj₂.comp adj₃)) (α := (α_ l₁ l₂ l₃).inv) (β := (α_ l₁ l₂ l₃).hom)
    (Iso.hom_inv_id _)
  rw [Bicategory.conjugateEquiv_associator_hom] at h
  rw [← cancel_mono (α_ r₃ r₂ r₁).hom, h, Iso.inv_hom_id]

variable (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

/-- The duality in which `F_i` is right dual to `E_i`, in any 2-category whose relations contain
the common ones. -/
noncomputable def adjEF (i : I) (lam : X) :
    Bicategory.Adjunction (Presented.E i lam : (PresentedBicategory.mk lam : PresentedBicategory k
        (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk (lam + α i))
          (Presented.F i lam) where
  unit := Presented.unit i lam
  counit := Presented.counit i lam
  left_triangle := by
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.comp_id]
    simp only [Presented.unit_eq_cell, Presented.counit_eq_cell, associator_hom_eq_cell,
      leftUnitor_hom_eq_cell, rightUnitor_inv_eq_cell, whiskerLeft_cell, cell_whiskerRight,
      cell_comp_cell, cell_eq_cell_iff]
    have h := zigzag_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i lam [] []
    simpa [gen, wordAct, Presented.E] using h
  right_triangle := by
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp, Iso.symm_hom]
    simp only [Presented.unit_eq_cell, Presented.counit_eq_cell, associator_inv_eq_cell,
      leftUnitor_inv_eq_cell, rightUnitor_hom_eq_cell, whiskerLeft_cell, cell_whiskerRight,
      cell_comp_cell, cell_eq_cell_iff]
    have h := zigzag_mem_ideal' (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i
      (lam + α i) [] []
    simpa [gen, wordAct, Presented.F] using h

theorem adjEF_unit (i : I) (lam : X) :
    (adjEF (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i lam).unit =
      Presented.unit i lam := rfl

theorem adjEF_counit (i : I) (lam : X) :
    (adjEF (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i lam).counit =
      Presented.counit i lam := rfl

/-- The weight reached from `lam` by `n` letters `E_i`. -/
def wtUp (α : I → X) (i : I) (lam : X) : ℕ → X
  | 0 => lam
  | n + 1 => wtUp α i lam n + α i

variable (α regEx domEx codEx R)

/-- The 1-morphism `E_i ^ n` from `lam`, built one letter at a time. -/
def Eb (i : I) (lam : X) : (n : ℕ) →
    ((PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
        (Gen.cod codEx) R) ⟶
      (PresentedBicategory.mk (wtUp α i lam n)))
  | 0 => 𝟙 _
  | n + 1 => Eb i lam n ≫ Presented.E i (wtUp α i lam n)

/-- The 1-morphism `F_i ^ n` to `lam`, built one letter at a time. -/
def Fb (i : I) (lam : X) : (n : ℕ) →
    ((PresentedBicategory.mk (wtUp α i lam n) : PresentedBicategory k (act α) (Gen.reg regEx)
        (Gen.dom domEx)
      (Gen.cod codEx) R) ⟶ PresentedBicategory.mk lam)
  | 0 => 𝟙 _
  | n + 1 => Presented.F i (wtUp α i lam n) ≫ Fb i lam n

theorem Eb_val (i : I) (lam : X) (n : ℕ) :
    (Eb α regEx domEx codEx R i lam n).1 = List.replicate n (1, i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show [(1, i)] ++ (Eb α regEx domEx codEx R i lam n).1 = _
    rw [ih]; rfl

theorem Fb_val (i : I) (lam : X) (n : ℕ) :
    (Fb α regEx domEx codEx R i lam n).1 = List.replicate n (-1, i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (Fb α regEx domEx codEx R i lam n).1 ++ [(-1, i)] = _
    rw [ih, List.replicate_succ']

variable {α regEx domEx codEx R}

/-- The duality between `E_i ^ n` and `F_i ^ n` composed of the dualities of the letters. -/
noncomputable def adjB (i : I) (lam : X) : (n : ℕ) →
    Bicategory.Adjunction (Eb α regEx domEx codEx R i lam n) (Fb α regEx domEx codEx R i lam n)
  | 0 => Adjunction.id _
  | n + 1 => (adjB i lam n).comp (adjEF Q hR i (wtUp α i lam n))

/-- The mate of the dot on `E_i` is the dot on the downward strand `F_i`. -/
theorem conjugateEquiv_dot (i : I) (lam : X) :
    conjugateEquiv (adjEF Q hR i lam) (adjEF Q hR i lam) (Presented.dot i lam) =
      cell (Presented.F i lam : (PresentedBicategory.mk (lam + α i) : PresentedBicategory k (act α)
          (Gen.reg regEx)
        (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk lam) (Presented.F i lam)
        (strandDot k α (lam + α i) (-1) i [] [])
        (strandDot_mem_cells (lam + α i) (-1) i [] []) := by
  rw [conjugateEquiv_apply']
  simp only [adjEF_unit, adjEF_counit, Presented.unit_eq_cell, Presented.counit_eq_cell,
    Presented.dot_eq_cell,
    associator_inv_eq_cell, leftUnitor_hom_eq_cell, rightUnitor_inv_eq_cell, whiskerLeft_cell,
    cell_whiskerRight, cell_comp_cell]
  refine cell_congr ?_
  simp [strandDot, gen, wordAct, act, Presented.F, mul_assoc]

/-- The crossing of two strands `E_i E_i` as a 2-endomorphism. -/
noncomputable def crossEnd (R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X Ex))) (i : I) (lam : X) :
    (Presented.E i lam ≫ Presented.E i (lam + α i) : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk (lam + α i + α i))
          ⟶
      Presented.E i lam ≫ Presented.E i (lam + α i) :=
  cell _ _ (gen k α lam [] (Gen.cross i i) []) (id (by
    simpa [Presented.E] using gen_cross_mem_cells (k := k) (α := α) (regEx := regEx)
      (domEx := domEx) (codEx := codEx) lam [] i i []))

/-- The mate of the crossing of two strands `E_i E_i` is the crossing of two downward
strands. -/
theorem conjugateEquiv_cross (i : I) (lam : X) :
    conjugateEquiv ((adjEF Q hR i lam).comp (adjEF Q hR i (lam + α i)))
        ((adjEF Q hR i lam).comp (adjEF Q hR i (lam + α i))) (crossEnd R i lam) =
      cell (Presented.F i (lam + α i) ≫ Presented.F i lam : (PresentedBicategory.mk (lam + α i + α
          i) :
          PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
              PresentedBicategory.mk lam)
        (Presented.F i (lam + α i) ≫ Presented.F i lam)
        (strandCross k α (lam + α i + α i) (-1) i [] [])
        (id (strandCross_mem_cells (lam + α i + α i) (-1) i [] [])) := by
  rw [conjugateEquiv_apply']
  simp only [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.comp_counit,
    Bicategory.Adjunction.compUnit, Bicategory.Adjunction.compCounit, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom]
  simp only [adjEF_unit, adjEF_counit, Presented.unit_eq_cell, Presented.counit_eq_cell, crossEnd,
    id_eq_cell, associator_inv_eq_cell, associator_hom_eq_cell, leftUnitor_hom_eq_cell,
    leftUnitor_inv_eq_cell, rightUnitor_inv_eq_cell, whiskerLeft_cell, cell_whiskerRight,
    cell_comp_cell]
  refine cell_congr ?_
  simp [strandCross, gen, wordAct, act, Presented.E, Presented.F, mul_assoc]

section

variable {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
  (f : a ⟶ b) (ε : ℤˣ) (i : I) (u v : List (Letter I)) (m : ℕ)

theorem blockDot_eq_cell (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) {r : ℕ} (hr : r < m) :
    blockDot f ε i u v m r = cell f f _ (strandDot_mem_of_eq f ε i u v m hf hr) :=
  toEnd_of_mem f _

theorem blockCross_eq_cell (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) {r : ℕ}
    (hr : r + 1 < m) :
    blockCross f ε i u v m r = cell f f _ (strandCross_mem_of_eq f ε i u v m hf hr) :=
  toEnd_of_mem f _

end

theorem Eb_val' (i : I) (lam : X) (n : ℕ) :
    (Eb α regEx domEx codEx R i lam n).1 = [] ++ List.replicate n (1, i) ++ [] := by
  simpa using Eb_val α regEx domEx codEx R i lam n

theorem Fb_val' (i : I) (lam : X) (n : ℕ) :
    (Fb α regEx domEx codEx R i lam n).1 = [] ++ List.replicate n (-1, i) ++ [] := by
  simpa using Fb_val α regEx domEx codEx R i lam n

/-- The dot on the strand number `r + 1` of `E_i ^ (n + 1)` is the dot on the strand number `r`
of `E_i ^ n` with a strand added on the left. -/
theorem blockDot_Eb_succ (i : I) (lam : X) (n r : ℕ) (hr : r < n) :
    blockDot (Eb α regEx domEx codEx R i lam (n + 1)) 1 i [] [] (n + 1) (r + 1) =
      (blockDot (Eb α regEx domEx codEx R i lam n) 1 i [] [] n r : _ ⟶ _) ▷
        Presented.E i (wtUp α i lam n) := by
  rw [blockDot_eq_cell _ 1 i [] [] (n + 1) (Eb_val' ..) (by omega),
    blockDot_eq_cell _ 1 i [] [] n (Eb_val' ..) hr]
  refine cell_congr ?_
  rw [whisk_strandDot_of_eq (mu := lam) (lam := lam) 1 i _ [] _ _ rfl]
  have e : n + 1 - 1 - (r + 1) = n - 1 - r := by omega
  rw [e]
  simp [Presented.E, List.replicate_succ]

/-- The crossing of the strands number `r + 1` and `r + 2` of `E_i ^ (n + 1)` is the crossing of
the strands number `r` and `r + 1` of `E_i ^ n` with a strand added on the left. -/
theorem blockCross_Eb_succ (i : I) (lam : X) (n r : ℕ) (hr : r + 1 < n) :
    blockCross (Eb α regEx domEx codEx R i lam (n + 1)) 1 i [] [] (n + 1) (r + 1) =
      (blockCross (Eb α regEx domEx codEx R i lam n) 1 i [] [] n r : _ ⟶ _) ▷
        Presented.E i (wtUp α i lam n) := by
  rw [blockCross_eq_cell _ 1 i [] [] (n + 1) (Eb_val' ..) (by omega),
    blockCross_eq_cell _ 1 i [] [] n (Eb_val' ..) hr]
  refine cell_congr ?_
  rw [whisk_strandCross_of_eq (mu := lam) (lam := lam) 1 i _ [] _ _ rfl]
  have e : n + 1 - 2 - (r + 1) = n - 2 - r := by omega
  rw [e]
  simp [Presented.E, List.replicate_succ]

/-- The dot on the leftmost strand of `E_i ^ (n + 1)` is the dot on `E_i` with `n` strands added
on the right. -/
theorem blockDot_Eb_zero (i : I) (lam : X) (n : ℕ) :
    blockDot (Eb α regEx domEx codEx R i lam (n + 1)) 1 i [] [] (n + 1) 0 =
      Eb α regEx domEx codEx R i lam n ◁ Presented.dot i (wtUp α i lam n) := by
  rw [blockDot_eq_cell _ 1 i [] [] (n + 1) (Eb_val' ..) (by omega), Presented.dot_eq_cell]
  refine cell_congr ?_
  rw [whisk_gen_of_eq _ _ _ _ _ (Eb α regEx domEx codEx R i lam n).2, Eb_val]
  simp [strandDot]

/-- The dot on the strand number `s` of `F_i ^ (n + 1)` is the dot on the strand number `s`
of `F_i ^ n` with a strand added on the right. -/
theorem blockDot_Fb_succ (i : I) (lam : X) (n s : ℕ) (hs : s < n) :
    blockDot (Fb α regEx domEx codEx R i lam (n + 1)) (-1) i [] [] (n + 1) s =
      Presented.F i (wtUp α i lam n) ◁
        (blockDot (Fb α regEx domEx codEx R i lam n) (-1) i [] [] n s : _ ⟶ _) := by
  rw [blockDot_eq_cell _ (-1) i [] [] (n + 1) (Fb_val' ..) (by omega),
    blockDot_eq_cell _ (-1) i [] [] n (Fb_val' ..) hs]
  refine cell_congr ?_
  rw [whisk_strandDot_of_eq (-1) i _ _ _ _ (Presented.F i (wtUp α i lam n)).2]
  have e : n + 1 - 1 - s = n - 1 - s + 1 := by omega
  rw [e]
  simp [Presented.F, List.replicate_succ']
  rfl

/-- The crossing of the strands number `s` and `s + 1` of `F_i ^ (n + 1)` is the crossing of the
strands number `s` and `s + 1` of `F_i ^ n` with a strand added on the right. -/
theorem blockCross_Fb_succ (i : I) (lam : X) (n s : ℕ) (hs : s + 1 < n) :
    blockCross (Fb α regEx domEx codEx R i lam (n + 1)) (-1) i [] [] (n + 1) s =
      Presented.F i (wtUp α i lam n) ◁
        (blockCross (Fb α regEx domEx codEx R i lam n) (-1) i [] [] n s : _ ⟶ _) := by
  rw [blockCross_eq_cell _ (-1) i [] [] (n + 1) (Fb_val' ..) (by omega),
    blockCross_eq_cell _ (-1) i [] [] n (Fb_val' ..) hs]
  refine cell_congr ?_
  rw [whisk_strandCross_of_eq (-1) i _ _ _ _ (Presented.F i (wtUp α i lam n)).2]
  have e : n + 1 - 2 - s = n - 2 - s + 1 := by omega
  rw [e]
  simp [Presented.F, List.replicate_succ']
  rfl

/-- The dot on the rightmost strand of `F_i ^ (n + 1)` is the dot on the downward strand `F_i`
with `n` strands added on the left. -/
theorem blockDot_Fb_last (i : I) (lam : X) (n : ℕ) :
    blockDot (Fb α regEx domEx codEx R i lam (n + 1)) (-1) i [] [] (n + 1) n =
      (cell (Presented.F i (wtUp α i lam n)) (Presented.F i (wtUp α i lam n))
        (strandDot k α (wtUp α i lam n + α i) (-1) i [] [])
        (strandDot_mem_cells (wtUp α i lam n + α i) (-1) i [] [])) ▷
        Fb α regEx domEx codEx R i lam n := by
  rw [blockDot_eq_cell _ (-1) i [] [] (n + 1) (Fb_val' ..) (by omega)]
  refine cell_congr ?_
  rw [whisk_strandDot_of_eq (mu := wtUp α i lam n + α i) (lam := wtUp α i lam n + α i)
    (-1) i _ [] _ _ rfl, Fb_val]
  simp
  rfl

/-- The crossing of the two rightmost strands of `F_i ^ (n + 2)` is the crossing of two downward
strands with `n` strands added on the left. -/
theorem blockCross_Fb_last (i : I) (lam : X) (n : ℕ) :
    blockCross (Fb α regEx domEx codEx R i lam (n + 2)) (-1) i [] [] (n + 2) n =
      (α_ _ _ _).inv ≫
      (cell (Presented.F i (wtUp α i lam n + α i) ≫ Presented.F i (wtUp α i lam n))
        (Presented.F i (wtUp α i lam n + α i) ≫ Presented.F i (wtUp α i lam n))
        (strandCross k α (wtUp α i lam n + α i + α i) (-1) i [] [])
        (id (strandCross_mem_cells (wtUp α i lam n + α i + α i) (-1) i [] []))) ▷
        Fb α regEx domEx codEx R i lam n ≫
      (α_ _ _ _).hom := by
  rw [blockCross_eq_cell _ (-1) i [] [] (n + 2) (Fb_val' ..) (by omega), associator_inv_eq_cell,
    associator_hom_eq_cell, cell_whiskerRight, cell_comp_cell, cell_comp_cell]
  refine cell_congr ?_
  rw [whisk_strandCross_of_eq (mu := wtUp α i lam n + α i + α i)
    (lam := wtUp α i lam n + α i + α i) (-1) i _ [] _ _ rfl, Fb_val]
  simp
  rfl

/-- The crossing of the two leftmost strands of `E_i ^ (n + 2)` is the crossing of two strands
`E_i E_i` with `n` strands added on the right. -/
theorem blockCross_Eb_zero (i : I) (lam : X) (n : ℕ) :
    blockCross (Eb α regEx domEx codEx R i lam (n + 2)) 1 i [] [] (n + 2) 0 =
      (α_ _ _ _).hom ≫ Eb α regEx domEx codEx R i lam n ◁ crossEnd R i (wtUp α i lam n) ≫
        (α_ _ _ _).inv := by
  rw [blockCross_eq_cell _ 1 i [] [] (n + 2) (Eb_val' ..) (by omega), associator_inv_eq_cell,
    associator_hom_eq_cell, crossEnd, whiskerLeft_cell, cell_comp_cell, cell_comp_cell]
  refine cell_congr ?_
  rw [whisk_gen_of_eq _ _ _ _ _ (Eb α regEx domEx codEx R i lam n).2, Eb_val]
  simp [strandCross]

/-- The mate of the dot on the strand number `r` of `E_i ^ n` is the dot on the strand number
`n - 1 - r` of `F_i ^ n`. -/
theorem conjugateEquiv_blockDot (i : I) (lam : X) : ∀ n r : ℕ, r < n →
    conjugateEquiv (adjB Q hR i lam n) (adjB Q hR i lam n)
        (blockDot (Eb α regEx domEx codEx R i lam n) 1 i [] [] n r) =
      blockDot (Fb α regEx domEx codEx R i lam n) (-1) i [] [] n (n - 1 - r)
  | 0, r, hr => by omega
  | n + 1, 0, _ => by
    rw [blockDot_Eb_zero]
    show conjugateEquiv ((adjB Q hR i lam n).comp (adjEF Q hR i (wtUp α i lam n)))
      ((adjB Q hR i lam n).comp (adjEF Q hR i (wtUp α i lam n))) _ = _
    rw [Bicategory.conjugateEquiv_whiskerLeft, conjugateEquiv_dot, show n + 1 - 1 - 0 = n by omega,
      blockDot_Fb_last]
  | n + 1, r + 1, hr => by
    rw [blockDot_Eb_succ _ _ _ _ (by omega)]
    show conjugateEquiv ((adjB Q hR i lam n).comp (adjEF Q hR i (wtUp α i lam n)))
      ((adjB Q hR i lam n).comp (adjEF Q hR i (wtUp α i lam n))) _ = _
    rw [Bicategory.conjugateEquiv_whiskerRight, conjugateEquiv_blockDot i lam n r (by omega),
      show n + 1 - 1 - (r + 1) = n - 1 - r by omega, blockDot_Fb_succ _ _ _ _ (by omega)]

/-- The mate of the crossing of the strands number `r` and `r + 1` of `E_i ^ n` is the crossing
of the strands number `n - 2 - r` and `n - 1 - r` of `F_i ^ n`. -/
theorem conjugateEquiv_blockCross (i : I) (lam : X) : ∀ n r : ℕ, r + 1 < n →
    conjugateEquiv (adjB Q hR i lam n) (adjB Q hR i lam n)
        (blockCross (Eb α regEx domEx codEx R i lam n) 1 i [] [] n r) =
      blockCross (Fb α regEx domEx codEx R i lam n) (-1) i [] [] n (n - 2 - r)
  | 0, r, hr => by omega
  | 1, r, hr => by omega
  | n + 2, 0, _ => by
    rw [blockCross_Eb_zero]
    show conjugateEquiv (((adjB Q hR i lam n).comp (adjEF Q hR i (wtUp α i lam n))).comp
        (adjEF Q hR i (wtUp α i lam n + α i)))
      (((adjB Q hR i lam n).comp (adjEF Q hR i (wtUp α i lam n))).comp
        (adjEF Q hR i (wtUp α i lam n + α i))) _ = _
    rw [← Bicategory.conjugateEquiv_comp _ ((adjB Q hR i lam n).comp
        ((adjEF Q hR i (wtUp α i lam n)).comp (adjEF Q hR i (wtUp α i lam n + α i)))) _,
      ← Bicategory.conjugateEquiv_comp _ ((adjB Q hR i lam n).comp
        ((adjEF Q hR i (wtUp α i lam n)).comp (adjEF Q hR i (wtUp α i lam n + α i)))) _,
      Bicategory.conjugateEquiv_associator_hom, conjugateEquiv_associator_inv,
      Bicategory.conjugateEquiv_whiskerLeft, conjugateEquiv_cross,
      show n + 2 - 2 - 0 = n by omega, blockCross_Fb_last, Category.assoc]
  | n + 2, r + 1, hr => by
    rw [blockCross_Eb_succ _ _ _ _ (by omega)]
    show conjugateEquiv ((adjB Q hR i lam (n + 1)).comp (adjEF Q hR i (wtUp α i lam (n + 1))))
      ((adjB Q hR i lam (n + 1)).comp (adjEF Q hR i (wtUp α i lam (n + 1)))) _ = _
    rw [Bicategory.conjugateEquiv_whiskerRight,
      conjugateEquiv_blockCross i lam (n + 1) r (by omega),
      show n + 2 - 2 - (r + 1) = n + 1 - 2 - r by omega,
      blockCross_Fb_succ i lam (n + 1) (n + 1 - 2 - r) (by omega)]

include hR in
/-- The dots and the opposites of the crossings of `F_i ^ n` satisfy the relations of the
nilHecke ring, in any 2-category whose relations contain the common ones. -/
theorem isNilHecke_Fb (i : I) (lam : X) (n : ℕ) (hQ0 : Q i i = 0) :
    IsNilHecke (blockDot (Fb α regEx domEx codEx R i lam n) (-1) i [] [] n)
      (fun r => -blockCross (Fb α regEx domEx codEx R i lam n) (-1) i [] [] n r) n := by
  have h := isNilHecke_blockUp (Eb α regEx domEx codEx R i lam n) i [] [] n Q hR hQ0 (Eb_val' ..)
  have h' := isNilHecke_antiHom (A := End (Eb α regEx domEx codEx R i lam n))
    (B := End (Fb α regEx domEx codEx R i lam n)) h
    (fun x => conjugateEquiv (adjB Q hR i lam n) (adjB Q hR i lam n) x)
    (fun x y => conjugateEquiv_add _ _ x y) (Bicategory.conjugateEquiv_id _)
    (fun x y => (Bicategory.conjugateEquiv_comp (adjB Q hR i lam n) (adjB Q hR i lam n)
      (adjB Q hR i lam n) x y).symm)
  refine isNilHecke_congr h' (fun a ha => ?_) (fun a ha => ?_)
  · show Bicategory.conjugateEquiv _ _ (blockDot _ 1 i [] [] n (n - 1 - a)) = _
    rw [conjugateEquiv_blockDot Q hR i lam n (n - 1 - a) (by omega),
      show n - 1 - (n - 1 - a) = a by omega]
  · show -Bicategory.conjugateEquiv _ _ (blockCross _ 1 i [] [] n (n - 2 - a)) = _
    rw [conjugateEquiv_blockCross Q hR i lam n (n - 2 - a) (by omega),
      show n - 2 - (n - 2 - a) = a by omega]

theorem wtUp_eq (i : I) (lam : X) (n : ℕ) : wtUp α i lam n = lam + n • α i := by
  induction n with
  | zero => simp [wtUp]
  | succ n ih => rw [wtUp, ih, succ_nsmul, add_assoc]

include hR in
/-- The diagram of the idempotent of a block of downward strands is an idempotent up to the
relations, in any 2-category whose relations contain the common ones. -/
theorem blockIdem_down_sq_sub_mem_ideal (i : I) (hQ0 : Q i i = 0) (mu : X) (m : ℕ) :
    blockIdem k α mu (-1) i m [] [] * blockIdem k α mu (-1) i m [] [] -
        blockIdem k α mu (-1) i m [] [] ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R mu
        (List.replicate m (-1, i)) (List.replicate m (-1, i)) := by
  obtain ⟨lam, rfl⟩ : ∃ lam, wtUp α i lam m = mu := ⟨mu - m • α i, by rw [wtUp_eq]; abel⟩
  have h := blockIdem_sq_sub_mem_ideal (Fb α regEx domEx codEx R i lam m) (-1) i [] [] m
    (Fb_val' ..) (by
    rw [toEnd_blockIdem _ (-1) i [] [] m (Fb_val' ..), if_neg (by decide)]
    exact signed_stair_mul_long_mul_self (isNilHecke_Fb Q hR i lam m hQ0))
  rw [Fb_val] at h
  exact h

end Mates

section Whisk

/-- Whiskering the staircase of dots of a block writes the words next to it. -/
theorem whisk_stairDots {lam mu : X} (ε : ℤˣ) (i : I) (m : ℕ) (u' v' u v : List (Letter I))
    (hv : wordAct (act α) v' lam = mu) :
    whisk k u' v' (stairDots k α mu ε i m u v : PreCell k (Letter I) (Gen I X Ex)) =
      stairDots k α lam ε i m (u' ++ u) (v ++ v') := by
  unfold stairDots
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp, map_pow, whisk_strandDot_of_eq ε i u' v' _ _ hv, List.append_assoc]

/-- Whiskering the crossing of all the strands of a block writes the words next to it. -/
theorem whisk_longCross {lam mu : X} (ε : ℤˣ) (i : I) (m : ℕ) (u' v' u v : List (Letter I))
    (hv : wordAct (act α) v' lam = mu) :
    whisk k u' v' (longCross k α mu ε i m u v : PreCell k (Letter I) (Gen I X Ex)) =
      longCross k α lam ε i m (u' ++ u) (v ++ v') := by
  unfold longCross
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp]
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp, whisk_strandCross_of_eq ε i u' v' _ _ hv, List.append_assoc]

/-- Whiskering the diagram of the idempotent of a block writes the words next to it. -/
theorem whisk_blockIdem {lam mu : X} (ε : ℤˣ) (i : I) (m : ℕ) (u' v' u v : List (Letter I))
    (hv : wordAct (act α) v' lam = mu) :
    whisk k u' v' (blockIdem k α mu ε i m u v : PreCell k (Letter I) (Gen I X Ex)) =
      blockIdem k α lam ε i m (u' ++ u) (v ++ v') := by
  unfold blockIdem
  rw [map_smul, map_mul, whisk_longCross ε i m u' v' u v hv, whisk_stairDots ε i m u' v' u v hv]

/-- Writing a word before the diagram of the idempotent of a signed sequence with divided
powers. -/
theorem whisk_seqIdem (lam : X) (w : List (ℤˣ × I × ℕ)) (u' u : List (Letter I)) :
    whisk k u' [] (seqIdem k α lam w u : PreCell k (Letter I) (Gen I X Ex)) =
      seqIdem k α lam w (u' ++ u) := by
  induction w generalizing u with
  | nil => simp [seqIdem]
  | cons s w ih =>
    rw [seqIdem, seqIdem, map_mul, ih,
      whisk_blockIdem (lam := lam) (mu := lam) s.1 s.2.1 s.2.2 u' [] u _ rfl,
      List.append_nil, List.append_assoc]

end Whisk

section SeqIdem

variable (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (hQ0 : ∀ i, Q i i = 0)
  {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}

include hR hQ0

/-- The idempotent of a block of parallel strands of one colour is an idempotent, in any
2-category whose relations contain the common ones. -/
theorem toEnd_blockIdem_mul_self (f : a ⟶ b) (ε : ℤˣ) (i : I) (u v : List (Letter I)) (m : ℕ)
    (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) :
    toEnd f (blockIdem k α a.as ε i m u v) * toEnd f (blockIdem k α a.as ε i m u v) =
      toEnd f (blockIdem k α a.as ε i m u v) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact toEnd_blockIdem_up_mul_self f i u v m Q hR (hQ0 i) hf
  · have h0 := blockIdem_down_sq_sub_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx)
      Q hR i (hQ0 i) (wordAct (act α) v a.as) m
    have h1 := whisk_mem_ideal u v h0
    rw [map_sub, map_mul, whisk_blockIdem (-1) i m u v [] [] rfl, List.append_nil, List.nil_append,
      ← hf] at h1
    have hB := blockIdem_mem_of_eq f (-1) i u v m hf
    rw [← toEnd_mul f hB hB]
    exact toEnd_eq_of_sub_mem f (mul_mem_cells hB hB) h1

/-- The 2-endomorphism given by the diagram of the idempotent of a signed sequence with divided
powers is an idempotent, in any 2-category whose relations contain the common ones. -/
theorem toEnd_seqIdem_mul_self (w : List (ℤˣ × I × ℕ)) :
    ∀ {b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
      (f : a ⟶ b) (u : List (Letter I)), f.1 = u ++ plainWord w →
      toEnd f (seqIdem k α a.as w u) * toEnd f (seqIdem k α a.as w u) =
        toEnd f (seqIdem k α a.as w u) := by
  induction w with
  | nil =>
    intro b f u _
    rw [seqIdem, toEnd_one, one_mul]
  | cons s w ih =>
    intro b f u hf
    have hpw : plainWord (s :: w) = List.replicate s.2.2 (s.1, s.2.1) ++ plainWord w := by
      simp [plainWord]
    have hf1 : f.1 = u ++ List.replicate s.2.2 (s.1, s.2.1) ++ plainWord w := by
      rw [hf, hpw, List.append_assoc]
    have hB := blockIdem_mem_of_eq f s.1 s.2.1 u (plainWord w) s.2.2 hf1
    have hS : seqIdem k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1)) ∈
        cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
      rw [hf1]; exact seqIdem_mem_cells _ _ _
    have e1 := toEnd_blockIdem_mul_self Q hR hQ0 f s.1 s.2.1 u (plainWord w) s.2.2 hf1
    have e2 := ih f (u ++ List.replicate s.2.2 (s.1, s.2.1)) hf1
    have hc : toEnd f (blockIdem k α a.as s.1 s.2.1 s.2.2 u (plainWord w)) *
        toEnd f (seqIdem k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1))) =
        toEnd f (seqIdem k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1))) *
          toEnd f (blockIdem k α a.as s.1 s.2.1 s.2.2 u (plainWord w)) := by
      refine toEnd_comm hB hS ?_
      have hS0 : seqIdem k α a.as w [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
          (Gen.cod codEx) a.as (plainWord w) (plainWord w) := by
        simpa using seqIdem_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
          (codEx := codEx) a.as w []
      have hB0 : blockIdem k α (wordAct (act α) (plainWord w) a.as) s.1 s.2.1 s.2.2 [] [] ∈
          cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx)
            (wordAct (act α) (plainWord w) a.as) (List.replicate s.2.2 (s.1, s.2.1))
            (List.replicate s.2.2 (s.1, s.2.1)) := by
        simpa using blockIdem_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
          (codEx := codEx) (wordAct (act α) (plainWord w) a.as) s.1 s.2.1 s.2.2 [] []
      have h0 := comm_mem_ideal (R := R) hS0 hB0
      have h1 := whisk_mem_ideal (a := a.as) u [] h0
      rw [map_sub, map_mul, map_mul, whisk_whisk, whisk_whisk] at h1
      simp only [List.append_nil] at h1
      rw [whisk_blockIdem s.1 s.2.1 s.2.2 u (plainWord w) [] [] rfl, whisk_seqIdem] at h1
      simp only [List.append_nil] at h1
      rw [← List.append_assoc, ← hf1] at h1
      exact h1
    rw [seqIdem, toEnd_mul f hB hS]
    calc toEnd f (seqIdem k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1))) *
          toEnd f (blockIdem k α a.as s.1 s.2.1 s.2.2 u (plainWord w)) *
          (toEnd f (seqIdem k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1))) *
            toEnd f (blockIdem k α a.as s.1 s.2.1 s.2.2 u (plainWord w)))
        = toEnd f (seqIdem k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1))) *
          (toEnd f (blockIdem k α a.as s.1 s.2.1 s.2.2 u (plainWord w)) *
            toEnd f (seqIdem k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1)))) *
            toEnd f (blockIdem k α a.as s.1 s.2.1 s.2.2 u (plainWord w)) := by
          simp only [mul_assoc]
      _ = toEnd f (seqIdem k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1))) *
          toEnd f (seqIdem k α a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1))) *
          (toEnd f (blockIdem k α a.as s.1 s.2.1 s.2.2 u (plainWord w)) *
            toEnd f (blockIdem k α a.as s.1 s.2.1 s.2.2 u (plainWord w))) := by
          rw [hc]; simp only [mul_assoc]
      _ = _ := by rw [e1, e2]

end SeqIdem

section Degree

/-- The product of a list of homogeneous elements is homogeneous of the sum of the degrees. -/
theorem _root_.PresentedBicategory.list_prod_mem_homogeneousPart {L G ι : Type*} {gdeg : G → ℤ} (l :
    List ι)
    (f : ι → PreCell k L G) (d : ι → ℤ)
    (hf : ∀ x ∈ l, f x ∈ PreCell.homogeneousPart k gdeg (d x)) :
    (l.map f).prod ∈ PreCell.homogeneousPart k gdeg (l.map d).sum := by
  induction l with
  | nil => simpa using one_mem_homogeneousPart (k := k) (gdeg := gdeg)
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact mul_mem_homogeneousPart (hf x (by simp)) (ih fun y hy => hf y (by simp [hy]))

/-- The number of dots of the staircase on `m` strands. -/
theorem sum_range_stair (m : ℕ) (c : ℤ) :
    ((List.range m).map fun r => ((m - 1 - r : ℕ) : ℤ) * c).sum = (m.choose 2 : ℤ) * c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    have h1 : ((fun r => ((m + 1 - 1 - r : ℕ) : ℤ) * c) ∘ Nat.succ) =
        fun r => ((m - 1 - r : ℕ) : ℤ) * c := by
      funext r
      simp only [Function.comp, Nat.succ_eq_add_one]
      congr 2
      omega
    rw [h1, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    simp
    ring

/-- The number of crossings of the longest permutation of `m` strands. -/
theorem sum_range_long (m : ℕ) (c : ℤ) :
    ((List.range m).reverse.map fun j => ((List.range j).map fun _ => c).sum).sum =
      (m.choose 2 : ℤ) * c := by
  rw [List.map_reverse, List.sum_reverse]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Nat.choose_succ_succ,
      Nat.choose_one_right]
    simp
    ring

variable (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ} (exDeg : Ex → ℤ)
  (hα : ∀ i j, h i (α j) = C.cartan i j)

include hα

/-- The dot on a strand has degree `2 d_i`, whatever the direction of the strand. -/
theorem strandDot_mem_homogeneousPart (lam : X) (ε : ℤˣ) (i : I) (u v : List (Letter I)) :
    strandDot k α lam ε i u v ∈
      PreCell.homogeneousPart k (Gen.deg C h exDeg) (2 * (C.d i : ℤ)) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [strandDot, if_pos rfl]
    exact gen_dot_mem_homogeneousPart C h exDeg lam u i v
  · rw [strandDot, if_neg (by decide)]
    refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (gen_unit_mem_homogeneousPart C h exDeg lam u i ((-1, i) :: v))
      (gen_dot_mem_homogeneousPart C h exDeg lam (u ++ [(-1, i)]) i ((-1, i) :: v)))
      (gen_counit_mem_homogeneousPart C h exDeg lam (u ++ [(-1, i)]) i v)) ?_
    simp only [wordAct_cons, coroot_act hα, C.cartan_diag, Units.val_neg, Units.val_one]
    ring

/-- The crossing of two neighbouring strands of the same colour has degree `-2 d_i`, whatever
the direction of the strands. -/
theorem strandCross_mem_homogeneousPart (lam : X) (ε : ℤˣ) (i : I) (u v : List (Letter I)) :
    strandCross k α lam ε i u v ∈
      PreCell.homogeneousPart k (Gen.deg C h exDeg) (-(2 * (C.d i : ℤ))) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [strandCross, if_pos rfl]
    refine mem_homogeneousPart_of_eq (gen_cross_mem_homogeneousPart C h exDeg lam u i i v) ?_
    rw [C.cartan_diag]
    ring
  · rw [strandCross, if_neg (by decide)]
    refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (gen_unit_mem_homogeneousPart C h exDeg lam u i ((-1, i) :: (-1, i) :: v))
      (gen_unit_mem_homogeneousPart C h exDeg lam (u ++ [(-1, i)]) i
        ((1, i) :: (-1, i) :: (-1, i) :: v)))
      (gen_cross_mem_homogeneousPart C h exDeg lam (u ++ [(-1, i), (-1, i)]) i i
        ((-1, i) :: (-1, i) :: v)))
      (gen_counit_mem_homogeneousPart C h exDeg lam (u ++ [(-1, i), (-1, i), (1, i)]) i
        ((-1, i) :: v)))
      (gen_counit_mem_homogeneousPart C h exDeg lam (u ++ [(-1, i), (-1, i)]) i v)) ?_
    simp only [wordAct_cons, coroot_act hα, C.cartan_diag, Units.val_neg, Units.val_one]
    ring

/-- The diagram of the idempotent of a block has degree zero. -/
theorem blockIdem_mem_homogeneousPart (lam : X) (ε : ℤˣ) (i : I) (m : ℕ)
    (u v : List (Letter I)) :
    blockIdem k α lam ε i m u v ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) 0 := by
  have hS : stairDots k α lam ε i m u v ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg)
      ((m.choose 2 : ℤ) * (2 * (C.d i : ℤ))) := by
    rw [← sum_range_stair]
    exact list_prod_mem_homogeneousPart _ _ _ fun r _ =>
      pow_mem_homogeneousPart (strandDot_mem_homogeneousPart C exDeg hα lam ε i _ _) _
  have hL : longCross k α lam ε i m u v ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg)
      ((m.choose 2 : ℤ) * (-(2 * (C.d i : ℤ)))) := by
    rw [← sum_range_long]
    exact list_prod_mem_homogeneousPart _ _ _ fun j _ =>
      list_prod_mem_homogeneousPart _ _ _ fun r _ =>
        strandCross_mem_homogeneousPart C exDeg hα lam ε i _ _
  exact Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart hL hS) (by ring))

/-- The diagram of the idempotent of a signed sequence with divided powers has degree zero. -/
theorem seqIdem_mem_homogeneousPart (lam : X) (w : List (ℤˣ × I × ℕ)) (u : List (Letter I)) :
    seqIdem k α lam w u ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) 0 := by
  induction w generalizing u with
  | nil => exact one_mem_homogeneousPart
  | cons s w ih =>
    exact mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (blockIdem_mem_homogeneousPart C exDeg hα lam s.1 s.2.1 s.2.2 u (plainWord w)) (ih _))
      (add_zero 0)

end Degree

section Final

variable (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (hQ0 : ∀ i, Q i i = 0)

include hR hQ0 in
/-- The 2-endomorphism `e_w` attached to a signed sequence with divided powers is an idempotent,
in any 2-category whose relations contain the common ones for a matrix `Q` with zero
diagonal. -/
theorem divIdem_comp_self (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (divIdem w lam mu hw : (divHom w lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k
        (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) ⟶ _) ≫ divIdem
          w lam mu hw =
      divIdem w lam mu hw := by
  have hm : seqIdem k α lam w [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam (plainWord w) (plainWord w) := seqIdem_mem_cells lam w []
  have h := toEnd_seqIdem_mul_self Q hR hQ0 w (divHom w lam mu hw : (PresentedBicategory.mk lam :
    PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
        PresentedBicategory.mk mu) []
    (List.nil_append _).symm
  rw [toEnd_of_mem (divHom w lam mu hw) hm] at h
  exact h

/-- The 2-endomorphism `e_w` attached to a signed sequence with divided powers has degree zero
for the grading by the degrees of the generators. -/
theorem divIdem_mem_grading_deg (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ}
    (exDeg : Ex → ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hRh : ∀ a x y ρ, ρ ∈ R a x y →
      ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)
    (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (divIdem w lam mu hw : (divHom w lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k
        (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) ⟶ _) ∈
      (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg _ _ 0 :=
  mk_mem_grading_deg _ _ _ (seqIdem_mem_homogeneousPart C exDeg hα lam w [])

end Final

end KacMoody
