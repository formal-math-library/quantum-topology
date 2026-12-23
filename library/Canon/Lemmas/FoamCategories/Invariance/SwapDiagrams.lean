/-
The diagrams of the full crossings of two blocks of strands.
-/
import Canon.Lemmas.FoamCategories.Invariance.SwapGrid
import Canon.Lemmas.Bicategory.PresentedGraded

/-!
# The diagrams of the full crossings of two blocks of strands

When the crossing `S.σ` is the operator of diagrams `σc`, the full crossing `S.rect` is the
operator of the diagram `FoamCat.rectDiag`, which lies in the spans between the two words and is
homogeneous of degree zero when the crossings are.

## Main results

* `FoamCat.IsSwapData.rect_eq_P_mul_rep`, `FoamCat.rectDiag_mem_cells`,
  `FoamCat.rectDiag_mem_homogeneousPart`.
-/

universe u v w

open PresentedBicategory KacMoody

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

variable (α) in
/-- The diagram of a strand `la` crossing `j` strands `lb`, over the weight right of them. -/
noncomputable def rowDiag (lb : Letter I)
    (σc : X → PreCell k (Letter I) (Gen I X (LeftGen I X))) :
    ℕ → X → PreCell k (Letter I) (Gen I X (LeftGen I X))
  | 0, _ => 1
  | j + 1, μ => whisk k [] [lb] (rowDiag lb σc j (wordAct (act α) [lb] μ)) *
      whisk k (List.replicate j lb) [] (σc μ)

variable (α) in
/-- The diagram of a block of `m` strands `la` crossing a block of `j` strands `lb`, over the
weight right of them. -/
noncomputable def rectDiag (la lb : Letter I)
    (σc : X → PreCell k (Letter I) (Gen I X (LeftGen I X))) :
    ℕ → ℕ → X → PreCell k (Letter I) (Gen I X (LeftGen I X))
  | 0, _, _ => 1
  | m + 1, j, μ => whisk k [la] [] (rectDiag la lb σc m j μ) *
      whisk k [] (List.replicate m la) (rowDiag α lb σc j (wordAct (act α) (List.replicate m la) μ))

variable {la lb : Letter I} {σc : X → PreCell k (Letter I) (Gen I X (LeftGen I X))}

/-- The diagram of a row, in the spans between its words. -/
theorem rowDiag_mem_cells (hc : ∀ μ, σc μ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) μ [la, lb] [lb, la]) :
    ∀ (j : ℕ) (μ : X), rowDiag α lb σc j μ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) μ (la :: List.replicate j lb) (List.replicate j lb ++ [la])
  | 0, μ => by simpa [rowDiag] using one_mem_cells (k := k) (act := act α) μ [la]
  | j + 1, μ => by
    have h₁ := whisk_mem_cells (k := k) (u := []) (v := [lb])
      (rowDiag_mem_cells hc j (wordAct (act α) [lb] μ))
    have h₂ := whisk_mem_cells (k := k) (u := List.replicate j lb) (v := [])
      (a := μ) (hc (wordAct (act α) [] μ))
    simp only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append,
      wordAct_nil] at h₁ h₂
    simpa [rowDiag, List.replicate_succ'] using mul_mem_cells h₁ h₂

/-- The diagram of a rectangle, in the spans between its words. -/
theorem rectDiag_mem_cells (hc : ∀ μ, σc μ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) μ [la, lb] [lb, la]) :
    ∀ (m j : ℕ) (μ : X), rectDiag α la lb σc m j μ ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) μ (List.replicate m la ++ List.replicate j lb)
      (List.replicate j lb ++ List.replicate m la)
  | 0, j, μ => by
    simpa [rectDiag] using one_mem_cells (k := k) (act := act α) μ (List.replicate j lb)
  | m + 1, j, μ => by
    have h₁ := whisk_mem_cells (k := k) (u := [la]) (v := []) (a := μ)
      (rectDiag_mem_cells hc m j (wordAct (act α) [] μ))
    have h₂ := whisk_mem_cells (k := k) (u := []) (v := List.replicate m la) (a := μ)
      (rowDiag_mem_cells hc j (wordAct (act α) (List.replicate m la) μ))
    simp only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append,
      wordAct_nil] at h₁ h₂
    simpa [rectDiag, List.replicate_succ] using mul_mem_cells h₁ h₂

/-- The diagram of a rectangle of crossings of degree zero has degree zero. -/
theorem rectDiag_mem_homogeneousPart {gdeg : Gen I X (LeftGen I X) → ℤ}
    (hc : ∀ μ, σc μ ∈ PreCell.homogeneousPart k gdeg 0) (m j : ℕ) (μ : X) :
    rectDiag α la lb σc m j μ ∈ PreCell.homogeneousPart k gdeg 0 := by
  have hrow : ∀ (j : ℕ) (μ : X), rowDiag α lb σc j μ ∈ PreCell.homogeneousPart k gdeg 0 := by
    intro j
    induction j with
    | zero => exact fun _ => one_mem_homogeneousPart
    | succ j ih =>
      exact fun μ => mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (whisk_mem_homogeneousPart _ _ (ih _)) (whisk_mem_homogeneousPart _ _ (hc _))) (add_zero 0)
  induction m with
  | zero => exact one_mem_homogeneousPart
  | succ m ih =>
    exact mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (whisk_mem_homogeneousPart _ _ ih)
      (whisk_mem_homogeneousPart _ _ (hrow _ _))) (add_zero 0)

namespace IsSwapData

variable {a : X} {S : SwapData k α R a} {sA sB : k} (hS : IsSwapData S sA sB)
  (hσ : ∀ ur v, S.σ ur v = rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
    (whisk k ur.reverse v (σc (wordAct (act α) v a))))

include hσ

/-- A row is the operator of its diagram. -/
theorem row_eq_P_mul_rep : ∀ (j : ℕ) (ur v : List (Letter I)),
    S.row ur j v = P a ur (S.la :: S.wb j ++ v) *
      rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (whisk k ur.reverse v (rowDiag α S.lb σc j (wordAct (act α) v a)))
  | 0, ur, v => by simp [SwapData.row, rowDiag]
  | j + 1, ur, v => by
    rw [SwapData.row, row_eq_P_mul_rep j ur (S.lb :: v), hσ, mul_assoc, ← map_mul, rowDiag]
    simp [whisk_whisk, replicate_cons]

include hS in
/-- **A rectangle is the operator of its diagram.** -/
theorem rect_eq_P_mul_rep : ∀ (m : ℕ) (ur : List (Letter I)) (j : ℕ) (v : List (Letter I)),
    S.rect ur m j v = P a ur (S.wa m ++ S.wb j ++ v) *
      rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (whisk k ur.reverse v (rectDiag α S.la S.lb σc m j (wordAct (act α) v a)))
  | 0, ur, j, v => by simp [SwapData.rect, rectDiag]
  | m + 1, ur, j, v => by
    have e := span_mul_P (hS.span_rect m j) (S.la :: ur) v
    have hw : (P a ur (S.la :: S.wb j ++ (S.wa m ++ v)) : Module.End k (UFam k α R a)) =
        P a (S.la :: ur) (S.wb j ++ S.wa m ++ v) := by simp [P]
    rw [SwapData.rect, row_eq_P_mul_rep hσ j ur (S.wa m ++ v), hw, ← mul_assoc, e,
      rect_eq_P_mul_rep m (S.la :: ur) j v, mul_assoc, ← map_mul, rectDiag]
    simp [whisk_whisk, P, List.replicate_succ, wordAct_append]

include hS in
/-- A rectangle between the projection onto its word and the empty words. -/
theorem rect_nil_eq_P_mul_rep (m j : ℕ) :
    S.rect [] m j [] = P a [] (S.wa m ++ S.wb j) *
      rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (rectDiag α S.la S.lb σc m j a) := by
  simpa using hS.rect_eq_P_mul_rep hσ m [] j []

end IsSwapData

end FoamCat
