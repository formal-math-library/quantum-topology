/-
A strand `E` passing a block of strands `F` of another colour.
-/
import Canon.Lemmas.FoamCategories.Invariance.FarDiagram
import Canon.Lemmas.FoamCategories.Invariance.FarPasses

/-!
# A strand `E_j` passing a block `F_i^b`

For `i ≠ j` the row of sideways crossings from `F_i^b E_j` to `E_j F_i^b` is inverse to the row
back (`FoamCat.sidewaysRow_mul_sidewaysBack`, `FoamCat.sidewaysBack_mul_sidewaysRow`), has
degree zero (`FoamCat.isGradedOp_sidewaysRow`) and carries the cup of a new pair `E_i F_i` on the
left of the row to the cup on the right of `E_j` followed by the crossing
(`FoamCat.Zlunit_mul_sidewaysRow`).

## Main definitions

* `FoamCat.sidewaysRow`, `FoamCat.sidewaysBack`.
-/

universe u v w

open PresentedBicategory KacMoody KacMoody.Spanning

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ} (a : X) (i j : I)

/-- The row of crossings from `F_i^b E_j` to `E_j F_i^b`. -/
abbrev sidewaysRow (b : ℕ) (ur v : List (Letter I)) : Module.End k (UFam k α R a) :=
  passRow a ur (List.replicate b (-1, i)) (1, j) v

/-- The row of crossings from `E_j F_i^b` back to `F_i^b E_j`. -/
abbrev sidewaysBack (b : ℕ) (ur v : List (Letter I)) : Module.End k (UFam k α R a) :=
  farRect a ur [(1, j)] (List.replicate b (-1, i)) v

variable {a i j}

variable [hleft : HasLeftRel α h Q c R] (hij : i ≠ j)

include hleft hij

/-- The two sideways crossings of a strand `F_i` and a strand `E_j` are inverse. -/
theorem farSwap_sideways (ur v : List (Letter I)) :
    (farSwap a ur (-1, i) (1, j) v * farSwap a ur (1, j) (-1, i) v :
        Module.End k (UFam k α R a)) = P a ur ((-1, i) :: (1, j) :: v) ∧
      (farSwap a ur (1, j) (-1, i) v * farSwap a ur (-1, i) (1, j) v :
        Module.End k (UFam k α R a)) = P a ur ((1, j) :: (-1, i) :: v) := by
  simp only [farSwap, if_true, (by decide : ((-1 : ℤˣ) = 1) = False), if_false]
  exact ⟨LinearMap.ext fun f =>
      Zsigma'_Zsigma_of_ne (h := h) (c := c) (Q := Q) a ur hij.symm v f,
    LinearMap.ext fun f => Zsigma_Zsigma'_of_ne (h := h) (c := c) (Q := Q) a ur hij.symm v f⟩

/-- The row followed by the row back is the identity. -/
theorem sidewaysRow_mul_sidewaysBack (b : ℕ) (ur v : List (Letter I)) :
    (sidewaysRow a i j b ur v * sidewaysBack a i j b ur v : Module.End k (UFam k α R a)) =
      P a ur (List.replicate b (-1, i) ++ (1, j) :: v) :=
  passRow_mul_farRect_of_swap _ _ ur v fun x hx ur v => by
    rw [List.eq_of_mem_replicate hx]
    exact (farSwap_sideways (h := h) (c := c) (Q := Q) hij ur v).1

/-- The row back followed by the row is the identity. -/
theorem sidewaysBack_mul_sidewaysRow : ∀ (b : ℕ) (ur v : List (Letter I)),
    (sidewaysBack a i j b ur v * sidewaysRow a i j b ur v : Module.End k (UFam k α R a)) =
      P a ur ((1, j) :: (List.replicate b (-1, i) ++ v))
  | 0, ur, v => by
    ext f : 1
    simp [sidewaysRow, sidewaysBack, farRect, passRow]
  | b + 1, ur, v => by
    ext f : 1
    have ih := fun g => LinearMap.congr_fun
      (sidewaysBack_mul_sidewaysRow b ((-1, i) :: ur) v) g
    have h2 := fun g => LinearMap.congr_fun
      (farSwap_sideways (α := α) (R := R) (a := a) (h := h) (c := c) (Q := Q) hij ur
        (List.replicate b (-1, i) ++ v)).2 g
    have hs := (isCellOp_farSwap (α := α) (R := R) a (1, j) (-1, i)).isSpanOp.sees ur
      (List.replicate b (-1, i) ++ v)
    simp only [sidewaysRow, sidewaysBack, Module.End.mul_apply, List.cons_append,
      List.nil_append] at ih h2 hs
    have hp := (isCellOp_farSwap (α := α) (R := R) a (1, j) (-1, i)).isSpanOp.proj ur
      (List.replicate b (-1, i) ++ v)
    simp only [List.cons_append, List.nil_append] at hp
    simp only [sidewaysRow, sidewaysBack, List.replicate_succ, farRect, passRow,
      Module.End.mul_apply, ih, List.cons_append, List.nil_append]
    simp only [P_cons, hs, h2, P_P]

omit hij in
/-- **The cup through the row**: a new pair `E_i F_i` on the left of `F_i^b E_j`, then the row,
is the row, then the pair on the right of `E_j` and the crossing. -/
theorem Zlunit_mul_sidewaysRow (b : ℕ) (ur v : List (Letter I)) :
    (Zlunit a ur i (List.replicate b (-1, i) ++ (1, j) :: v) *
        sidewaysRow a i j (b + 1) ((1, i) :: ur) v : Module.End k (UFam k α R a)) =
      sidewaysRow a i j b ur v * (Zlunit a ((1, j) :: ur) i (List.replicate b (-1, i) ++ v) *
        Zcross a ur j i ((-1, i) :: (List.replicate b (-1, i) ++ v))) := by
  ext f : 1
  have e := fun g => (isCellOp_lunit (α := α) (R := R) a i).isSpanOp.exch
    (isSpanOp_passRow (α := α) (R := R) a (1, j) (List.replicate b (-1, i))) ur [] v g
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.append_assoc] at e
  simp only [sidewaysRow, List.replicate_succ, passRow, Module.End.mul_apply, farSwap, if_true,
    (by decide : ((-1 : ℤˣ) = 1) = False), if_false, e]
  rw [Zlunit_Zsigma' (h := h) (c := c) (Q := Q)]

omit hleft hij

variable (i j) {C : QuantumGroup.CartanDatum I} (hα : ∀ i j, h i (α j) = C.cartan i j)

include hα

/-- The sideways crossings of a strand `E_j` and a strand `F_i` have degree zero. -/
theorem isGradedOp_farSwap_sideways :
    IsGradedOp (α := α) (R := R) C h a (fun ur v => farSwap a ur (1, j) (-1, i) v)
        [(1, j), (-1, i)] [(-1, i), (1, j)] (fun _ => 0) ∧
      IsGradedOp (α := α) (R := R) C h a (fun ur v => farSwap a ur (-1, i) (1, j) v)
        [(-1, i), (1, j)] [(1, j), (-1, i)] (fun _ => 0) := by
  simp only [farSwap, if_true, (by decide : ((-1 : ℤˣ) = 1) = False), if_false]
  have hs := C.symm i j
  refine ⟨?_, ?_⟩
  · refine ((((isGradedOp_gen C h a (isGenFam_unit i)).whisk [] [(1, j), (-1, i)]).comp
      ((isGradedOp_gen C h a (isGenFam_cross i j)).whisk [(-1, i)] [(-1, i)])).comp
        ((isGradedOp_gen C h a (isGenFam_counit i)).whisk [(-1, i), (1, j)] [])).congr
          (by simp) (by simp) fun μ => ?_
    simp [Gen.unit, Gen.counit, Gen.cross, Gen.deg, wordAct, act, hα, C.cartan_diag]
    ring
  · refine ((((isGradedOp_gen C h a (isGenFam_lunit i)).whisk [(-1, i), (1, j)] []).comp
      ((isGradedOp_gen C h a (isGenFam_cross j i)).whisk [(-1, i)] [(-1, i)])).comp
        ((isGradedOp_gen C h a (isGenFam_lcounit i)).whisk [] [(1, j), (-1, i)])).congr
          (by simp) (by simp) fun μ => ?_
    simp [Gen.lunit, Gen.lcounit, Gen.cross, Gen.extra, Gen.deg, leftDeg, wordAct, act, hα,
      C.cartan_diag]
    linear_combination hs

/-- The rows have degree zero. -/
theorem isGradedOp_sidewaysRow : ∀ b : ℕ,
    IsGradedOp (α := α) (R := R) C h a (fun ur v => sidewaysRow a i j b ur v)
      (List.replicate b (-1, i) ++ [(1, j)]) ((1, j) :: List.replicate b (-1, i)) (fun _ => 0)
  | 0 => by
    simpa [sidewaysRow, passRow] using
      isGradedOp_P (α := α) (R := R) (C := C) (h := h) (a := a) [(1, j)]
  | b + 1 => by
    have h₁ := (isGradedOp_sidewaysRow b).whisk [(-1, i)] []
    have h₂ := (isGradedOp_farSwap_sideways (α := α) (R := R) (a := a) i j hα).2.whisk []
      (List.replicate b (-1, i))
    simp only [List.nil_append, List.append_nil, List.reverse_nil, List.cons_append,
      List.reverse_cons] at h₁ h₂
    simpa [sidewaysRow, passRow, List.replicate_succ] using h₁.comp h₂

/-- The rows back have degree zero. -/
theorem isGradedOp_sidewaysBack : ∀ b : ℕ,
    IsGradedOp (α := α) (R := R) C h a (fun ur v => sidewaysBack a i j b ur v)
      ((1, j) :: List.replicate b (-1, i)) (List.replicate b (-1, i) ++ [(1, j)]) (fun _ => 0)
  | 0 => by
    simpa [sidewaysBack, farRect] using
      isGradedOp_P (α := α) (R := R) (C := C) (h := h) (a := a) [(1, j)]
  | b + 1 => by
    have h₁ := (isGradedOp_farSwap_sideways (α := α) (R := R) (a := a) i j hα).1.whisk []
      (List.replicate b (-1, i))
    have h₂ := (isGradedOp_sidewaysBack b).whisk [(-1, i)] []
    simp only [List.nil_append, List.append_nil, List.reverse_nil, List.cons_append,
      List.reverse_cons] at h₁ h₂
    simpa [sidewaysBack, farRect, passRow_one, List.replicate_succ] using h₁.comp h₂

end FoamCat

end
