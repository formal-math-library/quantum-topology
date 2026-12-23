/-
The string `E^(l + q) F^(r + q)` in the operator calculus.
-/
import Canon.Lemmas.FoamCategories.Invariance.StringCalculus
import Canon.Lemmas.FoamCategories.Invariance.UpperLoop

/-!
# The blocks `E_i ^ (l + q)` and `F_i ^ (r + q)` as a string

The operators of the strands `E_i ^ (l + q)` and `F_i ^ (r + q)` side by side, with the cups `η'`
and the caps `ε` between the two blocks, form a string in the sense of `FoamCat.IsStringData`
(`FoamCat.isStringData_upperStringOps`), the companion of `FoamCat.stringOps`.

## Main results

* `FoamCat.isStringData_upperStringOps`.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k}
  (a : X) (i : I) (l r : ℕ)

variable (α R) in
/-- The operators of the string `E_i ^ (l + q) F_i ^ (r + q)` over the weight `a`: the projection,
the dots and the crossings of the strands `E_i`, the dots and the opposites of the crossings of the
strands `F_i`, and the cup `η'` and the cap `ε` between the two blocks. -/
noncomputable def upperStringOps : StringData (Module.End k (UFam k α R a)) where
  P q := P a [] (List.replicate (l + q) (1, i) ++ List.replicate (r + q) (-1, i))
  X q s := Zdot a (List.replicate s (1, i)) i
    (List.replicate (l + q - 1 - s) (1, i) ++ List.replicate (r + q) (-1, i))
  T q s := Zcross a (List.replicate s (1, i)) i i
    (List.replicate (l + q - 2 - s) (1, i) ++ List.replicate (r + q) (-1, i))
  Y q s := ZdotF a (List.replicate s (-1, i) ++ List.replicate (l + q) (1, i)) i
    (List.replicate (r + q - 1 - s) (-1, i))
  U q s := -ZcrossF a (List.replicate s (-1, i) ++ List.replicate (l + q) (1, i)) i i
    (List.replicate (r + q - 2 - s) (-1, i))
  cup q := Zlunit a (List.replicate (l + q) (1, i)) i (List.replicate (r + q) (-1, i))
  cap q := Zcounit a (List.replicate (l + q) (1, i)) i (List.replicate (r + q) (-1, i))

variable (R) in
/-- **The string**: its operators satisfy the relations of `FoamCat.IsStringData`. -/
theorem isStringData_upperStringOps [HasCoreRel α Q R] (hQ0 : Q i i = 0) :
    IsStringData (upperStringOps α R a i l r) l r := by
  have hdF := (Spanning.isCellOp_dotF (α := α) (R := R) a i).isSpanOp
  have hd := (isCellOp_dot (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) a i).isSpanOp
  have hxF := (isCellOp_crossF (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) a i i).isSpanOp
  have hx := (isCellOp_cross (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) a i i).isSpanOp
  have hu := (isCellOp_lunit (α := α) (R := R) a i).isSpanOp
  have hl := (isCellOp_counit (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) a i).isSpanOp
  have hneg : ∀ {A B A' B' : Module.End k (UFam k α R a)}, A * B = B' * A' →
      A * -B = -B' * A' := fun e => by
    ext g : 1
    have e' := LinearMap.congr_fun e g
    simp only [Module.End.mul_apply, LinearMap.neg_apply, map_neg] at e' ⊢
    rw [e']
  refine
    { left := fun q => ?_
      right := fun q => ?_
      dot_dot := fun q x y hr hs => ?_
      dot_cross := fun q x y hr hs => ?_
      cross_dot := fun q x y hr hs => ?_
      cross_cross := fun q x y hr hs => ?_
      proj_cup := fun q => ?_
      cup_proj := fun q => ?_
      cap_proj := fun q => ?_
      cup_left := fun q x hr => ?_
      cup_right := fun q x hr => ?_
      cap_left := fun q x hr => ?_
      cap_right := fun q x hr => ?_ }
  · have key := isNilHeckeAt_blockUp R (α := α) a [] (List.replicate (r + q) (-1, i))
      i hQ0 (l + q)
    simp only [List.append_nil] at key
    exact key
  · have key := isNilHeckeAt_blockDown R (α := α) a (List.replicate (l + q) (1, i)) [] i hQ0
      (r + q)
    simp only [List.append_nil, P, List.reverse_replicate] at key
    exact key
  · refine exch_mul a hd hdF
      (List.replicate (l + q - 1 - x) (1, i) ++ List.replicate y (-1, i))
      ?_ ?_ ?_ ?_ <;>
      simp [replicate_cons] <;>
      omega
  · refine hneg (exch_mul a hd hxF
      (List.replicate (l + q - 1 - x) (1, i) ++ List.replicate y (-1, i))
      ?_ ?_ ?_ ?_) <;>
      simp [replicate_cons] <;>
      omega
  · refine exch_mul a hx hdF
      (List.replicate (l + q - 2 - x) (1, i) ++ List.replicate y (-1, i))
      ?_ ?_ ?_ ?_ <;>
      simp [replicate_cons] <;>
      omega
  · refine hneg (exch_mul a hx hxF
      (List.replicate (l + q - 2 - x) (1, i) ++ List.replicate y (-1, i))
      ?_ ?_ ?_ ?_) <;>
      simp [replicate_cons] <;>
      omega
  · ext f : 1
    refine P_Zlunit a _ _ _ _ _ ?_ f
    simp
  · ext f : 1
    refine Zlunit_P a _ _ _ _ _ ?_ f
    simp [replicate_cons, ← List.replicate_succ]
    congr 2
  · ext f : 1
    refine Zcounit_P a _ _ _ _ _ ?_ f
    simp
  · refine (exch_mul a hx hu (List.replicate (l + q - 2 - x) (1, i))
      ?_ ?_ ?_ ?_).symm <;>
      simp [replicate_cons, ← List.replicate_succ] <;>
      first | omega | (congr 2; omega)
  · simp only [upperStringOps, SemiconjBy,
      show r + (q + 1) - 2 - (1 + x) = r + q - 2 - x by omega]
    refine hneg (exch_mul a hu hxF (List.replicate x (-1, i))
      ?_ ?_ ?_ ?_) <;>
      simp [replicate_cons, ← List.replicate_succ] <;>
      first | omega | (congr 2; omega)
  · refine (exch_mul a hx hl (List.replicate (l + q - 2 - x) (1, i))
      ?_ ?_ ?_ ?_).symm <;>
      simp [replicate_cons, ← List.replicate_succ] <;>
      first | omega | (congr 2; omega)
  · simp only [upperStringOps, SemiconjBy,
      show r + (q + 1) - 2 - (1 + x) = r + q - 2 - x by omega]
    refine hneg (exch_mul a hl hxF (List.replicate x (-1, i))
      ?_ ?_ ?_ ?_) <;>
      simp [replicate_cons, ← List.replicate_succ] <;>
      first | omega | (congr 2; omega)

end FoamCat
