/-
The universal connection d + ξ dt/t as a functor to the classifying prestack.
-/
import Canon.LanglandsStatement.AdjointQuotient
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.PuncturedLineFunctor

/-!
# The universal connection on the punctured line

A point of `[𝔤/G]` gives a tangent vector at the unit (`tangentVector`), and conjugation goes to
conjugation. The category `LiftedPoint` of such points with a unit lifting a point of the de Rham
prestack of `Spec k[t,t⁻¹]` lies over the adjoint quotient, and `universalConnection` takes a
morphism `(f, g)` to `(f, exp (log (t' / f t) ξ') * g)` in the classifying prestack. It is the map
`[𝔤/G] × (Spec k[t,t⁻¹])_dR → pt/G` from which the map to local systems on the projective line is
glued; at the origin it is the projection.

## Main definitions

* `LanglandsStatement.ProjectiveLine.tangentVector`
* `LanglandsStatement.ProjectiveLine.universalConnection`

## Main results

* `LanglandsStatement.ProjectiveLine.form_tangentVector_act`,
  `LanglandsStatement.ProjectiveLine.form_tangentVector_map`
* `LanglandsStatement.ProjectiveLine.elem_universalConnection_of_form_eq_zero`
-/

noncomputable section

open CategoryTheory DerivedGeometry WithConv HopfAlgebra IsNilpotent TrivSqZeroExt Bialgebra

universe u

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]

section vector

variable {R : CommAlgCat.{u} k}

/-- A point of the kernel of the reduction has the counit as reduction. -/
theorem fst_ker_apply (x : (pointReduction k H R).ker) (a : H) :
    (((x.1 : WithConv (H →ₐ[k] DualNumber R)).ofConv) a).fst =
      algebraMap k R (Coalgebra.counit a) := by
  have h := congrArg (fun p : Points k H R => (p : WithConv (H →ₐ[k] R)).ofConv a)
    (MonoidHom.mem_ker.1 x.2)
  simpa [pointReduction, HopfAlgebra.pointsMap] using h

/-- The tangent vector of a point of the kernel of the reduction. -/
def tangentVector (x : (pointReduction k H R).ker) : TangentVector k H R where
  form := toConv ((TrivSqZeroExt.sndHom (R : Type u) (R : Type u)).restrictScalars k ∘ₗ
    (x.1 : WithConv (H →ₐ[k] DualNumber R)).ofConv.toLinearMap)
  leibniz a b := by
    simp [fst_ker_apply]

/-- The value of the tangent vector. -/
@[simp]
theorem form_tangentVector (x : (pointReduction k H R).ker) (a : H) :
    (tangentVector x).form.ofConv a =
      (((x.1 : WithConv (H →ₐ[k] DualNumber R)).ofConv) a).snd := rfl

/-- The origin has the zero vector. -/
theorem form_tangentVector_one : (tangentVector (1 : (pointReduction k H R).ker)).form = 0 := by
  refine WithConv.ofConv_injective (LinearMap.ext fun a => ?_)
  simp [TrivSqZeroExt.algebraMap_eq_inl']

/-- Forms with values in `R` as constant forms with values in the dual numbers. -/
def constantForm : WithConv (H →ₗ[k] R) →+* WithConv (H →ₗ[k] DualNumber R) where
  toFun F := toConv ((inlAlgHom k (R : Type u) (R : Type u)).toLinearMap ∘ₗ F.ofConv)
  map_one' := WithConv.ofConv_injective (LinearMap.ext fun a => by
    simp [TrivSqZeroExt.algebraMap_eq_inl'])
  map_zero' := WithConv.ofConv_injective (LinearMap.ext fun a => by simp)
  map_add' F G := WithConv.ofConv_injective (LinearMap.ext fun a => by simp)
  map_mul' F G := WithConv.ofConv_injective (LinearMap.algHom_comp_convMul_distrib _ F G)

/-- A point of the kernel is the unit plus `ε` times its vector. -/
theorem pointForm_eq (x : (pointReduction k H R).ker) :
    pointForm (x.1 : WithConv (H →ₐ[k] DualNumber R)) =
      1 + (DualNumber.eps : DualNumber R) • constantForm (tangentVector x).form := by
  refine WithConv.ofConv_injective (LinearMap.ext fun a => TrivSqZeroExt.ext ?_ ?_)
  · simp [pointForm, constantForm, fst_ker_apply, TrivSqZeroExt.algebraMap_eq_inl']
  · simp [pointForm, constantForm, TrivSqZeroExt.algebraMap_eq_inl']

/-- Conjugation of kernel points is conjugation of vectors. -/
theorem form_tangentVector_act (g : Points k H R) (x : (pointReduction k H R).ker) :
    (tangentVector (conjugateByConstant k H R g x)).form =
      pointForm (g : WithConv (H →ₐ[k] R)) * (tangentVector x).form *
        pointForm ((g⁻¹ : Points k H R) : WithConv (H →ₐ[k] R)) := by
  have hc : ∀ p : Points k H R, pointForm ((constantPoint k H R p : Points k H (DualNumber R)) :
      WithConv (H →ₐ[k] DualNumber R)) = constantForm (pointForm (p : WithConv (H →ₐ[k] R))) :=
    fun p => rfl
  have h : pointForm ((conjugateByConstant k H R g x).1 : WithConv (H →ₐ[k] DualNumber R)) =
      1 + (DualNumber.eps : DualNumber R) • constantForm
        (pointForm (g : WithConv (H →ₐ[k] R)) * (tangentVector x).form *
          pointForm ((g⁻¹ : Points k H R) : WithConv (H →ₐ[k] R))) := by
    show pointForm ((constantPoint k H R g * x.1 * (constantPoint k H R g)⁻¹ :
      Points k H (DualNumber R)) : WithConv (H →ₐ[k] DualNumber R)) = _
    rw [← map_inv, Units.val_mul, Units.val_mul, map_mul, map_mul, hc, hc, pointForm_eq, mul_add,
      mul_one, add_mul, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      Units.mul_inv, map_one, map_one, ← map_mul]
  refine WithConv.ofConv_injective (LinearMap.ext fun a => ?_)
  have h' := congrArg (fun F : WithConv (H →ₗ[k] DualNumber R) => (F.ofConv a).snd) h
  simpa [pointForm, constantForm, TrivSqZeroExt.algebraMap_eq_inl'] using h'

/-- The vector of a kernel point is natural in the algebra. -/
theorem form_tangentVector_map {S : CommAlgCat.{u} k} (f : R ⟶ S)
    (x : (pointReduction k H R).ker) (a : H) :
    (tangentVector (R := S) ((lieAlgebraFunctor k H).map f x)).form.ofConv a =
      f.hom ((tangentVector x).form.ofConv a) := rfl

end vector

variable (k H)

/-- A point of the adjoint quotient with a unit lifting a point of the de Rham prestack of the
punctured line. -/
structure LiftedPoint : Type (u + 1) where
  /-- The point of the adjoint quotient. -/
  point : ActedFunctor.QuotientPoint (adjointActedFunctor k H)
  /-- The unit. -/
  lift : (point.base : Type u)ˣ

variable {k H}

namespace LiftedPoint

/-- The algebra under a lifted point. -/
abbrev base (P : LiftedPoint k H) : CommAlgCat.{u} k :=
  P.point.base

/-- A morphism of lifted points is a morphism of points that respects the lifts modulo
nilpotents. -/
structure Hom (P Q : LiftedPoint k H) where
  /-- The morphism of points. -/
  point : P.point ⟶ Q.point
  /-- The units have the same image modulo nilpotents. -/
  lift : IsNilpotent ((Q.lift : Q.base) - point.base.hom (P.lift : P.base))

instance : Category.{u} (LiftedPoint k H) where
  Hom := Hom
  id P := ⟨𝟙 P.point, by
    change IsNilpotent ((P.lift : P.base) - (P.lift : P.base))
    simp⟩
  comp {P Q R} m n := ⟨m.point ≫ n.point, by
    change IsNilpotent ((R.lift : R.base) - n.point.base.hom (m.point.base.hom (P.lift : P.base)))
    rw [← sub_add_sub_cancel (R.lift : R.base) (n.point.base.hom (Q.lift : Q.base)), ← map_sub]
    exact Commute.isNilpotent_add (Commute.all _ _) n.lift (m.lift.map n.point.base.hom)⟩
  id_comp m := by cases m; congr 1; exact Category.id_comp _
  comp_id m := by cases m; congr 1; exact Category.comp_id _
  assoc l m n := by congr 1; exact Category.assoc _ _ _

/-- The group element of a morphism, as a point. -/
abbrev elem {P Q : LiftedPoint k H} (m : P ⟶ Q) : Points k H Q.base := m.point.elem

/-- The image of the lift of the source as a unit. -/
abbrev pushLift {P Q : LiftedPoint k H} (m : P ⟶ Q) : (Q.base : Type u)ˣ :=
  Units.map (m.point.base.hom : P.base →* Q.base) P.lift

/-- The ratio of the lift of the target to that of the source is unipotent. -/
theorem isNilpotent_ratio_sub_one {P Q : LiftedPoint k H} (m : P ⟶ Q) :
    IsNilpotent (((Q.lift * (pushLift m)⁻¹ : (Q.base : Type u)ˣ) : Q.base) - 1) := by
  have e : ((Q.lift * (pushLift m)⁻¹ : (Q.base : Type u)ˣ) : Q.base) - 1 =
      ((Q.lift : Q.base) - (pushLift m : Q.base)) *
        (((pushLift m)⁻¹ : (Q.base : Type u)ˣ) : Q.base) := by
    rw [Units.val_mul, sub_mul, Units.mul_inv]
  rw [e]
  exact (Commute.all _ _).isNilpotent_mul_right m.lift

end LiftedPoint

variable [Algebra ℚ k]

/-- An algebra over a `ℚ`-algebra is one. -/
@[implicit_reducible]
def algebraRatOf (R : CommAlgCat.{u} k) : Algebra ℚ R :=
  Algebra.compHom R (algebraMap ℚ k)

attribute [local instance] algebraRatOf

/-- The transition point of a morphism of lifted points. -/
def liftTransition {P Q : LiftedPoint k H} (m : P ⟶ Q) : Points k H Q.base :=
  expUnit (tangentVector Q.point.point)
    (isNilpotent_logUnipotent ((Q.lift * (LiftedPoint.pushLift m)⁻¹ : (Q.base : Type u)ˣ) : Q.base))

/-- The form of the transition point. -/
theorem val_liftTransition {P Q : LiftedPoint k H} (m : P ⟶ Q) :
    (liftTransition m : WithConv (H →ₐ[k] Q.base)) =
      formalExp (tangentVector Q.point.point).form (tangentVector Q.point.point).leibniz
        (logUnipotent ((Q.lift * (LiftedPoint.pushLift m)⁻¹ : (Q.base : Type u)ˣ) : Q.base))
        (isNilpotent_logUnipotent _) :=
  rfl

/-- Transition points compose. -/
theorem liftTransition_comp {P Q R : LiftedPoint k H} (m : P ⟶ Q) (n : Q ⟶ R) :
    liftTransition (m ≫ n) * (LiftedPoint.elem n) =
      liftTransition n * (LiftedPoint.elem n) *
        HopfAlgebra.pointsMap k H n.point.base.hom (liftTransition m) := by
  let f := n.point.base.hom
  let ξ : (pointReduction k H R.base).ker :=
    (lieAlgebraFunctor k H).map n.point.base Q.point.point
  let e : R.base := f (logUnipotent ((Q.lift * (LiftedPoint.pushLift m)⁻¹ :
    (Q.base : Type u)ˣ) : Q.base))
  have he : IsNilpotent e := (isNilpotent_logUnipotent _).map f
  have hm : HopfAlgebra.pointsMap k H f (liftTransition m) = expUnit (tangentVector ξ) he := by
    refine Units.ext (WithConv.ofConv_injective ?_)
    show f.comp (liftTransition m : WithConv (H →ₐ[k] Q.base)).ofConv = _
    rw [val_liftTransition]
    exact comp_formalExp (tangentVector Q.point.point).leibniz f (isNilpotent_logUnipotent _)
      (fun a => form_tangentVector_map n.point.base Q.point.point a) (tangentVector ξ).leibniz
  have hR : R.point.point = conjugateByConstant k H R.base (LiftedPoint.elem n) ξ :=
    (n.point.act_map).symm
  let g : tangentVector ξ ⟶ tangentVector R.point.point := ⟨(LiftedPoint.elem n), by
    rw [hR, form_tangentVector_act, mul_assoc _ _ (pointForm ((LiftedPoint.elem n) :
      WithConv (H →ₐ[k] R.base))), ← map_mul, Units.inv_mul, map_one, mul_one]⟩
  rw [hm, mul_assoc (liftTransition n)]
  rw [show (LiftedPoint.elem n) * expUnit (tangentVector ξ) he =
    expUnit (tangentVector R.point.point) he * (LiftedPoint.elem n) from mul_expUnit g he, ← mul_assoc]
  congr 1
  refine Units.ext ?_
  rw [Units.val_mul, val_liftTransition, val_liftTransition]
  show _ = _ * formalExp (tangentVector R.point.point).form
    (tangentVector R.point.point).leibniz e he
  rw [← formalExp_add (tangentVector R.point.point).leibniz (isNilpotent_logUnipotent _) he
    (Commute.isNilpotent_add (Commute.all _ _) (isNilpotent_logUnipotent _) he)]
  congr 1
  have hn := LiftedPoint.isNilpotent_ratio_sub_one n
  have hm' := LiftedPoint.isNilpotent_ratio_sub_one m
  have h2 : IsNilpotent (f ((Q.lift * (LiftedPoint.pushLift m)⁻¹ : (Q.base : Type u)ˣ) : Q.base) - 1) := by
    simpa using hm'.map f
  show _ = _ + f (logUnipotent _)
  rw [map_logUnipotent f hm', ← logUnipotent_mul hn h2]
  congr 1
  show _ = ((R.lift * (LiftedPoint.pushLift n)⁻¹ *
    Units.map (f : Q.base →* R.base) (Q.lift * (LiftedPoint.pushLift m)⁻¹) : (R.base : Type u)ˣ) : R.base)
  congr 1
  rw [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]
  rfl

variable (k H) in
/-- The universal connection. -/
def universalConnection :
    LiftedPoint k H ⥤ ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) where
  obj P := ⟨P.base, PUnit.unit⟩
  map {P Q} m := ⟨m.point.base, liftTransition m * (LiftedPoint.elem m), rfl⟩
  map_id P := by
    refine ActedFunctor.QuotientPoint.Hom.ext rfl ?_
    show liftTransition (𝟙 P) * (1 : Points k H P.base) = 1
    rw [mul_one]
    refine Units.ext ?_
    rw [val_liftTransition]
    have h : (P.lift * (LiftedPoint.pushLift (𝟙 P))⁻¹ : (P.base : Type u)ˣ) = 1 := by
      rw [show LiftedPoint.pushLift (𝟙 P) = P.lift from Units.ext rfl, mul_inv_cancel]
    simp only [h, Units.val_one, logUnipotent_one, formalExp_zero]
  map_comp {P Q R} m n := by
    refine ActedFunctor.QuotientPoint.Hom.ext rfl ?_
    show liftTransition (m ≫ n) * ((LiftedPoint.elem n) *
        HopfAlgebra.pointsMap k H n.point.base.hom (LiftedPoint.elem m)) =
      liftTransition n * (LiftedPoint.elem n) *
        HopfAlgebra.pointsMap k H n.point.base.hom (liftTransition m * (LiftedPoint.elem m))
    rw [map_mul, ← mul_assoc, ← mul_assoc, liftTransition_comp]

/-- At the origin the universal connection is the projection. -/
theorem elem_universalConnection_of_form_eq_zero {P Q : LiftedPoint k H} (m : P ⟶ Q)
    (h : (tangentVector Q.point.point).form = 0) :
    ((universalConnection k H).map m).elem = (LiftedPoint.elem m) := by
  show liftTransition m * (LiftedPoint.elem m) = (LiftedPoint.elem m)
  refine mul_eq_right.2 (Units.ext (WithConv.ofConv_injective
    (AlgHom.toLinearMap_injective (toConv_injective ?_))))
  rw [val_liftTransition, toLinearMap_formalExp, h, smul_zero, exp_zero]
  exact AlgHom.toLinearMap_convOne.symm

end LanglandsStatement.ProjectiveLine
