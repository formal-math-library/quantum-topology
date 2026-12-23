/-
The universal connection at a vector of square zero is the connection d + a dt/t.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.UniversalConnection
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.UniversalTransport

/-!
# The universal connection at a first-order vector

The points of the punctured line with values in `R`-algebras, paired with a constant vector `x`,
are lifted points of the domain of the universal connection, so they give a section of the
classifying prestack. When the vector `a` of `x` has square zero, this section is the family of
the connection `d + a dt/t`.

## Main definitions

* `LanglandsStatement.ProjectiveLine.constantLiftedFunctor`

## Main results

* `LanglandsStatement.ProjectiveLine.exists_universalConnection_familyObj_hom`
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open TensorProduct HopfAlgebra HopfAlgebra.AffineTorsor WithConv IsNilpotent
open scoped LaurentPolynomial

universe u

namespace LanglandsStatement.ProjectiveLine

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {R : Type u} [CommRing R]
  [Algebra k R] (x : (pointReduction k H (CommAlgCat.of k R)).ker)

/-- An element carried along two maps is the element carried along their composite. -/
theorem map_map_of_comp_eq (F : CommAlgCat.{u} k ⥤ Type u) {S₀ S T : CommAlgCat.{u} k}
    (y : F.obj S₀) {i : S₀ ⟶ S} {j : S₀ ⟶ T} {φ : S ⟶ T} (h : i ≫ φ = j) :
    F.map φ (F.map i y) = F.map j y := by
  subst h
  exact (F.map_comp_apply i φ y).symm

/-- The constant vector at a point of the punctured line, with the coordinate as lift. -/
def constantLiftedPoint (z : (puncturedFinitePoints (k := k)).FullSubcategory) : LiftedPoint k H :=
  ⟨⟨(values R).obj z.obj,
    (lieAlgebraFunctor k H).map (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft :
      R →ₐ[k] R ⊗[k] z.obj.alg)) x⟩,
    Units.map ((Algebra.TensorProduct.includeRight : z.obj.alg →ₐ[k] R ⊗[k] z.obj.alg) :
      z.obj.alg →* R ⊗[k] z.obj.alg) z.property.2.unit⟩

/-- The points of the punctured line with a constant vector, as a functor to lifted points. -/
def constantLiftedFunctor :
    (puncturedFinitePoints (k := k)).FullSubcategory ⥤ LiftedPoint k H where
  obj z := constantLiftedPoint x z
  map {z w} f :=
    { point :=
        { base := (values R).map f.hom
          elem := 1
          act_map := (conjugateByConstant_one k H ((values R).obj w.obj) _).trans
            (map_map_of_comp_eq (lieAlgebraFunctor k H) (S₀ := CommAlgCat.of k R)
              (S := (values R).obj z.obj) (T := (values R).obj w.obj) x
              (CommAlgCat.hom_ext (AlgHom.ext fun r ↦
                congrArg (r ⊗ₜ[k] ·) (map_one f.hom.toAlgHom)))) }
      lift := by
        show IsNilpotent ((1 : R) ⊗ₜ[k] w.obj.pt - valuesMap R f.hom ((1 : R) ⊗ₜ[k] z.obj.pt))
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← TensorProduct.tmul_sub,
          ← neg_sub, TensorProduct.tmul_neg]
        exact ((isNilpotent_pt f.hom).map
          (Algebra.TensorProduct.includeRight : w.obj.alg →ₐ[k] R ⊗[k] w.obj.alg)).neg }
  map_id z := by
    show LiftedPoint.Hom.mk _ _ = LiftedPoint.Hom.mk _ _
    congr 1
    exact ActedFunctor.QuotientPoint.Hom.ext ((values R).map_id z.obj) rfl
  map_comp {z w v} f g := by
    show LiftedPoint.Hom.mk _ _ = LiftedPoint.Hom.mk _ _
    congr 1
    refine ActedFunctor.QuotientPoint.Hom.ext ((values R).map_comp f.hom g.hom) ?_
    exact ((one_mul _).trans (map_one _)).symm

variable [CharZero k]

attribute [local instance] algebraRatOf

/-- The inverse of the transition point at a vector of square zero is the unit plus the multiple
of the vector by the logarithm of the inverse ratio of the lifts. -/
theorem pointForm_inv_liftTransition {P Q : LiftedPoint k H} (m : P ⟶ Q)
    (hξ : (tangentVector Q.point.point).form * (tangentVector Q.point.point).form = 0) :
    pointForm (((liftTransition m)⁻¹ : Points k H Q.base) : WithConv (H →ₐ[k] Q.base)) =
      1 + logUnipotent ((LiftedPoint.pushLift m * Q.lift⁻¹ : (Q.base : Type u)ˣ) : Q.base) •
        (tangentVector Q.point.point).form := by
  have hv : IsNilpotent
      (((LiftedPoint.pushLift m * Q.lift⁻¹ : (Q.base : Type u)ˣ) : Q.base) - 1) := by
    rw [Units.val_mul, ← Q.lift.mul_inv, ← sub_mul]
    refine (Commute.all _ _).isNilpotent_mul_right ?_
    rw [← neg_sub]
    exact m.lift.neg
  have hlog : -logUnipotent
      ((Q.lift * (LiftedPoint.pushLift m)⁻¹ : (Q.base : Type u)ˣ) : Q.base) =
        logUnipotent ((LiftedPoint.pushLift m * Q.lift⁻¹ : (Q.base : Type u)ˣ) : Q.base) := by
    refine neg_eq_of_add_eq_zero_right ?_
    rw [← logUnipotent_mul (LiftedPoint.isNilpotent_ratio_sub_one m) hv, ← Units.val_mul,
      show Q.lift * (LiftedPoint.pushLift m)⁻¹ * (LiftedPoint.pushLift m * Q.lift⁻¹) = 1 by group,
      Units.val_one, logUnipotent_one]
  rw [← hlog]
  exact pointForm_expUnit_eq_one_add _ hξ (isNilpotent_logUnipotent _).neg

/-- **The universal connection at `a` is `d + a dt/t`.** The maps take the trivialisations to
those moved from the chart. -/
theorem exists_universalConnection_familyObj_hom [Algebra ℚ R]
    (P : ChartConnection H R (puncturedTaut k))
    {φ : Hom (Algebra.ofId k (R ⊗[k] (puncturedTaut k).alg)) (unit k H) P.torsor}
    (hx : (tangentVector x).form * (tangentVector x).form = 0)
    (hφ : IsConnectionForm P.deriv.toLinearMap φ
      (pureForm (LaurentPolynomial.T (-1) : k[T;T⁻¹]) (tangentVector x).form)) :
    ∃ e : ∀ z : (puncturedFinitePoints (k := k)).FullSubcategory,
        Hom (AlgHom.id k (R ⊗[k] z.obj.alg)) (trivial k H (R ⊗[k] z.obj.alg))
          ((P.familyObj isChartPoint_puncturedTaut).torsor z),
      (∀ z, (e z).mapTrivialisation (trivialisation k H (R ⊗[k] z.obj.alg)) =
        (P.torsor.baseChangeHom (valuesMap R (ChartConnection.pointHom
          isChartPoint_puncturedTaut z))).mapTrivialisation φ) ∧
      ∀ {z w} (f : z ⟶ w), ((P.familyObj isChartPoint_puncturedTaut).map f).toAlgHom.comp
          (e z).toAlgHom = (e w).toAlgHom.comp (classifyingTrivialMap k H
            ((universalConnection k H).map ((constantLiftedFunctor x).map f))).toAlgHom := by
  set hτ : IsChartPoint puncturedFinitePoints (puncturedTaut k) := isChartPoint_puncturedTaut
  set a : WithConv (H →ₗ[k] R) := (tangentVector x).form
  let φz : ∀ z : (puncturedFinitePoints (k := k)).FullSubcategory,
      Hom (Algebra.ofId k (R ⊗[k] z.obj.alg)) (unit k H) ((P.familyObj hτ).torsor z) := fun z ↦
    (P.torsor.baseChangeHom (valuesMap R (ChartConnection.pointHom hτ z))).mapTrivialisation φ
  choose e he using fun z ↦ exists_hom_trivial (AlgHom.id k (R ⊗[k] z.obj.alg)) (φz z)
  refine ⟨e, he, fun {z w} f ↦ ?_⟩
  set m := (constantLiftedFunctor x).map f
  -- the element of the group of the morphism
  let t : (w.obj.alg : Type u)ˣ := w.property.2.unit
  let t' : (w.obj.alg : Type u)ˣ :=
    Units.map (f.hom.toAlgHom : z.obj.alg →* w.obj.alg) z.property.2.unit
  let g : Points k H (R ⊗[k] w.obj.alg) := ((universalConnection k H).map m).elem
  let ι : w.obj.alg →ₐ[k] R ⊗[k] w.obj.alg := Algebra.TensorProduct.includeRight
  have hu : IsNilpotent (((t' * t⁻¹ : (w.obj.alg : Type u)ˣ) : w.obj.alg) - 1) := by
    rw [Units.val_mul, ← t.mul_inv, ← sub_mul]
    exact (Commute.all _ _).isNilpotent_mul_right (isNilpotent_pt f.hom)
  have hg : pointForm ((g⁻¹ : Points k H (R ⊗[k] w.obj.alg)) :
      WithConv (H →ₐ[k] R ⊗[k] w.obj.alg)) =
        1 + pureForm (logUnipotent ((t' * t⁻¹ : (w.obj.alg : Type u)ˣ) : w.obj.alg)) a := by
    have hξ : (tangentVector ((constantLiftedFunctor x).obj w).point.point).form =
        pureForm (1 : w.obj.alg) a :=
      WithConv.ofConv_injective (LinearMap.ext fun h ↦ form_tangentVector_map _ x h)
    have hval : Units.map (ι : w.obj.alg →* R ⊗[k] w.obj.alg) (t' * t⁻¹) =
        LiftedPoint.pushLift m * ((constantLiftedFunctor x).obj w).lift⁻¹ :=
      (map_mul _ _ _).trans (congrArg₂ (· * ·) (Units.ext rfl) (map_inv _ _))
    rw [show g = liftTransition m from mul_one _]
    refine (pointForm_inv_liftTransition m
      (by rw [hξ]; exact pureForm_mul_pureForm hx _ _)).trans ?_
    rw [hξ, ← tmul_smul_pureForm_one
      (logUnipotent ((t' * t⁻¹ : (w.obj.alg : Type u)ˣ) : w.obj.alg)) a]
    refine congrArg (fun c : R ⊗[k] w.obj.alg ↦ 1 + c • pureForm (1 : w.obj.alg) a) ?_
    rw [← hval]
    refine Eq.trans ?_ (map_logUnipotent ι hu).symm
    congr 1
    exact Subsingleton.elim _ _
  have key := familyObj_map_mapTrivialisation_log P hx hφ f (t := t) (t' := t') rfl rfl hg
  refine congrArg AffineTorsor.Hom.toAlgHom (Eq.symm (hom_trivial_ext
    (e := (e w).comp (classifyingTrivialMap k H ((universalConnection k H).map m))
      (χ := valuesMap R f.hom) fun _ ↦ rfl)
    (e' := ((P.familyObj hτ).map f).comp (e z) (χ := valuesMap R f.hom) fun _ ↦ rfl) ?_))
  have hl : ((e w).comp (classifyingTrivialMap k H ((universalConnection k H).map m))
      (χ := valuesMap R f.hom) fun _ ↦ rfl).mapTrivialisation
        (trivialisation k H (R ⊗[k] z.obj.alg)) = translateLeft g⁻¹ (φz w) := by
    refine Eq.trans (AffineTorsor.Hom.ext (AlgHom.comp_assoc _ _ _) :
      _ = (e w).mapTrivialisation ((classifyingTrivialMap k H
        ((universalConnection k H).map m)).mapTrivialisation
          (trivialisation k H (R ⊗[k] z.obj.alg)))) ?_
    refine (congrArg (e w).mapTrivialisation
      (classifyingTrivialMap_spec k H ((universalConnection k H).map m))).trans ?_
    refine (AffineTorsor.Hom.mapTrivialisation_translateLeft _ _ _).trans ?_
    exact congrArg₂ translateLeft (Units.ext rfl) (he w)
  have hr : (((P.familyObj hτ).map f).comp (e z)
      (χ := valuesMap R f.hom) fun _ ↦ rfl).mapTrivialisation
        (trivialisation k H (R ⊗[k] z.obj.alg)) = translateLeft g⁻¹ (φz w) := by
    refine Eq.trans (AffineTorsor.Hom.ext (AlgHom.comp_assoc _ _ _) :
      _ = ((P.familyObj hτ).map f).mapTrivialisation ((e z).mapTrivialisation
          (trivialisation k H (R ⊗[k] z.obj.alg)))) ?_
    rw [he z]
    exact key
  exact hl.trans hr.symm

end LanglandsStatement.ProjectiveLine

end
