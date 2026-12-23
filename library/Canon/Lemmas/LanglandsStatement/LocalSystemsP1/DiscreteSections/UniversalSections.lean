/-
The sections of the universal connection at small vectors.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.LineConstants
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.UniversalFamily

/-!
# The sections of the universal connection

Let `f : A → T` have a kernel of square zero. The points of `[g/G]` over `A` whose vector is killed
by `f`, pushed to the values in `A` of the points of the punctured line with the coordinate as
lift, give by the universal connection a family of sections of the torsors. It is fully faithful:
maps between the sections at two vectors are the constants intertwining them.

## Main definitions

* `LanglandsStatement.ProjectiveLine.SmallVectors`: the points with vectors killed by `f`.
* `LanglandsStatement.ProjectiveLine.universalTorsors`: the torsors of their pushes.

## Main results

* `LanglandsStatement.ProjectiveLine.full_curried_universal`,
  `LanglandsStatement.ProjectiveLine.faithful_curried_universal`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open DerivedGeometry.ClassicalPrestack HopfAlgebra HopfAlgebra.AffineTorsor InfinityCat
open DerivedGeometry.TorsorValues WithConv IsNilpotent Bialgebra
open scoped TensorProduct

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k} (e : Ψ ≅ CommAlgCat.nilradicalReduction k)
  {A : CommAlgCat.{u} k} {T : Type u} [CommRing T] [Algebra k T] (f : A →ₐ[k] T)

attribute [local instance] algebraRatOf

/-- The form of the vector of a point over `A`. -/
abbrev vectorForm (a : ActedFunctor.PointsOver (adjointActedFunctor k H) A) :
    WithConv (H →ₗ[k] A) :=
  (tangentVector (R := A) a.point).form

variable (H) in
/-- The points whose vector is killed by `f`. -/
abbrev SmallVectors : Type (u + 1) :=
  ObjectProperty.FullSubcategory
    (fun a : ActedFunctor.PointsOver (adjointActedFunctor k H) A ↦
      AlgHom.convMap H f (vectorForm a) = 0)

variable (H) in
/-- The small vectors among the points over `A`. -/
abbrev smallVectorsIncl : SmallVectors H f ⥤ ActedFunctor.PointsOver (adjointActedFunctor k H) A :=
  ObjectProperty.ι _

/-- The coordinate of a point of the punctured line, as a unit of the value. -/
abbrev coordinateUnit (z : (puncturedFinitePoints (k := k)).FullSubcategory) :
    (A ⊗[k] z.obj.alg)ˣ :=
  Units.map ((Algebra.TensorProduct.includeRight : z.obj.alg →ₐ[k] A ⊗[k] z.obj.alg) :
    z.obj.alg →* A ⊗[k] z.obj.alg) z.property.2.unit

/-- The pushed points, lifted by the coordinate. -/
def pushedLifted : (puncturedFinitePoints (k := k)).FullSubcategory ×
    ActedFunctor.PointsOver (adjointActedFunctor k H) A ⥤ LiftedPoint k H where
  obj p := ⟨(ActedFunctor.PointsOver.push (adjointActedFunctor k H)
    (chartArrow (isReducedCoordinate_overlap k) e A)).obj p, coordinateUnit p.1⟩
  map {p q} g :=
    { point := (ActedFunctor.PointsOver.push (adjointActedFunctor k H)
        (chartArrow (isReducedCoordinate_overlap k) e A)).map g
      lift := by
        show IsNilpotent ((1 : A) ⊗ₜ[k] q.1.obj.pt -
          valuesMap A g.1.hom ((1 : A) ⊗ₜ[k] p.1.obj.pt))
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← TensorProduct.tmul_sub,
          ← neg_sub, TensorProduct.tmul_neg]
        exact ((isNilpotent_pt g.1.hom).map
          (Algebra.TensorProduct.includeRight : q.1.obj.alg →ₐ[k] A ⊗[k] q.1.obj.alg)).neg }
  map_id p := by
    show LiftedPoint.Hom.mk _ _ = LiftedPoint.Hom.mk _ _
    congr 1
    exact CategoryTheory.Functor.map_id _ p
  map_comp {p q r} g g' := by
    show LiftedPoint.Hom.mk _ _ = LiftedPoint.Hom.mk _ _
    congr 1
    exact CategoryTheory.Functor.map_comp _ g g'

/-- **The torsors of the universal connection at the pushed small vectors.** -/
abbrev universalTorsors : (puncturedFinitePoints (k := k)).FullSubcategory × SmallVectors H f ⥤
    LocallyTrivialTorsor k H :=
  (𝟭 _).prod (smallVectorsIncl H f) ⋙ pushedLifted e ⋙ universalConnection k H ⋙
    torsorClassifyingFunctor k H

/-- They lie over the values. -/
theorem universalTorsors_forget :
    universalTorsors (H := H) e f ⋙ LocallyTrivialTorsor.forget k H =
      CategoryTheory.Prod.fst _ _ ⋙ chartValues (isReducedCoordinate_overlap k) e A :=
  rfl

/-- Along a map of points they are the families of their vectors. -/
theorem universalTorsors_map_toAlgHom (a : SmallVectors H f)
    {z w : (puncturedFinitePoints (k := k)).FullSubcategory} (g : z ⟶ w) :
    ((universalTorsors e f).map ((g, 𝟙 a) : (z, a) ⟶ (w, a))).map.toAlgHom =
      ((universalFamily a.obj.point).map g).toAlgHom := by
  have h : (pushedLifted (H := H) e).map ((g, 𝟙 a.obj) : (z, a.obj) ⟶ (w, a.obj)) =
      (constantLiftedFunctor a.obj.point).map g := by
    show LiftedPoint.Hom.mk _ _ = LiftedPoint.Hom.mk _ _
    congr 1
  exact congrArg (fun m : (constantLiftedFunctor a.obj.point).obj z ⟶
      (constantLiftedFunctor a.obj.point).obj w ↦
        ((torsorClassifyingFunctor k H).map ((universalConnection k H).map m)).map.toAlgHom) h

/-- **A map of the sections as a map of families.** -/
def universalHom {a b : AsSmall.{u + 1} (SmallVectors H f)}
    (g : (curried (universalTorsors_forget (H := H) e f)).obj a ⟶
      (curried (universalTorsors_forget (H := H) e f)).obj b) :
    universalFamily (downSmall.{u}.obj a).obj.point ⟶
      universalFamily (downSmall.{u}.obj b).obj.point where
  app z :=
    { toAlgHom := (downSmall.{u}.map (g.app.app (upSmall.{u}.obj z))).map.toAlgHom
      isEquivariant := (downSmall.{u}.map (g.app.app (upSmall.{u}.obj z))).map.isEquivariant
      map_algebraMap x := by
        refine ((downSmall.{u}.map (g.app.app (upSmall.{u}.obj z))).map.map_algebraMap x).trans ?_
        refine (congrArg (algebraMap (A ⊗[k] z.obj.alg)
          ((universalFamily (downSmall.{u}.obj b).obj.point).torsor z).A) ?_ :)
        exact DFunLike.congr_fun
          (congrArg CommAlgCat.Hom.hom (congrArg downSmall.{u}.map (g.w (upSmall.{u}.obj z)))) x }
  naturality {z w} h := by
    refine ((congrArg (fun t ↦ AlgHom.comp t _)
      (universalTorsors_map_toAlgHom e f (downSmall.{u}.obj b) h)).symm.trans ?_).trans
        (congrArg (fun t ↦ AlgHom.comp _ t)
          (universalTorsors_map_toAlgHom e f (downSmall.{u}.obj a) h))
    exact congrArg (fun m : ((universalTorsors (H := H) e f).obj (z, downSmall.{u}.obj a)) ⟶
        (universalTorsors (H := H) e f).obj (w, downSmall.{u}.obj b) ↦ m.map.toAlgHom)
      (congrArg downSmall.{u}.map (g.app.naturality (upSmall.{u}.map h))).symm

/-- A map of sections is determined by its map of families. -/
theorem universalHom_injective {a b : AsSmall.{u + 1} (SmallVectors H f)} :
    Function.Injective (universalHom (H := H) (a := a) (b := b) e f) := fun g g' h ↦
  SectionCat.Hom.ext <| NatTrans.ext <| funext fun x ↦ ULift.ext _ _ <|
    LocallyTrivialTorsor.Hom.ext
      ((congrArg downSmall.{u}.map (g.w x)).trans (congrArg downSmall.{u}.map (g'.w x)).symm)
      (congrArg (fun α : universalFamily (downSmall.{u}.obj a).obj.point ⟶
          universalFamily (downSmall.{u}.obj b).obj.point ↦
        (α.app (downSmall.{u}.obj x)).toAlgHom) h)

/-- At equal lifts the universal connection is the element. -/
theorem elem_universalConnection_of_lift_eq {P Q : LiftedPoint k H} (m : P ⟶ Q)
    (h : LiftedPoint.pushLift m = Q.lift) :
    ((universalConnection k H).map m).elem = LiftedPoint.elem m := by
  refine mul_eq_right.2 (Units.ext ?_)
  have h' : (Q.lift * (LiftedPoint.pushLift m)⁻¹ : (Q.base : Type u)ˣ) = 1 := by
    rw [h, mul_inv_cancel]
  rw [val_liftTransition]
  simp only [h', Units.val_one, logUnipotent_one, formalExp_zero]
  rfl

/-- **The map of an element acts by its image.** -/
theorem universalHom_map_mapTrivialisation {a b : AsSmall.{u + 1} (SmallVectors H f)}
    (m : a ⟶ b) (z : (puncturedFinitePoints (k := k)).FullSubcategory) :
    ((universalHom e f ((curried (universalTorsors_forget (H := H) e f)).map m)).app
        z).mapTrivialisation (trivialisation k H (A ⊗[k] z.obj.alg)) =
      translateLeft (HopfAlgebra.pointsMap k H Algebra.TensorProduct.includeLeft
          ((downSmall.{u}.map m).hom.elem : Points k H A)⁻¹)
        (trivialisation k H (A ⊗[k] z.obj.alg)) := by
  let n := (pushedLifted (H := H) e).map
    ((𝟙 z, (downSmall.{u}.map m).hom) :
      (z, (downSmall.{u}.obj a).obj) ⟶ (z, (downSmall.{u}.obj b).obj))
  refine AffineTorsor.Hom.ext ?_
  refine (congrArg AffineTorsor.Hom.toAlgHom
    (classifyingTrivialMap_spec k H ((universalConnection k H).map n))).trans ?_
  refine congrArg AffineTorsor.Hom.toAlgHom (congrArg (fun g ↦ translateLeft g _) ?_)
  have h : LiftedPoint.pushLift n = coordinateUnit z := Units.ext (by
    show valuesMap A (𝟙 z : z ⟶ z).hom ((coordinateUnit z : (A ⊗[k] z.obj.alg)ˣ) : _) = _
    exact ChartConnection.valuesMap_id z.obj _)
  rw [elem_universalConnection_of_lift_eq n h]
  exact (map_inv _ _).symm

/-- The same with the inverse of the element named. -/
theorem universalHom_map_eq {a b : AsSmall.{u + 1} (SmallVectors H f)} (m : a ⟶ b)
    (z : (puncturedFinitePoints (k := k)).FullSubcategory) (x : Points k H A)
    (hx : ((downSmall.{u}.map m).hom.elem : Points k H A)⁻¹ = x) :
    ((universalHom e f ((curried (universalTorsors_forget (H := H) e f)).map m)).app
        z).mapTrivialisation (trivialisation k H (A ⊗[k] z.obj.alg)) =
      translateLeft (HopfAlgebra.pointsMap k H Algebra.TensorProduct.includeLeft x)
        (trivialisation k H (A ⊗[k] z.obj.alg)) := by
  subst hx
  exact universalHom_map_mapTrivialisation e f m z

omit [CharZero k] in
/-- Conjugation of vectors, as the intertwining of forms. -/
theorem conjugateByConstant_eq_iff (g : Points k H A) (x y : (pointReduction k H A).ker) :
    conjugateByConstant k H A g x = y ↔
      (tangentVector x).form * pointForm ((g⁻¹ : Points k H A) : WithConv (H →ₐ[k] A)) =
        pointForm ((g⁻¹ : Points k H A) : WithConv (H →ₐ[k] A)) * (tangentVector y).form := by
  have hu : pointForm ((g⁻¹ : Points k H A) : WithConv (H →ₐ[k] A)) *
      pointForm (g : WithConv (H →ₐ[k] A)) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hu' : pointForm (g : WithConv (H →ₐ[k] A)) *
      pointForm ((g⁻¹ : Points k H A) : WithConv (H →ₐ[k] A)) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  constructor
  · intro h
    rw [← h, form_tangentVector_act, ← mul_assoc, ← mul_assoc, hu, one_mul]
  · intro h
    refine Subtype.ext (Units.ext (WithConv.ofConv_injective (AlgHom.toLinearMap_injective
      (toConv_injective ?_))))
    show pointForm (((conjugateByConstant k H A g x).1 : Points k H (DualNumber A)) :
        WithConv (H →ₐ[k] DualNumber A)) =
      pointForm ((y.1 : Points k H (DualNumber A)) : WithConv (H →ₐ[k] DualNumber A))
    rw [pointForm_eq, pointForm_eq, form_tangentVector_act, mul_assoc, h, ← mul_assoc, hu', one_mul]

variable {f}

/-- **Maps of sections at small vectors are constants.** -/
theorem full_curried_universal (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0) :
    (curried (universalTorsors_forget (H := H) e f)).Full where
  map_surjective {a b} g := by
    let a' := downSmall.{u}.obj a
    let b' := downSmall.{u}.obj b
    let α : universalFamily a'.obj.point ⟶ universalFamily b'.obj.point := universalHom e f g
    have ha : AlgHom.convMap H f (tangentVector a'.obj.point).form = 0 := a'.property
    have hb : AlgHom.convMap H f (tangentVector b'.obj.point).form = 0 := b'.property
    have ha' := isConnectionForm_universalFamily a'.obj.point (convMul_eq_zero hf ha ha)
    have hb' := isConnectionForm_universalFamily b'.obj.point (convMul_eq_zero hf hb hb)
    obtain ⟨g₀, ⟨hg₀, hint⟩, -⟩ := TorsorFamily.existsUnique_constant_of_hom_punctured
      (f := f) (S := universalFamily a'.obj.point) (S' := universalFamily b'.obj.point)
      (φ := trivialisation k H (A ⊗[k] (puncturedTaut k).alg))
      (ψ := trivialisation k H (A ⊗[k] (puncturedTaut k).alg))
      (a := (tangentVector a'.obj.point).form) (a' := (tangentVector b'.obj.point).form)
      hf ha hb ha' hb' α
    let m : a' ⟶ b' := ObjectProperty.homMk ⟨(g₀⁻¹ : Points k H A),
      (conjugateByConstant_eq_iff (g₀⁻¹ : Points k H A) a'.obj.point b'.obj.point).2
        (by rw [inv_inv]; exact hint)⟩
    let β : universalFamily a'.obj.point ⟶ universalFamily b'.obj.point :=
      universalHom e f ((curried (universalTorsors_forget (H := H) e f)).map (upSmall.{u}.map m))
    refine ⟨upSmall.{u}.map m, universalHom_injective e f (?_ : β = α)⟩
    have hβ := universalHom_map_eq e f (upSmall.{u}.map m)
      (TorsorFamily.chartPt isChartPoint_puncturedTaut) g₀ (inv_inv g₀)
    have hu := TorsorFamily.existsUnique_hom_punctured_of_constant
      (f := f) (S := universalFamily a'.obj.point) (S' := universalFamily b'.obj.point)
      (φ := trivialisation k H (A ⊗[k] (puncturedTaut k).alg))
      (ψ := trivialisation k H (A ⊗[k] (puncturedTaut k).alg))
      (a := (tangentVector a'.obj.point).form) (a' := (tangentVector b'.obj.point).form)
      hf ha hb ha' hb' g₀ hint
    exact hu.unique hβ hg₀

/-- **Distinct elements act differently.** -/
theorem faithful_curried_universal : (curried (universalTorsors_forget (H := H) e f)).Faithful where
  map_injective {a b m m'} h := by
    have h₁ := universalHom_map_mapTrivialisation e f m
      (TorsorFamily.chartPt isChartPoint_puncturedTaut)
    have h₂ := universalHom_map_mapTrivialisation e f m'
      (TorsorFamily.chartPt isChartPoint_puncturedTaut)
    have h₃ := h₁.symm.trans ((congrArg (fun g ↦ ((universalHom e f g).app
      (TorsorFamily.chartPt isChartPoint_puncturedTaut)).mapTrivialisation
        (trivialisation k H (A ⊗[k] (puncturedTaut k).alg))) h).trans h₂)
    exact ULift.ext _ _ (ObjectProperty.hom_ext _ (ActedFunctor.PointsOver.hom_ext (inv_injective
      (pointsMap_includeLeft_injective (evalAtOne k)
        ((existsUnique_translateLeft_eq _ _).unique h₃ rfl)))))

end LanglandsStatement.ProjectiveLine

end
