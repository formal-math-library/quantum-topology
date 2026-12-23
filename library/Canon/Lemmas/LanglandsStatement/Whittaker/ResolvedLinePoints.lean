import Canon.DerivedGeometry.AffineLinePrestack
import Canon.DerivedGeometry.ClassicalDeRham
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConnectionSections
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.RanContractible.ResolutionPiZero
import Canon.Lemmas.InfinityCat.NerveElementsComposite

/-!
# The dg points of the de Rham prestack of the line on the resolutions

A dg point of the de Rham prestack of the line over the resolution of an algebra of finite type
is an element of the reduced quotient of that algebra.  A choice of lifts makes these elements
points of finite type of the line, and sends their maps to maps of points: the lifts move by
nilpotents.  The resolutions of the algebras of the points are those of the algebras.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.resolvedClasses k`: the elements, as a functor.
* `DerivedGeometry.DeRhamLine.resolvedToFinitePoints k`: the points given by the lifts, with
  `DerivedGeometry.DeRhamLine.resolvedToFinitePoints_map`.
* `DerivedGeometry.DeRhamLine.exists_hom_resolvedPoints`: dg points over the resolutions are
  chains of these elements.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory

namespace DerivedGeometry.DeRhamLine

variable (k : Type u) [Field k] [CharZero k]

/-- The elements of the reduced quotients of `π₀` of the resolutions. -/
abbrev resolvedClasses : RanContractible.Algebras k ⥤ Type u :=
  (RanContractible.resolution k ⋙ RanContractible.semifreePiZero k ⋙
    CommAlgCat.nilradicalReduction k) ⋙ forget (CommAlgCat.{u} k)

variable {k} in
omit [CharZero k] in
/-- An element of a reduced quotient comes from every algebra isomorphic to the algebra. -/
theorem exists_lift_reduction {P A : CommAlgCat.{u} k} (i : P ≅ A)
    (x : (CommAlgCat.nilradicalReduction k).obj P) :
    ∃ a : A, ((CommAlgCat.toReduction k).app P).hom (i.inv.hom a) = x := by
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (I := nilradical P) x
  refine ⟨i.hom.hom c, (congrArg ((CommAlgCat.toReduction k).app P).hom ?_).trans hc⟩
  exact congr($(i.hom_inv_id).hom c)

variable {k} in
omit [CharZero k] in
/-- Lifts of corresponding elements of reduced quotients differ by nilpotents. -/
theorem isNilpotent_sub_of_reduction_eq {P A P' A' : CommAlgCat.{u} k} (i : P ≅ A) (i' : P' ≅ A')
    (φ : P ⟶ P') (f : A ⟶ A') (w : i.inv ≫ φ = f ≫ i'.inv) (a : A) (a' : A')
    (h : ((CommAlgCat.nilradicalReduction k).map φ).hom
        (((CommAlgCat.toReduction k).app P).hom (i.inv.hom a)) =
      ((CommAlgCat.toReduction k).app P').hom (i'.inv.hom a')) :
    IsNilpotent (f.hom a - a') := by
  have e : φ.hom (i.inv.hom a) = i'.inv.hom (f.hom a) := congr($(w).hom a)
  have h' : Ideal.Quotient.mk (nilradical P') (φ.hom (i.inv.hom a)) =
      Ideal.Quotient.mk (nilradical P') (i'.inv.hom a') := h
  rw [e] at h'
  have hn := mem_nilradical.1 (Ideal.Quotient.eq.1 h')
  rw [← map_sub] at hn
  have hc := hn.map i'.hom.hom
  rwa [show i'.hom.hom (i'.inv.hom (f.hom a - a')) = f.hom a - a' from
    congr($(i'.inv_hom_id).hom (f.hom a - a'))] at hc

/-- A lift of an element of the reduced quotient to the algebra. -/
def resolvedLift (x : (resolvedClasses k).Elements) : x.1.obj :=
  (exists_lift_reduction ((RanContractible.resolutionPiZeroIso k).app x.1) x.2).choose

/-- The class of the lift is the element. -/
theorem toReduction_resolvedLift (x : (resolvedClasses k).Elements) :
    ((CommAlgCat.toReduction k).app _).hom
      (((RanContractible.resolutionPiZeroIso k).app x.1).inv.hom (resolvedLift k x)) = x.2 :=
  (exists_lift_reduction ((RanContractible.resolutionPiZeroIso k).app x.1) x.2).choose_spec

/-- Maps of elements move the lifts by nilpotents. -/
theorem isNilpotent_map_resolvedLift_sub {x y : (resolvedClasses k).Elements} (f : x ⟶ y) :
    IsNilpotent (f.val.hom.hom (resolvedLift k x) - resolvedLift k y) :=
  isNilpotent_sub_of_reduction_eq ((RanContractible.resolutionPiZeroIso k).app x.1)
    ((RanContractible.resolutionPiZeroIso k).app y.1) _ _
    ((RanContractible.resolutionPiZeroIso k).inv.naturality f.val).symm _ _
    ((congrArg _ (toReduction_resolvedLift k x)).trans
      (f.2.trans (toReduction_resolvedLift k y).symm))

/-- The points of finite type given by the lifts. -/
def resolvedToFinitePoints : (resolvedClasses k).Elements ⥤ (finitePoints k).FullSubcategory where
  obj x := ⟨⟨x.1.obj, resolvedLift k x⟩, x.1.property⟩
  map {x y} f := ObjectProperty.homMk ⟨f.val.hom.hom, by
    rw [LinePoint.coord_alg (⟨x.1.obj, resolvedLift k x⟩ : LinePoint k),
      LinePoint.coord_alg (⟨y.1.obj, resolvedLift k y⟩ : LinePoint k)]
    exact isNilpotent_map_resolvedLift_sub k f⟩
  map_id _ := ObjectProperty.hom_ext _ (LinePoint.hom_ext rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (LinePoint.hom_ext rfl)

/-- The algebras of the points given by the lifts have the resolutions of the algebras. -/
theorem resolvedToFinitePoints_map :
    nerveMap (resolvedToFinitePoints k) ≫ finitePointsMap k =
      nerveMap (CategoryOfElements.π (resolvedClasses k)) ≫ RanContractible.resolutionPoints k := by
  have h : resolvedToFinitePoints k ⋙ (finitePoints k).ι ⋙ pointsModel k ⋙
      algebraConstantForms k =
        CategoryOfElements.π (resolvedClasses k) ⋙ RanContractible.resolution k := by
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq ?_
    exact rfl
  exact congrArg (fun F => nerveMap F ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj) h

/-- Two squares and a factorisation on the resolutions give a square. -/
theorem comp_eq_comp_of_squares {C : Type*} [Category C] {T Y P N A D R : C} (x : T ⟶ Y) (b : T ⟶ R)
    {i : Y ⟶ P} {alg : Y ⟶ D} {q : P ⟶ A} {t : D ⟶ A} (wi : i ≫ q = alg ≫ t)
    {E : C} {j : P ⟶ E} {p : E ⟶ N} {r : A ⟶ N} (wj : j ≫ p = q ≫ r)
    {res : R ⟶ D} (h : x ≫ alg = b ≫ res) {Φ : R ⟶ N} (hΦ : res ≫ t ≫ r = Φ) :
    (x ≫ i ≫ j) ≫ p = b ≫ Φ := by
  rw [Category.assoc, Category.assoc, wj, reassoc_of% wi, reassoc_of% h, hΦ]

/-- **The dg points over the resolutions.**  A family of dg points of the de Rham prestack of the
line over resolutions is a chain of elements of reduced quotients, and so of points of the line. -/
theorem exists_hom_resolvedPoints {T : SSet.{u + 1}}
    (x : T ⟶ (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}))
    (b : T ⟶ nerve (RanContractible.Algebras k))
    (h : x ≫ Prestack.dgPoints.algebra _ = b ≫ RanContractible.resolutionPoints k) :
    ∃ c : T ⟶ nerve (resolvedClasses k).Elements,
      c ≫ nerveMap (CategoryOfElements.π (resolvedClasses k)) = b ∧
      c ≫ nerveMap (Functor.Elements.precomp (RanContractible.resolution.{u} k ⋙
          RanContractible.semifreePiZero k ⋙ CommAlgCat.nilradicalReduction k)
          (forget (CommAlgCat.{u} k))) =
        x ≫ ((Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham).ι ≫ fst _ _) ≫
          (fibreProduct (ClassicalPrestack.affineLine k).pointsProjection
            (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ := by
  obtain ⟨c, h₁, h₂⟩ := InfinityCat.exists_hom_nerve_elements_comp.{u, u + 1, u}
    (RanContractible.resolution k ⋙ RanContractible.semifreePiZero k ⋙
      CommAlgCat.nilradicalReduction k) (forget (CommAlgCat.{u} k))
    (x ≫ ((Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham).ι ≫ fst _ _) ≫
      (fibreProduct (ClassicalPrestack.affineLine k).pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _) b
    (comp_eq_comp_of_squares x b
      (Prestack.isPullback_dgPoints (ClassicalPrestack.affineLine k).deRham).w
      (isPullback_fibreProduct (ClassicalPrestack.affineLine k).pointsProjection
        (animatedAlgebras.reducedPiZero k)).w h
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap (CommAlgCat.nilradicalReduction k))
        ((Category.assoc _ _ _).trans (RanContractible.resolutionPoints_piZero k)))))
  exact ⟨c, h₂, h₁⟩

end DerivedGeometry.DeRhamLine
