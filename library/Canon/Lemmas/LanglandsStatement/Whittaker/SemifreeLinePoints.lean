import Canon.Lemmas.DerivedGeometry.FibreProductRange
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.ReducedPoints.ResolutionClasses
import Canon.Lemmas.InfinityCat.NerveElementsComposite
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration
import Canon.Lemmas.LanglandsStatement.Whittaker.ReducedClass

/-!
# Semifree algebras with an element of the reduced classes, as dg points of the line

A semifree algebra with an element of the reduced quotient of its components is a dg point of the
de Rham prestack of the line, functorially; all dg points and all maps of dg points arise so.

## Main definitions and results

* `DerivedGeometry.semifreeClasses k`, `DerivedGeometry.linePoints k`;
* `DerivedGeometry.exists_linePoints_vertex`, `DerivedGeometry.exists_linePoints_edge`;
* `DerivedGeometry.reducedClass_linePoints`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- Pairs of maps with equal animated algebras land in the dg points. -/
theorem range_lift_le_dgPoints (Y : Prestack k) {T : SSet.{u + 1}} (a : T ⟶ Y.points)
    (b : T ⟶ DGAlgebra k) (w : a ≫ Y.proj = b ≫ toAnimated k) :
    Subcomplex.range (lift a b) ≤ Prestack.dgPoints Y := by
  rintro d _ ⟨x, rfl⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app w d) x

/-- The reduced quotients of the components of semifree algebras. -/
abbrev reducedSemifreePiZero : (semifreeAlgebras k).Obj ⥤ CommAlgCat.{u} k :=
  RanContractible.semifreePiZero k ⋙ CommAlgCat.nilradicalReduction k

/-- Their elements. -/
abbrev semifreeClasses : (semifreeAlgebras k).Obj ⥤ Type u :=
  reducedSemifreePiZero k ⋙ forget (CommAlgCat.{u} k)

/-- On the nerve of semifree algebras the reduced quotient of the components is the nerve of the
functor. -/
theorem ofNerve_reducedPiZero :
    CoherentNerve.ofNerve (semifreeAlgebras k).Obj ≫ toAnimated k ≫
        animatedAlgebras.reducedPiZero k = nerveMap (reducedSemifreePiZero k) := by
  refine Eq.trans ?_ (congrArg (· ≫ nerveMap (CommAlgCat.nilradicalReduction k))
    (RanContractible.ofNerve_piZero k))
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- The chains of elements lie over the animated algebras. -/
theorem linePoints_condition :
    nerveMap (Functor.Elements.precomp (reducedSemifreePiZero k) (forget (CommAlgCat.{u} k))) ≫
        (ClassicalPrestack.affineLine k).pointsProjection =
      (nerveMap (CategoryOfElements.π (semifreeClasses k)) ≫
        CoherentNerve.ofNerve (semifreeAlgebras k).Obj ≫ toAnimated k) ≫
          animatedAlgebras.reducedPiZero k := by
  refine Eq.symm (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans ?_)
  exact (congrArg (_ ≫ ·) (ofNerve_reducedPiZero k)).trans rfl

/-- The chains of semifree algebras with classes, as points of the de Rham prestack. -/
def linePointsPoints :
    nerve (semifreeClasses k).Elements ⟶ (ClassicalPrestack.affineLine k).deRham.points :=
  Subcomplex.lift _ (range_lift_le_fibreProduct _ _ (linePoints_condition k))

/-- Semifree algebras with a class, as dg points of the de Rham prestack of the line. -/
def linePoints : nerve (semifreeClasses k).Elements ⟶
    (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) :=
  Subcomplex.lift _ (range_lift_le_dgPoints k _ (linePointsPoints k)
    (nerveMap (CategoryOfElements.π (semifreeClasses k)) ≫
      CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
    ((Subcomplex.lift_ι_assoc _ _ _).trans ((lift_snd _ _).trans (Category.assoc _ _ _).symm)))

/-- The algebras of the dg points are the semifree algebras. -/
theorem linePoints_algebra : linePoints k ≫ Prestack.dgPoints.algebra _ =
    nerveMap (CategoryOfElements.π (semifreeClasses k)) ≫
      CoherentNerve.ofNerve (semifreeAlgebras k).Obj :=
  (Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)

/-- The chains of elements of the dg points are those of the classes. -/
theorem linePoints_classes : linePoints k ≫ ((Prestack.dgPoints _).ι ≫ fst _ _) ≫
      (fibreProduct (ClassicalPrestack.affineLine k).pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ =
    nerveMap (Functor.Elements.precomp (reducedSemifreePiZero k) (forget (CommAlgCat.{u} k))) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _))).trans
      ((Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _)))

variable {k}

/-- A family of dg points is known from its algebras and its elements. -/
theorem dgPoints_line_hom_ext {T : SSet.{u + 1}}
    {f g : T ⟶ (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1})}
    (h₁ : f ≫ Prestack.dgPoints.algebra _ = g ≫ Prestack.dgPoints.algebra _)
    (h₂ : f ≫ ((Prestack.dgPoints _).ι ≫ fst _ _) ≫
        (fibreProduct (ClassicalPrestack.affineLine k).pointsProjection
          (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ =
      g ≫ ((Prestack.dgPoints _).ι ≫ fst _ _) ≫
        (fibreProduct (ClassicalPrestack.affineLine k).pointsProjection
          (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _) : f = g := by
  refine (Prestack.isPullback_dgPoints _).hom_ext ?_ h₁
  refine (isPullback_fibreProduct _ _).hom_ext ?_ ?_
  · simp only [Category.assoc] at h₂ ⊢
    exact h₂
  · have w := (Prestack.isPullback_dgPoints (ClassicalPrestack.affineLine k).deRham).w
    exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) w).trans
      (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toAnimated k) h₁).trans
        (Category.assoc _ _ _))).trans
          ((congrArg (g ≫ ·) w).symm.trans (Category.assoc _ _ _).symm)))

/-- **Every family of dg points over semifree algebras is one of classes.** -/
theorem exists_hom_linePoints {T : SSet.{u + 1}}
    (x : T ⟶ (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}))
    (b : T ⟶ nerve (semifreeAlgebras k).Obj)
    (h : x ≫ Prestack.dgPoints.algebra _ = b ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj) :
    ∃ c : T ⟶ nerve (semifreeClasses k).Elements,
      c ≫ linePoints k = x ∧ c ≫ nerveMap (CategoryOfElements.π (semifreeClasses k)) = b := by
  obtain ⟨c, h₁, h₂⟩ := InfinityCat.exists_hom_nerve_elements_comp.{u, u + 1, u}
    (reducedSemifreePiZero k) (forget (CommAlgCat.{u} k))
    (x ≫ ((Prestack.dgPoints _).ι ≫ fst _ _) ≫
      (fibreProduct (ClassicalPrestack.affineLine k).pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _) b (by
      have w := (isPullback_fibreProduct (ClassicalPrestack.affineLine k).pointsProjection
        (animatedAlgebras.reducedPiZero k)).w
      have w' := (Prestack.isPullback_dgPoints (ClassicalPrestack.affineLine k).deRham).w
      refine ((Category.assoc _ _ _).trans (congrArg (x ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) w).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) w').trans (Category.assoc _ _ _))))))).trans ?_
      refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
        (Category.assoc _ _ _))).trans ?_
      exact congrArg (b ≫ ·) (ofNerve_reducedPiZero k))
  refine ⟨c, dgPoints_line_hom_ext ?_ ?_, h₂⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (linePoints_algebra k)).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂)).trans h.symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (linePoints_classes k)).trans h₁)

/-- Every dg point is given by a semifree algebra with a class. -/
theorem exists_linePoints_vertex
    (y : (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ p : (semifreeClasses k).Elements, (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p) = y := by
  let X : (semifreeAlgebras k).Obj := simplexAlgebra y.1.2 0
  obtain ⟨c, hc, -⟩ := exists_hom_linePoints (yonedaEquiv.symm y)
    (yonedaEquiv.symm (nerveEquiv.symm X)) (yonedaEquiv.injective (by
      refine ((SSet.yonedaEquiv_comp _ _).trans ?_).trans (SSet.yonedaEquiv_comp _ _).symm
      refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans
        (Eq.trans ?_ (congrArg _ (Equiv.apply_symm_apply _ _).symm))
      exact CoherentNerve.eq_ofNerve_zero _))
  refine ⟨nerveEquiv (yonedaEquiv c), ?_⟩
  exact (congrArg _ (Equiv.symm_apply_apply _ _)).trans ((SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg _ hc).trans (Equiv.apply_symm_apply _ _)))

/-- Every map of dg points is given by a map of semifree algebras keeping the classes. -/
theorem exists_linePoints_edge
    (ε : (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋1⦌) :
    ∃ (p q : (semifreeClasses k).Elements) (f : p ⟶ q),
      (linePoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        ε := by
  obtain ⟨X, Y, g, hg⟩ : ∃ (X Y : (semifreeAlgebras k).Obj) (g : X ⟶ Y),
      ε.1.2 = (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ g) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ _⟩
  obtain ⟨c, hc, -⟩ := exists_hom_linePoints (yonedaEquiv.symm ε)
    (yonedaEquiv.symm (show (nerve (semifreeAlgebras k).Obj) _⦋1⦌ from ComposableArrows.mk₁ g))
    (yonedaEquiv.injective (by
      refine ((SSet.yonedaEquiv_comp _ _).trans ?_).trans (SSet.yonedaEquiv_comp _ _).symm
      refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans
        (Eq.trans ?_ (congrArg _ (Equiv.apply_symm_apply _ _).symm))
      exact hg))
  let s : ComposableArrows (semifreeClasses k).Elements 1 := yonedaEquiv c
  refine ⟨_, _, s.hom, ?_⟩
  have e : ComposableArrows.mk₁ s.hom = s :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [e]
  exact (SSet.yonedaEquiv_comp c (linePoints k)).symm.trans
    ((congrArg yonedaEquiv hc).trans (Equiv.apply_symm_apply _ _))

/-- Residue classes of equal elements of equal algebras are equal. -/
theorem heq_quotientMk {P Q : CommAlgCat.{u} k} (hP : P = Q) (z : P) {w : Q} (hw : HEq z w) :
    HEq (Ideal.Quotient.mk (nilradical P) z) (((CommAlgCat.toReduction k).app Q).hom w) := by
  subst hP
  rw [eq_of_heq hw]
  rfl

/-- The value at an object of a composite that is the nerve of a functor. -/
theorem obj_zero_app_of_eq_nerveMap {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    {S T : SSet.{u + 1}} (f : nerve C ⟶ S) (g : S ⟶ T) (h : T ⟶ nerve D) (F : C ⥤ D)
    (w : f ≫ g ≫ h = nerveMap F) (X : C) :
    ((h.app (op ⦋0⦌) (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) (nerveEquiv.symm X)))) :
      ComposableArrows D 0).obj 0 = F.obj X :=
  congrArg (fun c : ComposableArrows D 0 => c.obj 0)
    (ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) (nerveEquiv.symm X))

/-- The components of the animated algebra of such a point are those of the semifree algebra. -/
theorem piZeroChain_linePoints (X : (semifreeAlgebras k).Obj) :
    (animatedAlgebras.piZeroChain ((toAnimated k).app _
        ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌)
          (nerveEquiv.symm X)))).obj 0 =
      (RanContractible.semifreePiZero k).obj X :=
  obj_zero_app_of_eq_nerveMap _ _ _ _ (RanContractible.ofNerve_piZero k) X

/-- The class of a cycle at a point, from its component in an equal algebra. -/
theorem reducedClass_heq {X : ClassicalPrestack k}
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
    (a : CommDGAlgCat.zeroCycles (simplexAlgebra y.1.2 0).1) {v : (DGAlgebra k) _⦋0⦌}
    (hv : y.1.2 = v) {a' : CommDGAlgCat.zeroCycles (simplexAlgebra v 0).1} (ha : HEq a a')
    {Q : CommAlgCat.{u} k}
    (hP : (animatedAlgebras.piZeroChain ((toAnimated k).app _ v)).obj 0 = Q) {w : Q}
    (hw : HEq (π₀.mk (componentPoint (a := ⟨1⟩)
        (MvPolynomial.aeval fun _ => a' : MvPolynomial (Fin 1) k →ₐ[k] _))) w) :
    HEq (LanglandsStatement.reducedClass y a) (((CommAlgCat.toReduction k).app Q).hom w) := by
  subst hv
  obtain rfl := eq_of_heq ha
  exact (LanglandsStatement.reducedClass_heq_mk y a).trans (heq_quotientMk hP _ hw)

/-- The class of a cycle at such a point is the reduced class of its component. -/
theorem reducedClass_linePoints (p : (semifreeClasses k).Elements)
    (a : CommDGAlgCat.zeroCycles p.1.1) :
    LanglandsStatement.reducedClass ((linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p)) a =
      ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass p.1 a) :=
  eq_of_heq (reducedClass_heq (v := (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌)
      (nerveEquiv.symm p.1)) _ _
    (ConcreteCategory.congr_hom (NatTrans.congr_app (linePoints_algebra k) (op ⦋0⦌))
      (nerveEquiv.symm p))
    (a' := a) HEq.rfl (piZeroChain_linePoints p.1)
    (heq_of_eq (RanContractible.cycleClass_apply p.1 a).symm))

end DerivedGeometry

end
