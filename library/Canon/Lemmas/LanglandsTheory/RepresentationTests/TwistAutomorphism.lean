import Canon.DerivedGeometry.ClassicalDeRham
import Canon.Lemmas.LanglandsTheory.RepresentationObject.RationalTuples
import Canon.Lemmas.LanglandsTheory.RepresentationTests.TwistMarkedValue
import Canon.Lemmas.LanglandsStatement.RepresentationFamilyFixtures
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# A twist that moves the automorphisms of a bundle

A commutative group acts on its classifying prestack by inversion, so two points act on it.  The
twist by the constant system with the nontrivial value takes the trivial bundle on the
neighbourhood with the automorphism `g` to the same bundle with the automorphism `g⁻¹`.

## Main definitions and results

* `LanglandsTheory.TwistAutomorphism.loopPart`: the bundle with its automorphism, over a part.
* `LanglandsTheory.TwistAutomorphism.inversionAction`: the action.
* `LanglandsTheory.TwistAutomorphism.markedValue_loopPart`: the value at the marked point.
* `LanglandsTheory.TwistAutomorphism.markedValue_loopPart_twist`: that of the twisted bundle.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement
open LanglandsStatement.CentralTwistFixtures LanglandsStatement.RepresentationFamilyFixtures

noncomputable section

namespace LanglandsTheory.TwistAutomorphism

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- The functor that gives the trivial torsor over every algebra. -/
def trivialFunctor : CommAlgCat.{u} k ⥤
    ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) where
  obj R := ⟨R, PUnit.unit⟩
  map f := ⟨f, 1, rfl⟩
  map_id _ := rfl
  map_comp f g := ActedFunctor.QuotientPoint.Hom.ext rfl
    ((one_mul _).symm.trans (congrArg (1 * ·) (map_one ((affineGroupFunctor k H).map g).hom).symm))

variable (k H) in
/-- The trivial bundle, over every animated algebra. -/
def trivialSection : animatedAlgebras k ⟶ (reducedClassifying k H).points :=
  SSet.Subcomplex.lift
    (lift (animatedAlgebras.reducedPiZero k ≫ nerveMap (trivialFunctor k H)) (𝟙 _))
    (by
      rintro d _ ⟨σ, rfl⟩
      rfl)

/-- It lies over its algebra. -/
theorem trivialSection_proj : trivialSection k H ≫ (reducedClassifying k H).proj = 𝟙 _ :=
  (SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)

variable (hG : ∀ (R : CommAlgCat.{u} k) (a b : (affineGroupFunctor k H).obj R), a * b = b * a)

/-- Inversion. -/
def inversion : affineGroupFunctor k H ⟶ affineGroupFunctor k H where
  app R := GrpCat.ofHom (MonoidHom.mk' (fun a : (affineGroupFunctor k H).obj R => a⁻¹)
    fun a b => (mul_inv_rev a b).trans (hG R b⁻¹ a⁻¹))
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun a =>
    (map_inv ((affineGroupFunctor k H).map f).hom a).symm)

/-- The image of a rational point of the group over an algebra. -/
def pointAt (g : HopfAlgebra.Points k H k) (R : CommAlgCat.{u} k) :
    (affineGroupFunctor k H).obj R :=
  HopfAlgebra.pointsMap k H (Algebra.ofId k R) g

/-- A rational point as an automorphism of the identity of the classifying prestack. -/
def loopTransformation (g : HopfAlgebra.Points k H k) :
    classifyingMap (𝟙 (affineGroupFunctor k H)) ⟶ classifyingMap (𝟙 (affineGroupFunctor k H)) where
  app a := ⟨𝟙 _, pointAt g a.base, rfl⟩
  naturality a b f := ActedFunctor.QuotientPoint.Hom.ext
    ((Category.comp_id _).trans (Category.id_comp _).symm) (by
      change pointAt g b.base * (affineGroupFunctor k H).map (𝟙 b.base) f.elem =
        f.elem * (affineGroupFunctor k H).map f.base (pointAt g a.base)
      rw [CategoryTheory.Functor.map_id]
      refine (hG _ _ _).trans (congrArg (f.elem * ·) ?_)
      have e : (f.base.hom.comp (Algebra.ofId k a.base)) = Algebra.ofId k b.base :=
        Subsingleton.elim _ _
      exact Units.ext (WithConv.ofConv_injective (congrArg (·.comp g.1.ofConv) e).symm))
  isHomLift' a := IsHomLift.map
    (ActedFunctor.QuotientPoint.forget (ActedFunctor.point (affineGroupFunctor k H)))
    (⟨𝟙 a.base, pointAt g a.base, rfl⟩ : (⟨a.base, PUnit.unit⟩ :
      ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H))) ⟶
        ⟨a.base, PUnit.unit⟩)

/-- The trivial bundle with the automorphism `g`, over every animated algebra. -/
def loopHomotopy (g : HopfAlgebra.Points k H k) :
    animatedAlgebras k ⊗ Δ[1] ⟶ (reducedClassifying k H).points :=
  trivialSection k H ▷ Δ[1] ≫ ClassicalPrestack.deRhamHomotopy (loopTransformation hG g)

/-- It is constant on algebras. -/
theorem loopHomotopy_proj (g : HopfAlgebra.Points k H k) :
    loopHomotopy hG g ≫ (reducedClassifying k H).proj = fst _ _ := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (ClassicalPrestack.deRhamHomotopy_proj _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (whiskerRight_fst _ _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) trivialSection_proj).trans
      (Category.comp_id _))))

variable (k) in
/-- The inversion of a classifying prestack. -/
def inversionMap : (reducedClassifying k H).points ⟶ (reducedClassifying k H).points :=
  Prestack.Hom.points (ClassicalPrestack.deRhamMap (classifyingMap (inversion hG)))

/-- Bundles or their inverses. -/
def inversionCases :
    (reducedClassifying k H).points ⊗ boolSet.{u} ⟶ (reducedClassifying k H).points where
  app d := ↾fun x => (cond x.2.down (inversionMap k hG) (𝟙 _)).app d x.1
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
    NatTrans.naturality_apply (cond x.2.down (inversionMap k hG) (𝟙 _)) θ x.1

/-- Two points acting on a classifying prestack, the second by inversion. -/
def inversionAction :
    Over.mk (pullback.fst (reducedClassifying k H).proj (twoPoints k).proj ≫
      (reducedClassifying k H).proj) ⟶ (reducedClassifying k H).obj :=
  Over.homMk (lift (pullback.fst _ _) (pullback.snd _ _ ≫ whichPoint) ≫ inversionCases hG) (by
    have h : inversionCases hG ≫ (reducedClassifying k H).proj =
        fst _ boolSet.{u} ≫ (reducedClassifying k H).proj := by
      ext d x
      obtain ⟨x, ⟨_ | _⟩⟩ := x
      · rfl
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app
          (Prestack.Hom.points_proj (ClassicalPrestack.deRhamMap (classifyingMap (inversion hG))))
            d) x
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_fst _ _)))

/-- Of a bundle and the nontrivial point the action gives the inverse. -/
theorem lift_inversionAction {T : SSet.{u + 1}} (w : T ⟶ (reducedClassifying k H).points)
    (a : T ⟶ animatedAlgebras k) (h) :
    pullback.lift w (a ≫ pointSection k true) h ≫ (inversionAction hG).left =
      w ≫ inversionMap k hG := by
  refine (Category.assoc _ _ _).symm.trans ?_
  have e : pullback.lift w (a ≫ pointSection k true) h ≫
      lift (pullback.fst _ _) (pullback.snd _ _ ≫ whichPoint) =
      lift w (SSet.const (⟨true⟩ : ULift.{u + 1} Bool)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_fst, pullback.lift_fst]
    · rw [Category.assoc, lift_snd, lift_snd, pullback.lift_snd_assoc, Category.assoc]
      ext d x
      exact whichPoint_pointSection true _
  rw [e]
  rfl

variable [CharZero k]

/-- The tuple lies over the part and the ground algebra. -/
theorem tupleVertex_hom :
    (operationTuples (spectrum k)).hom.app _ (SSet.yonedaEquiv (tupleVertex k)) =
      (ComposableArrows.mk₀ ((SubOperation.toOperation (wholeVertex.{u} 0)).obj wholePart),
        groundAnimated k) := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  unfold RepresentationFamilyFixtures.tupleVertex
  erw [pullback.lift_fst]
  exact Equiv.apply_symm_apply _ _

/-- The edge of `Δ[1]` under a triple. -/
abbrev tripleTime : ((arrowsOut (operationIncidence (spectrum k))).obj
    (Over.mk (SSet.const (X := (Δ[1] : SSet.{u + 1}))
      (SSet.yonedaEquiv (tupleVertex k))))).left ⟶ (Δ[1] : SSet.{u + 1}) :=
  pullback.fst _ _ ≫ pullback.fst _ _

/-- The trivial bundle on the neighbourhood with the automorphism `g`. -/
def loopBundle (g : HopfAlgebra.Points k H k) :
    (Δ[1] : SSet.{u + 1}) ⟶ (representationPoints (spectrum k) (reducedClassifying k H)).left :=
  SSet.yonedaEquiv.symm (MappingSimplex.mk (SSet.const (SSet.yonedaEquiv (tupleVertex k)))
    (Over.homMk (pullback.lift
      (lift (Over.hom _ ≫ operationTuples.toAlgebras (spectrum k)) tripleTime ≫ loopHomotopy hG g)
      (Over.hom _)
      (by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (loopHomotopy_proj hG g)).trans ?_)
        exact lift_fst _ _))
      (pullback.lift_snd _ _ _)))

/-- It lies over the tuple. -/
theorem loopBundle_hom (g : HopfAlgebra.Points k H k) :
    loopBundle hG g ≫ (representationPoints (spectrum k) (reducedClassifying k H)).hom =
      SSet.const (SSet.yonedaEquiv (tupleVertex k)) :=
  SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
    (congrArg _ (Equiv.apply_symm_apply _ _)))

/-- The bundle with its automorphism, as an edge over the part of the colour. -/
def loopPart (g : HopfAlgebra.Points k H k) :
    (Δ[1] : SSet.{u + 1}) ⟶ wholePartPoints (spectrum k) (reducedClassifying k H) 0 :=
  pullback.lift (SSet.const (ComposableArrows.mk₀ wholePart))
    (pullback.lift (loopBundle hG g) (SSet.const (groundPoint k))
      (by
        unfold representationPoints.toAlgebras
        rw [← Category.assoc, loopBundle_hom, SSet.const_comp, SSet.const_comp]
        refine congrArg SSet.const ?_
        exact congrArg Prod.snd (tupleVertex_hom (k := k))))
    (by
      refine (SSet.const_comp _ _).trans (Eq.trans ?_ (pullback.lift_fst_assoc _ _ _ _).symm)
      unfold representationPoints.toOperation
      rw [← Category.assoc, loopBundle_hom, SSet.const_comp]
      refine congrArg SSet.const ?_
      refine Eq.trans ?_ (congrArg Prod.fst (tupleVertex_hom (k := k))).symm
      exact ComposableArrows.ext₀ rfl)

omit [CharZero k] in
/-- The value at a point of a simplex whose map is given by its component. -/
theorem eval_app {S : SSet.{u + 1}} {W : Prestack k} {N : Over S} (q : S ⟶ animatedAlgebras k)
    {n : SimplexCategoryᵒᵖ}
    (p : (pullback (mappingFibration N ((Over.pullback q).obj W.obj)).hom N.hom).obj n)
    (σ : SSet.stdSimplex.obj n.unop ⟶ S)
    (a : ((arrowsOut N).obj (Over.mk σ)).left ⟶ W.points) (w) (w')
    (z : SSet.stdSimplex.obj n.unop ⟶ N.left) (hz : z ≫ N.hom = σ)
    (hl : mappingFibration.pairLeft p = MappingSimplex.mk σ
      (Over.homMk (pullback.lift a ((arrowsOut N).obj (Over.mk σ)).hom w) w'))
    (hr : mappingFibration.pairRight p = z) :
    ((mappingFibration.eval N ((Over.pullback q).obj W.obj)).left ≫ pullback.fst W.proj q).app n p =
      SSet.yonedaEquiv (pullback.lift (𝟙 _) z (by rw [Category.id_comp]; exact hz.symm) ≫
        constantTriple N σ ≫ a) := by
  refine (congrArg (fun y => (pullback.fst W.proj q).app n y) (mappingFibration.evalSimplex_congr
    (h := mappingFibration.pairRight_hom p) (h' := hz) hl hr)).trans ?_
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))))

/-- The loop of the trivial bundle at the ground ring, with automorphism `g`. -/
def groundLoop (g : HopfAlgebra.Points k H k) :
    (Δ[1] : SSet.{u + 1}) ⟶ (reducedClassifying k H).points :=
  lift (SSet.const (groundAnimated k)) (𝟙 _) ≫ loopHomotopy hG g

/-- At the marked point the bundle is the trivial one with the automorphism `g`. -/
theorem markedValue_loopPart (g : HopfAlgebra.Points k H k) :
    loopPart hG g ≫ markedValue (spectrum k) (reducedClassifying k H) 0 0 = groundLoop hG g := by
  let W := reducedClassifying k H
  let L := loopPart hG g ≫ pullback.lift (wholePartPoints.point (spectrum k) W 0)
    (pointMark (spectrum k) W 0 0) (pointMark_hom (spectrum k) W 0 0).symm
  let p := SSet.yonedaEquiv L
  let σ : (Δ[1] : SSet.{u + 1}) ⟶ (operationTuples (spectrum k)).left :=
    SSet.const (SSet.yonedaEquiv (tupleVertex k))
  have hpoint : L ≫ pullback.fst _ _ = loopBundle hG g := by
    refine (Category.assoc _ _ _).trans ((congrArg (loopPart hG g ≫ ·)
      (pullback.lift_fst _ _ _)).trans ?_)
    unfold loopPart
    erw [pullback.lift_snd_assoc, pullback.lift_fst]
  let x : MappingSimplex (operationIncidence (spectrum k))
      ((Over.pullback (operationTuples.toAlgebras (spectrum k))).obj W.obj) (op ⦋1⦌) :=
    SSet.yonedaEquiv (loopBundle hG g)
  have hl : mappingFibration.pairLeft p = x :=
    (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hpoint)
  have hx : x = MappingSimplex.mk σ _ := Equiv.apply_symm_apply SSet.yonedaEquiv _
  let z := mappingFibration.pairRight p
  have hz : z ≫ (operationIncidence (spectrum k)).hom = σ :=
    (mappingFibration.pairRight_hom p).trans ((congrArg MappingSimplex.base hl).trans
      (congrArg MappingSimplex.base hx))
  refine SSet.yonedaEquiv.injective ((congrArg SSet.yonedaEquiv
    (Category.assoc _ _ _).symm).trans ((SSet.yonedaEquiv_comp L _).trans ?_))
  refine (eval_app (operationTuples.toAlgebras (spectrum k)) p σ _ _ _ z hz (hl.trans hx) rfl).trans
    (congrArg SSet.yonedaEquiv ?_)
  have hT : pullback.lift (𝟙 _) z (by rw [Category.id_comp]; exact hz.symm) ≫
      constantTriple (operationIncidence (spectrum k)) σ ≫
        lift (((arrowsOut (operationIncidence (spectrum k))).obj (Over.mk σ)).hom ≫
          operationTuples.toAlgebras (spectrum k)) tripleTime =
      lift (SSet.const (groundAnimated k)) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst]
      change _ ≫ _ ≫ (pullback.snd _ _ ≫ (operationIncidence (spectrum k)).hom) ≫ _ = _
      refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
        (pullback.lift_snd_assoc _ _ _ _))).trans ((pullback.lift_snd_assoc _ _ _ _).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz).trans ?_)
      refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
      exact congrArg Prod.snd (tupleVertex_hom (k := k))
    · simp only [Category.assoc, lift_snd]
      refine (congrArg (_ ≫ ·) ((pullback.lift_fst_assoc _ _ _ _).trans
        (pullback.lift_fst _ _ _))).trans (pullback.lift_fst _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ loopHomotopy hG g) hT)
  simp only [Category.assoc]
  rfl

/-- At the marked point the twisted bundle has the inverse automorphism. -/
theorem markedValue_loopPart_twist (g : HopfAlgebra.Points k H k) (ha) (hω) :
    loopPart hG g ≫ twistPoints (spectrum k) (inversionAction hG) (constantSystem k true) 0 ha hω ≫
        markedValue (spectrum k) (reducedClassifying k H) 0 0 =
      groundLoop hG g ≫ inversionMap k hG := by
  let c := pointMark (spectrum k) (reducedClassifying k H) 0 0 ≫
    operationIncidencePoint (spectrum k) ≫ (schemeDeRham (spectrum k)).proj
  have hτ : pointMark (spectrum k) (reducedClassifying k H) 0 0 ≫
      operationIncidencePoint (spectrum k) ≫ Prestack.Hom.points (constantSystem k true) =
        c ≫ pointSection k true := by
    simp only [c, Category.assoc]
    rfl
  have h : markedValue (spectrum k) (reducedClassifying k H) 0 0 ≫ (reducedClassifying k H).proj =
      (pointMark (spectrum k) (reducedClassifying k H) 0 0 ≫
        operationIncidencePoint (spectrum k) ≫ Prestack.Hom.points (constantSystem k true)) ≫
          (twoPoints k).proj := by
    rw [hτ, Category.assoc, pointSection_proj, Category.comp_id]
    refine (markedValue_proj _ _ _ _).trans ?_
    simp only [c, operationIncidencePoint_proj]
    refine Eq.trans ?_ ((congrArg (· ≫ operationTuples.toAlgebras (spectrum k))
      (pointMark_hom (spectrum k) (reducedClassifying k H) 0 0)).symm.trans
        (Category.assoc _ _ _))
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) pullback.condition.symm).trans ((Category.assoc _ _ _).symm.trans
        (Category.assoc _ _ _).symm))
  rw [markedValue_twist (spectrum k) (inversionAction hG) (constantSystem k true) 0 ha hω 0 h]
  refine Eq.trans ?_ (congrArg (· ≫ inversionMap k hG) (markedValue_loopPart hG g))
  have e : pullback.lift (markedValue (spectrum k) (reducedClassifying k H) 0 0) _ h ≫
      (inversionAction hG).left =
        markedValue (spectrum k) (reducedClassifying k H) 0 0 ≫ inversionMap k hG := by
    refine Eq.trans ?_ (lift_inversionAction hG _ c
      (h.trans (congrArg (· ≫ (twoPoints k).proj) hτ)))
    exact congrArg (· ≫ _) (pullback.hom_ext
      ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm)
      ((pullback.lift_snd _ _ _).trans (hτ.trans (pullback.lift_snd _ _ _).symm)))
  exact (congrArg (_ ≫ ·) e).trans (Category.assoc _ _ _).symm

/-- The automorphism of an edge of chains of trivial torsors, with its algebra. -/
def chainElement (c : ComposableArrows
    (ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H))) 1) :
    Σ R : CommAlgCat.{u} k, (affineGroupFunctor k H).obj R :=
  ⟨(c.obj 1).base, (c.map' 0 1).elem⟩

/-- The automorphism of an edge of the classifying prestack, with its algebra. -/
def edgeElement (w : (Δ[1] : SSet.{u + 1}) ⟶ (reducedClassifying k H).points) :
    Σ R : CommAlgCat.{u} k, (affineGroupFunctor k H).obj R :=
  chainElement (SSet.yonedaEquiv (w ≫ Subfunctor.ι _ ≫ fst _ _))

/-- The homotopy of a transformation over a vertex is the edge of its component there. -/
theorem nerveHomotopy_edge {J D : Type (u + 1)} [Category.{u} J] [Category.{u} D] {F F' : J ⥤ D}
    (α : F ⟶ F') (v : ComposableArrows J 0) :
    SSet.yonedaEquiv (lift (SSet.const (X := (Δ[1] : SSet.{u + 1})) (Y := nerve J) v) (𝟙 _) ≫
      nerveHomotopy α) = ComposableArrows.mk₁ (α.app (v.obj 0)) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change α.app (v.obj 0) ≫ F'.map (v.map (𝟙 (0 : Fin 1))) = 𝟙 _ ≫ α.app (v.obj 0) ≫ 𝟙 _
  rw [v.map_id, F'.map_id, Category.id_comp]

/-- Its automorphism is `g` at the reduced ground ring. -/
theorem edgeElement_groundLoop (g : HopfAlgebra.Points k H k) :
    edgeElement (groundLoop hG g) = ⟨groundReduced k, pointAt g (groundReduced k)⟩ := by
  let v := (nerveMap (trivialFunctor k H)).app _
    ((animatedAlgebras.reducedPiZero k).app _ (groundAnimated k))
  have e : groundLoop hG g ≫ Subfunctor.ι _ ≫ fst _ _ =
      lift (SSet.const v) (𝟙 _) ≫ nerveHomotopy (loopTransformation hG g).toNatTrans := by
    unfold groundLoop loopHomotopy ClassicalPrestack.deRhamHomotopy
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _))))).trans ?_)
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
    refine (congrArg (_ ≫ ·) (MonoidalCategory.comp_whiskerRight _ _ _).symm).trans ?_
    refine (lift_whiskerRight _ _ _).trans (congrArg (lift · (𝟙 _)) ?_)
    refine (congrArg (_ ≫ ·) ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _))).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (SSet.const_comp _ _)).trans (SSet.const_comp _ _))
  refine (congrArg (fun w => chainElement (SSet.yonedaEquiv w)) e).trans ?_
  refine (congrArg chainElement (nerveHomotopy_edge _ v)).trans ?_
  rfl

/-- And that of its inverse is `g⁻¹`. -/
theorem edgeElement_groundLoop_inverse (g : HopfAlgebra.Points k H k) :
    edgeElement (groundLoop hG g ≫ inversionMap k hG) =
      ⟨groundReduced k, (pointAt g (groundReduced k))⁻¹⟩ := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact congrArg (fun a : (affineGroupFunctor k H).obj (groundReduced k) => a⁻¹)
    (eq_of_heq (Sigma.mk.inj (edgeElement_groundLoop hG g)).2)

/-- The bundle and its twist differ at the marked point, for `g ≠ g⁻¹`. -/
theorem markedValue_loopPart_twist_ne (g : HopfAlgebra.Points k H k)
    (hg : pointAt g (groundReduced k) ≠ (pointAt g (groundReduced k))⁻¹) (ha) (hω) :
    loopPart hG g ≫ twistPoints (spectrum k) (inversionAction hG) (constantSystem k true) 0 ha hω ≫
        markedValue (spectrum k) (reducedClassifying k H) 0 0 ≠
      loopPart hG g ≫ markedValue (spectrum k) (reducedClassifying k H) 0 0 := by
  rw [markedValue_loopPart_twist, markedValue_loopPart]
  intro h
  have := congrArg edgeElement h
  rw [edgeElement_groundLoop, edgeElement_groundLoop_inverse] at this
  exact hg (eq_of_heq (Sigma.mk.inj this).2).symm

/-- The multiplicative group over `ℚ` has such a point, the number two. -/
theorem exists_point_ne_inv : ∃ g : HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) ℚ,
    pointAt g (groundReduced ℚ) ≠ (pointAt g (groundReduced ℚ))⁻¹ := by
  let φ : AddMonoidAlgebra ℚ ℤ →ₐ[ℚ] ℚ := AddMonoidAlgebra.lift ℚ ℚ ℤ
    ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)))
  refine ⟨HopfAlgebra.Points.ofAlgHom ℚ _ φ, fun h => ?_⟩
  have : Nontrivial (groundReduced ℚ) :=
    LanglandsTheory.RepresentationObject.nontrivial_groundResidue
  have h2 : pointAt (HopfAlgebra.Points.ofAlgHom ℚ _ φ) (groundReduced ℚ) *
      pointAt (HopfAlgebra.Points.ofAlgHom ℚ _ φ) (groundReduced ℚ) = 1 :=
    mul_eq_one_iff_eq_inv.2 h
  have h3 := congrArg (fun a : HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) (groundReduced ℚ) =>
    a.1.ofConv (AddMonoidAlgebra.single 1 1)) h2
  change (WithConv.toConv ((Algebra.ofId ℚ (groundReduced ℚ)).comp (φ.comp (AlgHom.id ℚ _))) *
    WithConv.toConv ((Algebra.ofId ℚ (groundReduced ℚ)).comp (φ.comp (AlgHom.id ℚ _)))).ofConv _ =
      (1 : WithConv (AddMonoidAlgebra ℚ ℤ →ₐ[ℚ] groundReduced ℚ)).ofConv _ at h3
  have h4 : (algebraMap ℚ (groundReduced ℚ)) (2 * 2) = algebraMap ℚ (groundReduced ℚ) 1 := by
    have hT : φ (LaurentPolynomial.T 1) = 2 := by
      change φ (AddMonoidAlgebra.single 1 1) = 2
      exact (AddMonoidAlgebra.lift_single _ _ _).trans (by simp)
    simpa [AlgHom.convMul_apply, AlgHom.convOne_def, hT] using h3
  exact absurd ((algebraMap ℚ (groundReduced ℚ)).injective h4) (by norm_num)

end LanglandsTheory.TwistAutomorphism

end
