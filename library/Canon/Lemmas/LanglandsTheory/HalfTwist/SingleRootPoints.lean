import Canon.LanglandsStatement.HalfTwist
import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsPullback
import Canon.Lemmas.LanglandsStatement.TrivialGroupGrassmannian

/-!
# Chains of the trivial group with one root, as points of the gerbe

For the trivial group the relative determinants are free, so a chain with one root is a module
with a pairing into its algebra: a point of the gerbe of square roots of the trivial line over the
final prestack.  A change of sign of the root goes to minus one of the gerbe, and the points over
the parts of a tuple with one root each map to the dg points of the de Rham prestack of the gerbe.

## Main definitions and results

* `LanglandsTheory.singleRootToGerbe`: the functor to the gerbe.
* `LanglandsTheory.singleRootPoints`: the map on dg points over the parts.
* `LanglandsTheory.singleRootPoints_mem_negLoops`: loops changing the sign go to loops of minus one.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
open DerivedGeometry.ClassicalPrestack (classicalPoints)
open LanglandsStatement.TrivialGroupChain (runEquiv)
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory

variable (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]

/-- The chains of the trivial group with exactly one run of steps. -/
def singleRoot : ObjectProperty (RootedChainPoint.{u, u + 1} k k X) := fun A =>
  Nonempty (RootSet A.chain.operation) ∧ Subsingleton (RootSet A.chain.operation)

variable {k X}

/-- The run of such a chain. -/
def theRun (A : (singleRoot k X).FullSubcategory) : RootSet A.obj.chain.operation :=
  A.property.1.some

/-- The runs of such chains lie over each other. -/
theorem isComap_theRun {A B : (singleRoot k X).FullSubcategory} (f : A ⟶ B) :
    RootSet.IsComap f.hom.chain.operation (theRun A) (theRun B) := by
  have := A.property.2
  rw [Subsingleton.elim (theRun A) (RootSet.comap f.hom.chain.operation (theRun B))]
  exact RootSet.isComap_comap _ _

section Pairing

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Subsingleton (HopfAlgebra.PointDerivation k H)] (A : RootedChainPoint.{u, u + 1} k H X)
  (D : RootSet A.chain.operation)

/-- The value of the square of a root. -/
abbrev rootForm : A.root D ⊗[A.chain.algebra] A.root D →ₗ[A.chain.algebra] A.chain.algebra :=
  (runEquiv A.chain D).toLinearMap.comp (A.square D)

/-- The pairing of a root. -/
def rootPairing : A.root D →ₗ[A.chain.algebra] A.root D →ₗ[A.chain.algebra] A.chain.algebra :=
  TensorProduct.curry (rootForm A D)

/-- The pairing is the form of the square. -/
theorem rootPairing_apply (x y : A.root D) : rootPairing A D x y = rootForm A D (x ⊗ₜ y) :=
  rfl

/-- It identifies the square of the root with the algebra. -/
theorem surjective_lift_rootPairing :
    Function.Surjective (TensorProduct.lift (rootPairing A D)) := fun c => by
  obtain ⟨t, ht⟩ := (A.square_bijective D).2 ((runEquiv A.chain D).symm c)
  have e : TensorProduct.lift (rootPairing A D) = rootForm A D := TensorProduct.ext' fun x y =>
    (TensorProduct.lift.tmul x y).trans (rootPairing_apply A D x y)
  exact ⟨t, (LinearMap.congr_fun e t).trans ((congrArg (runEquiv A.chain D) ht).trans
    ((runEquiv A.chain D).apply_symm_apply c))⟩

variable {A D} {B : RootedChainPoint.{u, u + 1} k H X}

/-- Morphisms respect the pairings. -/
theorem rootPairing_map (f : A ⟶ B) {D' : RootSet B.chain.operation}
    (h : RootSet.IsComap f.chain.operation D D') (x y : A.root D) :
    f.chain.map.hom (rootPairing A D x y) = rootPairing B D' (f.root h x) (f.root h y) :=
  ((TrivialGroupChain.isRunPushed_iff f.chain h).1 (f.root_square h x y)).symm

end Pairing

/-- The form of free roots is the product. -/
theorem rootForm_rootedOf (P : ChainPoint.{u, u + 1} X (hopfGroup k k)) (D : RootSet P.operation)
    (a b : P.algebra) :
    rootForm (TrivialGroupChain.rootedOf P) D
      ((show (TrivialGroupChain.rootedOf P).root D from a) ⊗ₜ b) = a * b :=
  TrivialGroupChain.runEquiv_square P D a b

variable (k) in
/-- The trivial line on the final prestack. -/
abbrev baseLine : StackLine (ClassicalPrestack.base k) :=
  StackLine.trivial _

variable (k X) in
/-- **A chain with one root, as a point of the gerbe.** -/
def singleRootToGerbe :
    (singleRoot k X).FullSubcategory ⥤ (squareRootGerbe (baseLine k)).obj where
  obj A :=
    { point := A.obj.chain.algebra
      root := A.obj.root (theRun A)
      invertible := A.obj.invertible (theRun A)
      square := rootPairing A.obj (theRun A)
      square_surjective := surjective_lift_rootPairing A.obj (theRun A) }
  map f :=
    { point := f.hom.chain.map
      root := (f.hom.root (isComap_theRun f)).toAddMonoidHom
      root_smul := (f.hom.root (isComap_theRun f)).map_smulₛₗ
      span_range_root := f.hom.span_root (isComap_theRun f)
      map_square := rootPairing_map f.hom (isComap_theRun f) }
  map_id _ := SquareRootPoint.Hom.ext rfl (AddMonoidHom.ext fun _ => rfl)
  map_comp f g := SquareRootPoint.Hom.ext rfl (AddMonoidHom.ext fun x =>
    RootedChainPoint.Hom.comp_root f.hom g.hom (isComap_theRun (f ≫ g)) (isComap_theRun f)
      (isComap_theRun g) x)

/-- **A change of sign goes to minus one.** -/
theorem singleRootToGerbe_map_isNegation {A : (singleRoot k X).FullSubcategory} (f : A ⟶ A)
    (hf : RootedChainPoint.IsNegation f.hom) :
    (singleRootToGerbe k X).map f =
      (gerbeNeg (baseLine k)).hom.app ((singleRootToGerbe k X).obj A) :=
  SquareRootPoint.Hom.ext (congrArg (fun g : ChainPoint.Hom _ _ => g.map) hf.2.2.1)
    (AddMonoidHom.ext fun x => hf.2.2.2 (isComap_theRun f) rfl x)

/-- A map to a nerve whose vertices have a property lifts to the nerve of the objects with it. -/
def liftVertices {S : SSet.{u + 1}} {D : Type (u + 1)} [Category.{u} D] (P : ObjectProperty D)
    (f : S ⟶ nerve D) (h : ∀ v : S _⦋0⦌, P (f.app _ v : ComposableArrows D 0).left) :
    S ⟶ nerve P.FullSubcategory where
  app d := ↾fun v => P.lift (show ComposableArrows D d.unop.len from f.app d v) fun i =>
    Eq.mp (congrArg (fun c : ComposableArrows D 0 => P c.left)
      (NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ d.unop i).op v)) (h _)
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun v => by
    have hcongr : ∀ {F G : ComposableArrows D d'.unop.len} (_ : F = G) (hF : ∀ i, P (F.obj i))
        (hG : ∀ i, P (G.obj i)), P.lift F hF = P.lift G hG := by
      rintro F G rfl hF hG
      rfl
    exact hcongr (NatTrans.naturality_apply f θ v) _ _

/-- A dg point of a de Rham prestack is a point on an ordinary algebra and a dg algebra. -/
theorem dgPoint_ext {Y : ClassicalPrestack k} {d : SimplexCategoryᵒᵖ}
    {y y' : (Prestack.dgPoints Y.deRham : SSet.{u + 1}).obj d}
    (h₁ : (classicalPoints Y).app d y = (classicalPoints Y).app d y')
    (h₂ : (Prestack.dgPoints.algebra Y.deRham).app d y =
      (Prestack.dgPoints.algebra Y.deRham).app d y') : y = y' :=
  Subtype.ext (Prod.ext (Subtype.ext (Prod.ext h₁
    (y.2.trans ((congrArg ((toAnimated k).app d) h₂).trans y'.2.symm)))) h₂)

/-- The operations of the points over the parts of a tuple. -/
abbrev partOperation : dgPointsOver (automorphicPoints.toAlgebras k k X) ⟶
    nerve FactorisationOperation.{u + 1} :=
  pullback.fst (automorphicPoints.toAlgebras k k X) (toAnimated k) ≫
    automorphicPoints.toOperation k k X

variable (σ : ComposableArrows FactorisationOperad.{u + 1} 0)

variable (X) in
/-- The chains of the points over the parts of a tuple. -/
abbrev partChains : partPoints (partOperation (X := X)) σ ⟶
    nerve (RootedChainPoint.{u, u + 1} k k X) :=
  pullback.snd (nerveMap (SubOperation.toOperation σ)) partOperation ≫
    pullback.fst (automorphicPoints.toAlgebras k k X) (toAnimated k) ≫
      automorphicPoints.toChains k k X

variable (X) in
/-- The dg algebras of the points over the parts of a tuple. -/
abbrev partAlgebra : partPoints (partOperation (X := X)) σ ⟶ DGAlgebra k :=
  pullback.snd (nerveMap (SubOperation.toOperation σ)) partOperation ≫
    pullback.snd (automorphicPoints.toAlgebras k k X) (toAnimated k)

/-- The operation of the chain of a point over a part is the part. -/
theorem operation_partChains (v : (partPoints (partOperation (X := X)) σ) _⦋0⦌) :
    ((partChains X σ).app (op ⦋0⦌) v : ComposableArrows _ 0).left.chain.operation =
      (SubOperation.toOperation σ).obj (((pullback.fst (nerveMap (SubOperation.toOperation σ))
        (partOperation (X := X))).app (op ⦋0⦌) v) : ComposableArrows _ 0).left := by
  let z := (pullback.fst (automorphicPoints.toAlgebras k k X) (toAnimated k)).app (op ⦋0⦌)
    ((pullback.snd (nerveMap (SubOperation.toOperation σ)) partOperation).app (op ⦋0⦌) v)
  have h₁ := congrArg (fun φ => (φ.app _ z : ComposableArrows (OperationWithAlgebra k) 0).left)
    (pullback.condition (f := reducedChains (k := k))
      (g := nerveMap (RootedChainPoint.toBase k k X)))
  have h₂ := congrArg
    (fun φ => (φ.app _ v : ComposableArrows FactorisationOperation.{u + 1} 0).left)
    (pullback.condition (f := nerveMap (SubOperation.toOperation σ)) (g := partOperation (X := X)))
  exact (congrArg Prod.fst h₁).symm.trans h₂.symm

/-- The algebras of the chains are the reduced quotients of the components of the dg algebras. -/
theorem algebra_partChains :
    partChains X σ ≫ nerveMap (RootedChainPoint.toBase k k X ⋙ CategoryTheory.Prod.snd _ _) =
      partAlgebra X σ ≫ ClosedSupport.dgReducedPiZero k := by
  ext d v
  let r := (pullback.snd (nerveMap (SubOperation.toOperation σ)) (partOperation (X := X))).app d v
  refine (congrArg (fun F : ComposableArrows (OperationWithAlgebra k) d.unop.len =>
      F ⋙ CategoryTheory.Prod.snd _ _) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := reducedChains (k := k))
          (g := nerveMap (RootedChainPoint.toBase k k X))) d)
        ((pullback.fst (automorphicPoints.toAlgebras k k X) (toAnimated k)).app d r))).symm.trans ?_
  exact congrArg ((animatedAlgebras.reducedPiZero k).app d) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (pullback.condition (f := automorphicPoints.toAlgebras k k X)
      (g := toAnimated k)) d) r)

variable {σ}
  (hσ : ∀ v, singleRoot k X ((partChains X σ).app (op ⦋0⦌) v : ComposableArrows _ 0).left)

/-- **The points over parts with one root, as dg points of the gerbe.** -/
def singleRootPoints : partPoints (partOperation (X := X)) σ ⟶
    (Prestack.dgPoints (squareRootGerbe (baseLine k)).deRham : SSet.{u + 1}) :=
  (ClassicalPrestack.isPullback_classicalPoints (squareRootGerbe (baseLine k))).lift
    (liftVertices (singleRoot k X) (partChains X σ) hσ ≫ nerveMap (singleRootToGerbe k X))
    (partAlgebra X σ) (algebra_partChains σ)

/-- Their points on ordinary algebras. -/
theorem classicalPoints_singleRootPoints :
    singleRootPoints hσ ≫ classicalPoints (squareRootGerbe (baseLine k)) =
      liftVertices (singleRoot k X) (partChains X σ) hσ ≫ nerveMap (singleRootToGerbe k X) :=
  IsPullback.lift_fst _ _ _ _

/-- Their dg algebras. -/
theorem algebra_singleRootPoints :
    singleRootPoints hσ ≫ Prestack.dgPoints.algebra (squareRootGerbe (baseLine k)).deRham =
      partAlgebra X σ :=
  IsPullback.lift_snd _ _ _ _

/-- **Loops changing the sign go to loops of minus one.** -/
theorem singleRootPoints_mem_negLoops (e : (partPoints (partOperation (X := X)) σ) _⦋1⦌)
    (he : IsNegationLoop
      ((pullback.snd (nerveMap (SubOperation.toOperation σ)) partOperation).app _ e)) :
    (singleRootPoints hσ).app _ e ∈ negLoops (baseLine k) := by
  obtain ⟨-, hR, A, f, hf, hc⟩ := he
  let R₀ := (DGAlgebra k).δ 1 ((partAlgebra X σ).app _ e)
  let y := (singleRootPoints hσ).app (op ⦋1⦌) e
  have hy₂ : (Prestack.dgPoints.algebra (squareRootGerbe (baseLine k)).deRham).app _ y =
      (DGAlgebra k).σ 0 R₀ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (algebra_singleRootPoints hσ) (op ⦋1⦌)) e).trans
      hR
  let Af : (singleRoot k X).FullSubcategory := ⟨A, hf.1, hf.2.1⟩
  have key : ∀ (c : ComposableArrows (RootedChainPoint.{u, u + 1} k k X) 1)
      (h : ∀ i, singleRoot k X (c.obj i)), c = ComposableArrows.mk₁ f →
      (singleRoot k X).lift c h ⋙ singleRootToGerbe k X =
        ComposableArrows.mk₁ ((gerbeNeg (baseLine k)).hom.app
          ((singleRootToGerbe k X).obj Af)) := by
    rintro c h rfl
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine (singleRootToGerbe_map_isNegation (A := Af) (ObjectProperty.homMk f) hf).trans ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨(singleRootToGerbe k X).obj Af, (toAnimated k).app _ R₀, R₀, Prod.ext ?_ ?_, hy₂⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (classicalPoints_singleRootPoints hσ) (op ⦋1⦌)) e).trans (key _ _ hc)
  · exact y.2.trans ((congrArg ((toAnimated k).app _) hy₂).trans
      (SSet.σ_naturality_apply (toAnimated k) 0 R₀))

end LanglandsTheory

end
