import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.LanglandsTheory.GrassmannianMaps
import Canon.Lemmas.LanglandsTheory.HalfTwist.SingleRootPoints
import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations
import Canon.Lemmas.LanglandsStatement.GrassmannianValueFixtures

/-!
# Sheaves on the local Hecke spaces from maps of chains

A functor from the chains of one modification over reduced algebras to the points of a prestack,
over the algebras, is a map of the local Hecke spaces of one modification to the prestack, on
de Rham prestacks.  So a crystal on the prestack pulls back to a sheaf on these spaces, whose
values are those of the crystal where the chains go.  It is half-twisted if the prestack is a gerbe
of square roots, the functor takes changes of sign to minus one, and the crystal is half-twisted.

## Main definitions and results

* `LanglandsStatement.chainSheaf`: the sheaf;
* `LanglandsStatement.exists_sectionMap_chainSheaf`: its values on the Grassmannian at a point;
* `LanglandsStatement.isHalfTwisted_chainSheaf`: it is half-twisted.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory HopfAlgebra SSet LanglandsTheory
open DerivedGeometry.ClassicalPrestack (classicalPoints classicalPointAt)

namespace LanglandsStatement

open FactorisationOperation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

variable (k H X) in
/-- The chains of one modification over reduced algebras. -/
def reducedModification : ObjectProperty (RootedChainPoint.{u, u + 1} k H X) := fun A =>
  _root_.IsReduced A.chain.algebra ∧ A.chain.operation = identity (heckeColour 0)

variable (k H X) in
/-- Their algebras. -/
abbrev modificationAlgebra : (reducedModification k H X).FullSubcategory ⥤ CommAlgCat.{u} k :=
  (reducedModification k H X).ι ⋙ RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.snd _ _

variable (k H X) in
/-- The operations of the points of the local Hecke spaces over dg algebras. -/
abbrev pointOperation : dgPointsOver (automorphicPoints.toAlgebras k H X) ⟶
    nerve FactorisationOperation.{u + 1} :=
  pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X

/-- The part of the colour of one modification. -/
abbrev heckePart : ComposableArrows FactorisationOperad.{u + 1} 0 :=
  ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))

variable (k H X) in
/-- The chains of the points over the parts of the colour. -/
abbrev pointChains : partPoints (pointOperation k H X) heckePart ⟶
    nerve (RootedChainPoint.{u, u + 1} k H X) :=
  pullback.snd (nerveMap (SubOperation.toOperation heckePart)) (pointOperation k H X) ≫
    pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toChains k H X

variable (k H X) in
/-- The dg algebras of the points over the parts of the colour. -/
abbrev pointAlgebra : partPoints (pointOperation k H X) heckePart ⟶ DGAlgebra k :=
  pullback.snd (nerveMap (SubOperation.toOperation heckePart)) (pointOperation k H X) ≫
    pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)

/-- The operation of the chain of a point over a part is the part. -/
theorem operation_pointChains (v : (partPoints (pointOperation k H X) heckePart) _⦋0⦌) :
    ((pointChains k H X).app (op ⦋0⦌) v : ComposableArrows _ 0).left.chain.operation =
      (SubOperation.toOperation heckePart).obj (((pullback.fst
        (nerveMap (SubOperation.toOperation heckePart)) (pointOperation k H X)).app (op ⦋0⦌) v) :
          ComposableArrows _ 0).left := by
  let z := (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app (op ⦋0⦌)
    ((pullback.snd (nerveMap (SubOperation.toOperation heckePart))
      (pointOperation k H X)).app (op ⦋0⦌) v)
  have h₁ := congrArg (fun φ => (φ.app _ z : ComposableArrows (OperationWithAlgebra k) 0).left)
    (pullback.condition (f := reducedChains (k := k))
      (g := nerveMap (RootedChainPoint.toBase k H X)))
  have h₂ := congrArg
    (fun φ => (φ.app _ v : ComposableArrows FactorisationOperation.{u + 1} 0).left)
    (pullback.condition (f := nerveMap (SubOperation.toOperation heckePart))
      (g := pointOperation k H X))
  exact (congrArg Prod.fst h₁).symm.trans h₂.symm

/-- The algebras of the chains are the reduced quotients of the components of the dg algebras. -/
theorem algebra_pointChains :
    pointChains k H X ≫ nerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.snd _ _) =
      pointAlgebra k H X ≫ ClosedSupport.dgReducedPiZero k := by
  ext d v
  let r := (pullback.snd (nerveMap (SubOperation.toOperation heckePart))
    (pointOperation k H X)).app d v
  refine (congrArg (fun F : ComposableArrows (OperationWithAlgebra k) d.unop.len =>
      F ⋙ CategoryTheory.Prod.snd _ _) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := reducedChains (k := k))
          (g := nerveMap (RootedChainPoint.toBase k H X))) d)
        ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app d r))).symm.trans ?_
  exact congrArg ((animatedAlgebras.reducedPiZero k).app d) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (pullback.condition (f := automorphicPoints.toAlgebras k H X)
      (g := toAnimated k)) d) r)

/-- The chains over the part of the colour are those of one modification. -/
theorem reducedModification_pointChains (v : (partPoints (pointOperation k H X) heckePart) _⦋0⦌) :
    reducedModification k H X
      ((pointChains k H X).app (op ⦋0⦌) v : ComposableArrows _ 0).left := by
  refine ⟨?_, (operation_pointChains v).trans ?_⟩
  · have h : ((pointChains k H X).app (op ⦋0⦌) v :
        ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 0).left.chain.algebra = _ :=
      congrArg (fun φ => (φ.app (op ⦋0⦌) v : ComposableArrows (CommAlgCat.{u} k) 0).left)
        (algebra_pointChains (k := k) (H := H) (X := X))
    exact h.symm ▸ ReducedPoints.isReduced_quotient_nilradical
  · obtain ⟨i, l, j, hil, hlj, a⟩ := (((pullback.fst (nerveMap (SubOperation.toOperation heckePart))
      (pointOperation k H X)).app (op ⦋0⦌) v) : ComposableArrows (SubOperation
        FactorisationOperad.toFinPtd heckePart) 0).left
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (fun g => (⟨FactorisationOperad.single (heckeColour 0),
      FactorisationOperad.single (heckeColour 0), g, (0 : Fin 1)⟩ : FactorisationOperation.{u + 1}))
        (heckePart.map_id _)

section Map

variable {W : ClassicalPrestack k} (Θ : (reducedModification k H X).FullSubcategory ⥤ W.obj)
  (hΘ : Θ ⋙ W.p = modificationAlgebra k H X)

/-- A map on the chains is one on the dg points over the part. -/
def chainPoints : partPoints (pointOperation k H X) heckePart ⟶
    (Prestack.dgPoints W.deRham : SSet.{u + 1}) :=
  (ClassicalPrestack.isPullback_classicalPoints W).lift
    (liftVertices _ (pointChains k H X) reducedModification_pointChains ≫ nerveMap Θ)
    (pointAlgebra k H X)
    ((congrArg (liftVertices _ (pointChains k H X) reducedModification_pointChains ≫ ·)
      (congrArg nerveMap hΘ)).trans algebra_pointChains)

/-- Their points on ordinary algebras. -/
theorem classicalPoints_chainPoints :
    chainPoints Θ hΘ ≫ classicalPoints W =
      liftVertices _ (pointChains k H X) reducedModification_pointChains ≫ nerveMap Θ :=
  IsPullback.lift_fst _ _ _ _

/-- Their dg algebras. -/
theorem algebra_chainPoints :
    chainPoints Θ hΘ ≫ Prestack.dgPoints.algebra W.deRham = pointAlgebra k H X :=
  IsPullback.lift_snd _ _ _ _

variable [CharZero k]

/-- **A crystal, pulled back along a map of the chains.** -/
def chainSheaf (F : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌) :
    (localHeckeSheaves k H X) _⦋0⦌ :=
  ⟨heckePart, chainPoints Θ hΘ ≫ Prestack.sectionMap _ F, by
    refine ⟨?_, fun _ _ => Prestack.isCoCartesianEdge_sectionMap F _⟩
    refine (Category.assoc _ _ _).trans ((congrArg (chainPoints Θ hΘ ≫ ·)
      (Prestack.sectionMap_proj F)).trans ?_)
    rw [comp_lift, algebra_chainPoints, partPoints.base, SSet.comp_const,
      GrassmannianValueFixtures.toFinPtd_vertex]
    refine congrArg (lift _) ?_
    ext d y
    rfl⟩

omit [CharZero k] in
/-- The chains under the dg points of the Grassmannian. -/
theorem grassmannianParts_pointChains :
    grassmannianParts k H X 0 ≫ pointChains k H X =
      classicalPoints (grassmannianGerbe k H X 0) ≫
        nerveMap (RootedGrassmannianPoint.toRooted k H X 0) := by
  refine (pullback.lift_snd_assoc _ _ _ _).trans ((pullback.lift_fst_assoc _ _ _ _).trans ?_)
  exact congrArg (((Prestack.dgPoints (grassmannianGerbe k H X 0).deRham).ι ≫ fst _ _) ≫ ·)
    (pullback.lift_snd _ _ (RootedGrassmannianPoint.toHeckeSpace_fac k H X 0))

variable {x : testScheme (CommAlgCat.of k k) ⟶ X}
  (y : (Prestack.dgPoints (grassmannianGerbeAt (H := H) x).deRham : SSet.{u + 1}) _⦋0⦌)

omit [CharZero k] in
/-- The chain of a dg point is one of one modification. -/
theorem reducedModification_deRhamPointObject :
    reducedModification k H X (deRhamPointObject _ y).obj.obj.point :=
  ⟨Kashiwara.isReduced_obj_classicalPointAt y, (deRhamPointObject _ y).obj.obj.operation_eq⟩

/-- **The values of the sheaf on the Grassmannian at a point** are those of the crystal where the
chains go. -/
theorem exists_sectionMap_chainSheaf :
    ∃ z : (Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌,
      classicalPointAt z = Θ.obj ⟨_, reducedModification_deRhamPointObject y⟩ ∧
        (Prestack.dgPoints.algebra _).app _ z = (Prestack.dgPoints.algebra _).app _ y ∧
          ∀ F, (Prestack.sectionMap _ (fibreRestriction (chainSheaf Θ hΘ F) rfl x)).app _ y =
            (Prestack.sectionMap _ F).app _ z := by
  let y' := (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (k := k)
    (grassmannianGerbeAt.inclusion (H := H) x))).app _ y
  let v := (grassmannianParts k H X 0).app _ y'
  have hv : (pointChains k H X).app _ v =
      ComposableArrows.mk₀ (deRhamPointObject _ y).obj.obj.point := by
    rw [← NatTrans.comp_app_apply, grassmannianParts_pointChains, NatTrans.comp_app_apply]
    exact ComposableArrows.ext₀ rfl
  refine ⟨(chainPoints Θ hΘ).app _ v, ?_, ?_, fun F => ?_⟩
  · have key (c : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 0)
        (h : ∀ i, reducedModification k H X (c.obj i))
        (hc : c = ComposableArrows.mk₀ (deRhamPointObject _ y).obj.obj.point) :
        (ObjectProperty.lift _ c h ⋙ Θ).obj 0 =
          Θ.obj ⟨_, reducedModification_deRhamPointObject y⟩ := by
      subst hc
      rfl
    have h : (classicalPoints W).app _ ((chainPoints Θ hΘ).app _ v) =
        (nerveMap Θ).app _ ((liftVertices _ (pointChains k H X)
          reducedModification_pointChains).app _ v) := by
      rw [← NatTrans.comp_app_apply, classicalPoints_chainPoints, NatTrans.comp_app_apply]
    exact (congrArg nerveEquiv h).trans (key _ _ hv)
  · rw [← NatTrans.comp_app_apply, algebra_chainPoints]
    have h : grassmannianParts k H X 0 ≫ pointAlgebra k H X =
        Prestack.dgPoints.algebra (grassmannianGerbe k H X 0).deRham :=
      (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
    rw [← NatTrans.comp_app_apply, h, ← NatTrans.comp_app_apply, Prestack.dgPointsMap_algebra]
  · refine (congrArg (fun f => f.app _ y)
      (GrassmannianMaps.fibreRestriction_value (chainSheaf Θ hΘ F) rfl x)).trans ?_
    exact congrArg (fun f => f.app _ y') ((homVertexEquiv _ _).symm_apply_apply
      (grassmannianParts k H X 0 ≫ chainPoints Θ hΘ ≫ Prestack.sectionMap _ F))

end Map

section Gerbe

variable {W : ClassicalPrestack k} {L : StackLine W}
  (Θ : (reducedModification k H X).FullSubcategory ⥤ (squareRootGerbe L).obj)
  (hΘ : Θ ⋙ (squareRootGerbe L).p = modificationAlgebra k H X)
  (hν : ∀ {A : (reducedModification k H X).FullSubcategory} (f : A ⟶ A),
    RootedChainPoint.IsNegation f.hom → Θ.map f = (gerbeNeg L).hom.app (Θ.obj A))

include hν

/-- Loops changing the sign go to loops of minus one. -/
theorem chainPoints_mem_negLoops (e : (partPoints (pointOperation k H X) heckePart) _⦋1⦌)
    (he : IsNegationLoop ((pullback.snd (nerveMap (SubOperation.toOperation heckePart))
      (pointOperation k H X)).app _ e)) : (chainPoints Θ hΘ).app _ e ∈ negLoops L := by
  obtain ⟨-, hR, A, f, hf, hc⟩ := he
  let R₀ := (DGAlgebra k).δ 1 ((pointAlgebra k H X).app _ e)
  let y := (chainPoints Θ hΘ).app (op ⦋1⦌) e
  have hy₂ : (Prestack.dgPoints.algebra (squareRootGerbe L).deRham).app _ y =
      (DGAlgebra k).σ 0 R₀ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (algebra_chainPoints Θ hΘ) (op ⦋1⦌)) e).trans
      hR
  have hA : reducedModification k H X A := by
    have h := (SSet.δ_naturality_apply (pointChains k H X) 1 e).trans
      (congrArg ((nerve (RootedChainPoint.{u, u + 1} k H X)).δ 1) hc)
    exact (congrArg (fun c : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 0 =>
      reducedModification k H X c.left) h).mp (reducedModification_pointChains _)
  let Af : (reducedModification k H X).FullSubcategory := ⟨A, hA⟩
  have key : ∀ (c : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 1)
      (h : ∀ i, reducedModification k H X (c.obj i)), c = ComposableArrows.mk₁ f →
      (reducedModification k H X).lift c h ⋙ Θ =
        ComposableArrows.mk₁ ((gerbeNeg L).hom.app (Θ.obj Af)) := by
    rintro c h rfl
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine (hν (A := Af) (ObjectProperty.homMk f) hf).trans ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨Θ.obj Af, (toAnimated k).app _ R₀, R₀, Prod.ext ?_ ?_, hy₂⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (classicalPoints_chainPoints Θ hΘ) (op ⦋1⦌)) e).trans (key _ _ hc)
  · exact y.2.trans ((congrArg ((toAnimated k).app _) hy₂).trans
      (SSet.σ_naturality_apply (toAnimated k) 0 R₀))

/-- **The sheaf is half-twisted when the crystal is.** -/
theorem isHalfTwisted_chainSheaf [CharZero k]
    {F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : F ∈ (halfTwisted L).obj (op ⦋0⦌)) : IsHalfTwisted (chainSheaf Θ hΘ F) := by
  intro e _ he
  have h := (vertex_mem_fullSubcomplex_iff _).1 hF _ (chainPoints_mem_negLoops Θ hΘ hν e he)
  have hδ : (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}).δ 1
      ((chainPoints Θ hΘ).app _ e) =
        (chainPoints Θ hΘ).app _ ((partPoints (pointOperation k H X) heckePart).δ 1 e) :=
    (SSet.δ_naturality_apply (chainPoints Θ hΘ) 1 e).symm
  dsimp only [Prestack.IsNegatedBy] at h
  rw [hδ] at h
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (algebra_chainPoints Θ hΘ) (op ⦋0⦌))
    ((partPoints (pointOperation k H X) heckePart).δ 1 e)) ▸ h

end Gerbe

end LanglandsStatement

end
