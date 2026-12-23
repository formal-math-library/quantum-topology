import Canon.Lemmas.DerivedGeometry.Postnikov.SplitSelf
import Canon.Lemmas.LanglandsStatement.LocalSystems.Proofs.PostnikovLocal
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.ChartLocality

/-!
# Local systems along members of families of squares

Over a field of characteristic zero let a family of diagrams of connective dg algebras over
semifree algebras under `S₀` keep flat maps flat and send them to pushouts on `H₀`.  The tensor
product of the member at `S₀` with an algebra of finite type is, up to maps bijective on homology,
the member at the tensor product.  So maps out of the de Rham prestack of a scheme into a left
fibration that is local along all members are local along the member at `S₀`.

## Main results

* `LanglandsSpectral.isLocalAlong_localSystems_of_family`
-/

universe u

open CategoryTheory Limits Opposite Simplicial AlgebraicGeometry InfinityCat CommDGAlgCat
open DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {J : Type} [SmallCategory J]

/-- The cone of a diagram on a shape with an initial object added. -/
def underlyingCone (D : WithInitial J ⥤ CommDGAlgCat.{u} k) : Cone (WithInitial.incl ⋙ D) where
  pt := D.obj WithInitial.star
  π :=
    { app := fun j => D.map (WithInitial.homTo j)
      naturality := fun i j g => by
        refine (Category.id_comp _).trans ?_
        exact (congrArg D.map (WithInitial.starInitial.hom_ext _ _)).trans (D.map_comp _ _) }

/-- A diagram on a shape with an initial object added is the cone of its underlying cone. -/
def underlyingConeIso (D : WithInitial J ⥤ CommDGAlgCat.{u} k) :
    D ≅ coneFunctor (underlyingCone D) :=
  WithInitial.liftUnique _ _ _ D (Iso.refl _) (Iso.refl _) fun j =>
    (Category.id_comp _).trans
      ((congrArg D.map (WithInitial.starInitial.hom_ext _ _)).trans (Category.comp_id _).symm)

/-- **Local systems are local along a member of a family when the prestack is local along all of
them.** -/
theorem isLocalAlong_localSystems_of_family (X : Over (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom] {Z : Prestack k} {S₀ : StrictSemifree k}
    (C : Under S₀ ⥤ (WithInitial J ⥤ CommDGAlgCat.{u} k))
    (ε : underInclusion S₀ ⟶ C.flip.obj WithInitial.star)
    (hconn : ∀ l (c : Under S₀), ∀ i < 0, ((C.flip.obj l).obj c).obj.deg i = ⊥)
    (hpush : ∀ l {c c' : Under S₀} (f : c ⟶ c'), IsFlatMap f.right.hom →
      IsPushout (zeroRingMap ((levelUnit ε l).app c)) (zeroRingMap f.right.hom)
        (zeroRingMap ((C.flip.obj l).map f)) (zeroRingMap ((levelUnit ε l).app c')))
    (hflat : ∀ l {c c' : Under S₀} (f : c ⟶ c'),
      IsFlatMap f.right.hom → IsFlatMap ((C.flip.obj l).map f))
    (hloc : ∀ T : Under S₀, SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj T)) ⟶
          Over.mk (resolvedDiagram (C.obj T))) Z.obj) :
    SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj (Under.mk (𝟙 S₀)))) ⟶
          Over.mk (resolvedDiagram (C.obj (Under.mk (𝟙 S₀)))))
      (LanglandsStatement.localSystems X Z).obj := by
  have hT := isEquivalence_toAnimated k
  let c : Under S₀ := Under.mk (𝟙 S₀)
  let e := underlyingConeIso (C.obj c)
  have hD : ∀ l, ∀ i < 0, ((coneFunctor (underlyingCone (C.obj c))).obj l).obj.deg i = ⊥ :=
    fun l => match l with
      | WithInitial.star => hconn WithInitial.star c
      | WithInitial.of j => hconn (WithInitial.of j) c
  refine (isLocalAlong_resolvedDiagram_iff e.hom (fun l => hconn l c) hD
    (fun l => isHomologyBijective_of_inverse (g := e.inv.app l) (e.hom_inv_id_app l)
      (e.inv_hom_id_app l)) (LanglandsStatement.localSystems X Z).property).2 ?_
  refine LanglandsStatement.isLocalAlong_mappingFibration_schemeDeRham hT X
    (underlyingCone (C.obj c)) Z.property fun B => ?_
  let S' : StrictSemifree k := ⟨tensor ((resolutionAlgebras k).obj B) S₀.obj,
    isSemifree_tensor (isSemifree_semifreeResolution _) S₀.property⟩
  let g : S₀ ⟶ S' := ObjectProperty.homMk (tensorRight _ S₀.obj)
  let c' : Under S₀ := Under.mk g
  let f : c ⟶ c' := Under.homMk g (Category.id_comp g)
  have hg : IsFlatMap f.right.hom :=
    isFlatMap_tensorRight_of_fromGround S₀.obj (isFlatMap_fromGround_resolution B) S₀.property
  let φ : coneFunctor (underlyingCone (C.obj c)) ⟶ C.obj c' := e.inv ≫ C.map f
  have hw : tensorRight _ S₀.obj ≫ ε.app c' = ε.app c ≫ φ.app WithInitial.star :=
    (ε.naturality f).trans (congrArg (ε.app c ≫ ·) (Category.id_comp _).symm)
  refine isLocalAlong_tensorConeInclusion_of_natTrans hT S₀.property
    (underlyingCone (C.obj c)) B rfl φ (ε.app c) (ε.app c') hw hD (fun l => hconn l c')
    (fun l => ?_) (fun l => ?_) Z.property (hloc c')
  · have h := hpush l f hg
    have hu : ∀ l, ε.app c ≫ (coneFunctor (underlyingCone (C.obj c))).map
        (WithInitial.starInitial.to l) ≫ e.inv.app l = (levelUnit ε l).app c := fun l =>
      (congrArg (ε.app c ≫ ·) (e.inv.naturality (WithInitial.starInitial.to l))).trans
        (congrArg (ε.app c ≫ ·) (Category.id_comp _))
    match l with
    | WithInitial.star =>
      rw [← hu] at h
      exact h
    | WithInitial.of j =>
      rw [← hu] at h
      exact h
  · have h := hflat l f hg
    match l with
    | WithInitial.star => exact h
    | WithInitial.of j => exact h

end LanglandsSpectral
