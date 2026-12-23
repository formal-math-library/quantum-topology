import Canon.Lemmas.LanglandsTheory.Sections.Fibres.KeptPositions
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.ScalarPositions
import Canon.Lemmas.LanglandsTheory.Sections.PointPullback
import Canon.Lemmas.LanglandsSpectral.TORI.HasSections

/-!
# Fibrewise right adjoints over tuples without points, from the module

A tuple without points has scalar colours and the module without labels.  At the scalars the
spectral spaces are those of the point, so pullback from the point has on the fibre over the tuple
a right adjoint, with counit invertible on scalars, as soon as it has one at the module.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main results

* `LanglandsTheory.Sections.exists_fibreRightAdjoint_of_module`: the right adjoint.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory SSet
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Sections

/-- A position of a tuple gives its identity operation. -/
theorem positionOperation_eq_identity {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}}
    (σ₀ : ComposableArrows O 0) (r : Fin (π.obj (σ₀.obj 0)).card) :
    positionOperation σ₀ r = Operation.identity (σ₀.obj 0) r :=
  congrArg (fun h : σ₀.obj 0 ⟶ σ₀.obj 0 => (⟨σ₀.obj 0, σ₀.obj 0, h, r⟩ : Operation π))
    ((constantChain σ₀ 0).map_id 0)

/-- The module position of an object. -/
abbrev modulePosition (Y : HeckeActionOperad.{u + 1}) :
    Fin (HeckeActionOperad.toFinPtd.obj Y).card :=
  (Fin.natAdd Y.points.index.card (Fin.last _) : Fin Y.positions)

/-- A position of an object without colours is a scalar or the module. -/
theorem eq_modulePosition_or_scalar {Y : HeckeActionOperad.{u + 1}}
    (hY : Y.points.index.card = 0) (r : Fin (HeckeActionOperad.toFinPtd.obj Y).card) :
    r = modulePosition Y ∨ ∃ b, r = scalarEmbedding.toFun Y b := by
  have key : ∀ r : Fin Y.positions, r = (modulePosition Y : Fin Y.positions) ∨
      ∃ b, r = (scalarEmbedding.toFun Y b : Fin Y.positions) := by
    intro r
    induction r using Fin.addCases with
    | left a => exact (Fin.cast hY a).elim0
    | right i =>
      induction i using Fin.lastCases with
      | last => exact Or.inl rfl
      | cast b => exact Or.inr ⟨b, rfl⟩
  exact key r

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The map of points of pullback from the point. -/
abbrev toPointMap :
    pullback (localSystemPoints.toAlgebras X W) (toAnimated k) ⟶
      pullback (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k) :=
  dgPointsOverMap (a := (snd _ _ : pointSpaces k ⟶ animatedAlgebras k))
    (localSystemPoints.toPointSpaces X W) (lift_snd _ _)

omit [CharZero k] in
/-- It keeps the operations. -/
theorem toPointMap_operations :
    toPointMap X W ≫ pointOperations k =
      pullback.fst _ _ ≫ localSystemPoints.toOperation X W := by
  rw [toPointMap, dgPointsOverMap, pointOperations, pullback.lift_fst_assoc, Category.assoc,
    lift_fst]

omit [CharZero k] in
/-- It keeps the dg algebras. -/
theorem toPointMap_algebras : toPointMap X W ≫ pointAlgebras k = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

variable [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})] [InnerFibration (moduleFamilyProj k)]

/-- Pullback of sections from the point at a position of a tuple. -/
abbrev positionPullback (σ₀ : ComposableArrows HeckeActionOperad.{u + 1} 0)
    (r : Fin (HeckeActionOperad.toFinPtd.obj (σ₀.obj 0)).card) :
    sectionsQCat (moduleFamilyProj k) (positionBase (pointOperations k) (pointAlgebras k) σ₀ r) ⟶
      sectionsQCat (moduleFamilyProj k)
        (positionBase (pullback.fst _ _ ≫ localSystemPoints.toOperation X W)
          (pullback.snd (localSystemPoints.toAlgebras X W) (toAnimated k)) σ₀ r) :=
  restrictionFunctor (mapPosition σ₀ (toPointMap X W) (toPointMap_operations X W) r)
    (mapPosition_base σ₀ (toPointMap X W) (toPointMap_operations X W) (toPointMap_algebras X W) r)

/-- **The right adjoint on the fibre over a tuple without points, from one at the module.**  Its
counit is invertible on scalars. -/
theorem exists_fibreRightAdjoint_of_module (s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌)
    (hs : IsWithoutPoints s)
    (hmod : ∃ G, Nonempty (InfinityCat.Adjunction
      (positionPullback X W s (modulePosition (s.obj 0))) G)) :
    ∃ (_ : Quasicategory (fibre (pointFamily.proj k) s : SSet.{u + 1}))
    (_ : Quasicategory (fibre (spectralFamily.proj X W) s : SSet.{u + 1}))
    (G : (⟨(fibre (spectralFamily.proj X W) s : SSet.{u + 1}), inferInstance⟩ :
        SSet.QCat.{u + 1}) ⟶
      ⟨(fibre (pointFamily.proj k) s : SSet.{u + 1}), inferInstance⟩)
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk
      (fibreMap (pointFamily.toLocalSystems X W) (pointFamily.toLocalSystems_proj X W) s)) G),
    ∀ y, IsInvertibleEdge
      (((MapEdge.component adj.counit adj.ι₀_counit adj.ι₁_counit y).map (fibre _ _).ι).map
        (toScalarBase X W)) := by
  let σ₀ : ComposableArrows HeckeActionOperad.{u + 1} 0 := s
  have := quasicategory_scalarBase (k := k)
  have := (isCoCartesianFibration_pointFamily k).1
  have := (SpectralFibration.isCoCartesianFibration_spectralFamily X W).1
  have hqP : Quasicategory (fibre (pointFamily.proj k) s : SSet.{u + 1}) :=
    quasicategory_fibre (pointFamily.proj k) s
  have hqS : Quasicategory (fibre (spectralFamily.proj X W) s : SSet.{u + 1}) :=
    quasicategory_fibre (spectralFamily.proj X W) s
  have : Quasicategory (tupleFibre (pointOperations k) (pointAlgebras k) (moduleFamilyProj k) σ₀) :=
    hqP
  have : Quasicategory (tupleFibre (pullback.fst _ _ ≫ localSystemPoints.toOperation X W)
      (pullback.snd (localSystemPoints.toAlgebras X W) (toAnimated k)) (moduleFamilyProj k) σ₀) :=
    hqS
  have hscalar : ∀ b, IsIso (mapPosition σ₀ (toPointMap X W) (toPointMap_operations X W)
      (scalarEmbedding.toFun (σ₀.obj 0) b)) := fun b =>
    isIso_mapPosition_scalar X W σ₀ (toPointMap_operations X W) _
      (⟨σ₀.obj 0, σ₀.obj 0, 𝟙 _, b⟩ : ScalarOperation.{u + 1})
      (positionOperation_eq_identity σ₀ _)
  have hpos : ∀ r, ∃ (G : _ ⟶ _) (adj : InfinityCat.Adjunction (positionPullback X W σ₀ r) G),
      (∃ b, r = scalarEmbedding.toFun (σ₀.obj 0) b) →
        ∀ y, InfinityCat.IsInvertibleEdge
          (MapEdge.component adj.counit adj.ι₀_counit adj.ι₁_counit y) := fun r => by
    by_cases h : ∃ b, r = scalarEmbedding.toFun (σ₀.obj 0) b
    · obtain ⟨b, rfl⟩ := h
      have := hscalar b
      obtain ⟨G, adj, hinv⟩ := exists_adjunction_restriction_of_isIso (q := moduleFamilyProj k)
        (mapPosition σ₀ (toPointMap X W) (toPointMap_operations X W)
          (scalarEmbedding.toFun (σ₀.obj 0) b))
        (mapPosition_base σ₀ (toPointMap X W) (toPointMap_operations X W)
          (toPointMap_algebras X W) _)
      exact ⟨G, adj, fun _ => hinv⟩
    · obtain rfl := (eq_modulePosition_or_scalar hs.1 r).resolve_right h
      obtain ⟨G, ⟨adj⟩⟩ := hmod
      exact ⟨G, adj, fun hb => absurd hb h⟩
  choose G adj hadj using hpos
  obtain ⟨R, A, hA⟩ := exists_adjunction_fibreMap_pullback (moduleFamilyProj k) σ₀
    (toPointMap X W) (toPointMap_operations X W) (toPointMap_algebras X W) G adj
  refine ⟨hqP, hqS, R, A, fun y => ?_⟩
  obtain ⟨e, he, hr⟩ := hA y
  refine (isInvertibleEdge_iff_edge _).2 ?_
  refine Eq.mp (congrArg (SSet.IsInvertibleEdge _)
    (congrArg (fun z => (toScalarBase X W).app _ ((fibre _ _).ι.app _ z)) he.symm)) ?_
  refine isInvertibleEdge_keep_toFibre scalarEmbedding (spectralFamily.scalarColourPoints X W)
    (spectralFamily.scalarColourPoints_toOperation X W) (pullback.lift_snd _ _ _) σ₀ e fun b => ?_
  obtain ⟨z, hz⟩ := hr (scalarEmbedding.toFun (σ₀.obj 0) b)
  rw [hz]
  have := MarkedPair.quasicategory_sectionsOver (q := moduleFamilyProj k) inferInstance
    (positionBase (pullback.fst _ _ ≫ localSystemPoints.toOperation X W)
      (pullback.snd (localSystemPoints.toAlgebras X W) (toAnimated k)) σ₀
      (scalarEmbedding.toFun (σ₀.obj 0) b))
  exact (isInvertibleEdge_iff_edge _).1 (hadj _ ⟨b, rfl⟩ z)

end LanglandsTheory.Sections

end
