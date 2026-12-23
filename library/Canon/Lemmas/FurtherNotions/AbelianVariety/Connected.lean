import Canon.Lemmas.LanglandsSpectral.SL.ConnectedGeometrically
import Mathlib.AlgebraicGeometry.Group.Smooth
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Connected group schemes

A connected scheme over a field is geometrically connected if it has a rational point. Group schemes
of finite type have the same local structure at all closed points, up to an extension of the field.
So the connected ones are geometrically irreducible.

## Main results

* `FurtherNotions.AbelianVariety.geometricallyConnected_of_comp_eq_id`: schemes with a rational point.
* `FurtherNotions.AbelianVariety.geometricallyIrreducible`: connected group schemes of finite type.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace FurtherNotions.AbelianVariety

section Topology

open TopologicalSpace Set

/-- A connected space is irreducible if every point has an irreducible neighbourhood. -/
theorem irreducibleSpace_of_forall_exists {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (h : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsPreirreducible V) : IrreducibleSpace X := by
  let Z := irreducibleComponent (Classical.arbitrary X)
  have hZ : IsOpen Z := by
    refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
    obtain ⟨V, hV, hxV, hirr⟩ := h x
    refine ⟨V, ?_, hV, hxV⟩
    have h₁ : Z ⊆ closure V :=
      (subset_closure_inter_of_isPreirreducible_of_isOpen
        isIrreducible_irreducibleComponent.isPreirreducible hV ⟨x, hx, hxV⟩).trans
        (closure_mono inter_subset_right)
    have h₂ : closure V = Z := eq_irreducibleComponent hirr.closure h₁
    exact h₂ ▸ subset_closure
  have hu : Z = univ :=
    IsClopen.eq_univ ⟨isClosed_irreducibleComponent, hZ⟩ ⟨_, mem_irreducibleComponent⟩
  have : PreirreducibleSpace X := ⟨hu ▸ isIrreducible_irreducibleComponent.isPreirreducible⟩
  exact ⟨inferInstance⟩

/-- A connected noetherian Jacobson space is irreducible if its homeomorphisms are transitive on the
closed points. -/
theorem irreducibleSpace_of_homogeneous {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    [JacobsonSpace X] [ConnectedSpace X]
    (h : ∀ x ∈ closedPoints X, ∀ y ∈ closedPoints X, ∃ φ : X ≃ₜ X, φ x = y) :
    IrreducibleSpace X := by
  let U : Set X := {x | ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsPreirreducible V}
  have hU : IsOpen U := isOpen_iff_forall_mem_open.2 fun x ⟨V, hV, hxV, h⟩ =>
    ⟨V, fun y hy => ⟨V, hV, hy, h⟩, hV, hxV⟩
  obtain ⟨o, ho, hne, hoZ⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _
    (irreducibleComponent_mem_irreducibleComponents (Classical.arbitrary X))
  obtain ⟨y, hyo, hy⟩ := nonempty_inter_closedPoints hne ho.isLocallyClosed
  have hUu : U = univ := by
    by_contra hne
    obtain ⟨x, hxU, hx⟩ := nonempty_inter_closedPoints (nonempty_compl.2 hne)
      hU.isClosed_compl.isLocallyClosed
    obtain ⟨φ, rfl⟩ := h x hx y hy
    refine hxU ⟨φ ⁻¹' o, ho.preimage φ.continuous, hyo, ?_⟩
    have := (isIrreducible_irreducibleComponent.isPreirreducible.open_subset ho hoZ).image φ.symm
      φ.symm.continuous.continuousOn
    rwa [φ.symm.image_eq_preimage_symm] at this
  exact irreducibleSpace_of_forall_exists fun x => hUu.ge (mem_univ x)

end Topology

variable {K : Type u} [Field K] {X : Scheme.{u}} {f : X ⟶ Spec (.of K)}

/-- The base change of a connected scheme with a rational point to an algebraic extension is
connected. -/
theorem connectedSpace_pullback_of_isAlgebraic [ConnectedSpace X] {x : Spec (.of K) ⟶ X}
    (hx : x ≫ f = 𝟙 _) (L : Type u) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] :
    ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap K L)))) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have : IsIntegralHom g := IsIntegralHom.SpecMap_iff.2 (algebraMap_isIntegral_iff.2 inferInstance)
  let p := pullback.fst f g
  let s : Spec (.of L) ⟶ pullback f g := pullback.lift (g ≫ x) (𝟙 _) (by simp [hx])
  have hs : IsPullback s g p x := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback f g).flip
    rw [pullback.lift_snd, hx]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  have hr : p ⁻¹' Set.range x = Set.range s := by
    rw [← Scheme.Pullback.range_fst, ← hs.isoPullback_hom_fst, Scheme.Hom.comp_base,
      TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.2 hs.isoPullback.hom.surjective,
      Set.image_univ]
  have hs' : p ⁻¹' Set.range x = {s (IsLocalRing.closedPoint L)} := by
    rw [hr]
    exact Set.range_eq_singleton fun t => congrArg s (Subsingleton.elim _ _)
  have key (U : Set ↥(pullback f g)) (hU : IsClopen U) (hne : U.Nonempty) :
      s (IsLocalRing.closedPoint L) ∈ U := by
    have h : p '' U = Set.univ :=
      IsClopen.eq_univ ⟨p.isClosedMap _ hU.1, p.isOpenMap _ hU.2⟩ (hne.image p)
    obtain ⟨z, hz, hzx⟩ := h.ge (Set.mem_univ (x (IsLocalRing.closedPoint K)))
    have : z ∈ p ⁻¹' Set.range x := ⟨_, hzx.symm⟩
    rw [hs'] at this
    exact this ▸ hz
  have : Nonempty ↥(pullback f g) := ⟨s (IsLocalRing.closedPoint L)⟩
  have : PreconnectedSpace ↥(pullback f g) := by
    rw [preconnectedSpace_iff_clopen]
    intro U hU
    by_contra! h
    exact key Uᶜ hU.compl (Set.nonempty_compl.2 h.2) (key U hU h.1)
  exact ⟨inferInstance⟩

/-- The base change to a field is the image of that to a larger field. -/
theorem exists_surjective {L L' : Type u} [Field L] [Field L'] [Algebra K L] [Algebra K L']
    [Algebra L L'] [IsScalarTower K L L'] {Z : Scheme.{u}} {p : Z ⟶ X} {q : Z ⟶ Spec (.of L)}
    (h : IsPullback p q f (Spec.map (CommRingCat.ofHom (algebraMap K L)))) :
    ∃ r : pullback f (Spec.map (CommRingCat.ofHom (algebraMap K L'))) ⟶ Z, Surjective r := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap L L'))
  have hg : Spec.map (CommRingCat.ofHom (algebraMap K L')) =
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have : IsPullback (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K L'))))
      (pullback.snd _ _) f (g ≫ Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
    rw [← hg]
    exact .of_hasPullback _ _
  exact ⟨_, MorphismProperty.of_isPullback (IsPullback.of_right' this h).flip
    ⟨Function.surjective_to_subsingleton _⟩⟩

/-- A connected scheme with a rational point is geometrically connected. -/
theorem geometricallyConnected_of_comp_eq_id [ConnectedSpace X] {x : Spec (.of K) ⟶ X}
    (hx : x ≫ f = 𝟙 _) : GeometricallyConnected f := by
  refine ⟨geometrically_iff_of_commRing.2 fun L _ _ Z p q h => ?_⟩
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let g := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have := connectedSpace_pullback_of_isAlgebraic hx (AlgebraicClosure K)
  have := LanglandsSpectral.geometricallyConnected_of_isAlgClosed (pullback.snd f g)
  have hg : Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure L))) =
      Spec.map (CommRingCat.ofHom i.toRingHom) ≫ g := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun j => Spec.map (CommRingCat.ofHom j)) i.comp_algebraMap.symm
  have hp : IsPullback (pullback.fst f (Spec.map (CommRingCat.ofHom
      (algebraMap K (AlgebraicClosure L))))) (pullback.snd _ _) f
      (Spec.map (CommRingCat.ofHom i.toRingHom) ≫ g) := by
    rw [← hg]
    exact .of_hasPullback _ _
  have : ConnectedSpace ↥(pullback f
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure L))))) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _
      (IsPullback.of_right' hp (IsPullback.of_hasPullback f g))
  obtain ⟨r, hr⟩ := exists_surjective (L' := AlgebraicClosure L) h
  exact r.surjective.connectedSpace r.continuous

section Group

open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

/-- Right translations are transitive on the points of a group object. -/
theorem comp_mulRight_hom {C : Type*} [Category* C] [CartesianMonoidalCategory C] {G : C} [GrpObj G]
    (x y : 𝟙_ C ⟶ G) : x ≫ (GrpObj.mulRight (x⁻¹ * y)).hom = y := by
  rw [show (GrpObj.mulRight (x⁻¹ * y)).hom = 𝟙 G * (toUnit G ≫ (x⁻¹ * y)) from rfl,
    MonObj.comp_mul, Category.comp_id, ← Category.assoc, toUnit_unique (x ≫ toUnit G) (𝟙 _),
    Category.id_comp, mul_inv_cancel_left]

set_option backward.isDefEq.respectTransparency false in
/-- Translations are transitive on the closed points of a group scheme over an algebraically closed
field. -/
theorem exists_homeomorph_apply_eq [IsAlgClosed K] (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    [GrpObj (Over.mk f)] {x y : X} (hx : x ∈ closedPoints X) (hy : y ∈ closedPoints X) :
    ∃ φ : X ≃ₜ X, φ x = y := by
  let x' : 𝟙_ _ ⟶ Over.mk f := Over.homMk (pointOfClosedPoint f x hx) (by simp)
  let y' : 𝟙_ _ ⟶ Over.mk f := Over.homMk (pointOfClosedPoint f y hy) (by simp)
  refine ⟨(GrpObj.mulRight (x'⁻¹ * y')).hom.left.homeomorph, ?_⟩
  have h := congr(($(comp_mulRight_hom x' y')).left (IsLocalRing.closedPoint K))
  simpa [x', y'] using h

/-- A connected group scheme of finite type over an algebraically closed field is irreducible. -/
theorem irreducibleSpace_of_isAlgClosed [IsAlgClosed K] (f : X ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [QuasiCompact f] [GrpObj (Over.mk f)] [ConnectedSpace X] :
    IrreducibleSpace X := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  exact irreducibleSpace_of_homogeneous fun x hx y hy => exists_homeomorph_apply_eq f hx hy

/-- A connected group scheme of finite type over a field is geometrically irreducible. -/
theorem geometricallyIrreducible (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [QuasiCompact f]
    [GrpObj (Over.mk f)] [ConnectedSpace X] : GeometricallyIrreducible f := by
  have : GeometricallyConnected f :=
    geometricallyConnected_of_comp_eq_id (x := (η : 𝟙_ _ ⟶ Over.mk f).left) (Over.w _)
  refine ⟨geometrically_iff_of_commRing.2 fun L _ _ Z p q h => ?_⟩
  let g := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure L)))
  let : GrpObj (Over.mk (pullback.snd f g)) := Over.grpObjMkPullbackSnd
  have := irreducibleSpace_of_isAlgClosed (pullback.snd f g)
  obtain ⟨r, hr⟩ := exists_surjective (L' := AlgebraicClosure L) h
  have := (IrreducibleSpace.isIrreducible_univ ↥(pullback f g)).image r r.continuous.continuousOn
  rw [Set.image_univ, Set.range_eq_univ.2 r.surjective] at this
  exact (irreducibleSpace_def Z).2 this

/-- A connected group variety is geometrically integral. -/
theorem geometricallyIntegral (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [QuasiCompact f]
    [GeometricallyReduced f] [GrpObj (Over.mk f)] [ConnectedSpace X] : GeometricallyIntegral f :=
  have := geometricallyIrreducible f
  .of_geometricallyReduced_of_geometricallyIrreducible f

end Group

end FurtherNotions.AbelianVariety
