import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Existence
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.SingularSupport.AnnihilatesImageAt
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpotentPoints

/-!
# The zero section lies in the global nilpotent cone

The whole group is a parabolic subgroup of itself as soon as it has a Borel subgroup, and a point
of the zero section of the singularities is in the kernel of every singular codifferential.
So the zero section lies in the global nilpotent cone, and perfect objects have nilpotent
singular support.

## Main results

* `DerivedGeometry.isInducedClassifyingMap_id`: the identity is induced by the identity.
* `LanglandsStatement.zeroSectionLocus_subset_nilpotentSupport`: the zero section is nilpotent.
* `LanglandsStatement.zeroSectionLocus_subset_nilpotentSupport_of_smooth`: so it is for a smooth
  group in characteristic zero, which has a Borel subgroup.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  DerivedGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The map of classifying prestacks of the identity is the identity. -/
theorem classifyingPointsMap_id :
    classifyingPointsMap (BialgHom.id k H) = 𝟙 (classifyingPoints k H) :=
  Over.OverMorphism.ext rfl

/-- The identity of a classifying stack is induced by the identity of the group. -/
theorem isInducedClassifyingMap_id {Z : Prestack k} (η : classifyingPoints k H ⟶ Z.obj) :
    IsInducedClassifyingMap (BialgHom.id k H) η η (𝟙 Z) := by
  have : SSet.InnerFibration Z.proj := SSet.leftFibrations.innerFibration Z.property
  rw [IsInducedClassifyingMap, classifyingPointsMap_id]
  simp only [ObjectProperty.FullSubcategory.id_hom, Over.id_left, Category.comp_id,
    Category.id_comp]
  refine InfinityCat.areNaturallyEquivalentOver_of_transformation (fst _ Δ[1] ≫ η.left)
    (by rw [SSet.ι₀_fst_assoc]) (by rw [SSet.ι₁_fst_assoc]) (Category.assoc _ _ _) fun v => ?_
  exact InfinityCat.isInvertibleEdge_of_edge_eq (f := SSet.Edge.id (η.left.app _ v))
    (InfinityCat.component_fst_comp η.left v).symm (InfinityCat.isInvertibleEdge_id _)

/-- The edge of the identity of an algebra is degenerate. -/
theorem algebraEdge_id_edge (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (algebraEdge (𝟙 R.1)).edge = (SSet.Edge.id (algebraVertex R)).edge := by
  have h : algebraMapHom (R := R) (S := R) (𝟙 R.1) = 𝟙 (show (semifreeAlgebras k).Obj from R) :=
    Subtype.ext (NatTrans.ext (funext fun _ => CommDGAlgCat.tensorMap_id))
  rw [algebraEdge, h]
  let R' : (semifreeAlgebras k).Obj := R
  exact congrArg SSet.Edge.edge ((congrArg
    (fun e : SSet.Edge (nerveEquiv.symm R') (nerveEquiv.symm R') =>
      e.map (CoherentNerve.ofNerve (semifreeAlgebras k).Obj))
    (nerve.edgeMk_id R')).trans (SSet.Edge.map_id _ _))

end DerivedGeometry

namespace LanglandsStatement

open DerivedGeometry.Prestack

variable {k : Type u} [Field k] [IsAlgClosed k]
  (X : Over (Spec (CommRingCat.of k))) {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k}

omit [IsAlgClosed k] in
/-- Composition with the identity is the identity of the local systems. -/
theorem localSystemsMap_id : localSystemsMap X (𝟙 Z) = 𝟙 (localSystems X Z) :=
  ObjectProperty.hom_ext _ <| Over.OverMorphism.ext <| NatTrans.ext <| funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ =>
      congrArg (InfinityCat.MappingSimplex.mk _) (Category.comp_id _)

/-- The points of the zero section of the singularities are nilpotent. -/
theorem zeroSectionLocus_subset_nilpotentPoints {η : classifyingPoints k H ⟶ Z.obj}
    (hη : IsClassifyingStack k H η)
    (hB : ∃ J : Ideal H, Minimal (fun I : Ideal H =>
      HopfAlgebra.IsOppositeBorelPair.IsSmoothConnected k I ∧
        Group.IsSolvable (HopfAlgebra.pointsOn k I)) J)
    (y : (smoothPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) :
    DG.zeroSectionLocus (algebraOf ((smoothPoints.algebra (localSystems X Z)).app _ y)).1 ⊆
      nilpotentPoints X H η y := by
  intro p hp
  obtain ⟨J, hJ⟩ := hB
  have hid : (dgPointsMap (localSystemsMap X (𝟙 Z))).app _ y.1 = y.1 := by
    rw [localSystemsMap_id]
    exact Subtype.ext rfl
  let R := algebraOf ((smoothPoints.algebra (localSystems X Z)).app _ y)
  obtain ⟨x, hx⟩ := DG.exists_annihilatesImage_of_mem_zeroSectionLocus (𝟙 R.1) hp
    (q := PrimeSpectrum.comap (algebraMap _ _) p) (by rw [CommDGAlgCat.zeroHomologyMap_id]; rfl)
  refine ⟨H, inferInstance, inferInstance, BialgHom.id k H, Z, η, 𝟙 Z,
    ⟨fun a => ⟨a, rfl⟩, J, hJ, fun a ha => ?_⟩, hη, isInducedClassifyingMap_id η, y,
    (SSet.Edge.id y.1).ofEq rfl hid.symm, 𝟙 R.1, x, ?_, hx⟩
  · obtain rfl : a = 0 := ha
    exact zero_mem J
  · have hv : algebraVertex R = (dgPoints.algebra (localSystems X Z)).app _ y.1 :=
      (CoherentNerve.eq_vertexOf_obj
        ((dgPoints.algebra (localSystems X Z)).app _ y.1)).symm
    rw [algebraEdge_id_edge, SSet.Edge.id_edge, hv]
    refine (SSet.σ_naturality_apply (dgPoints.algebra (localSystems X Z)) (n := 0) 0 y.1).trans ?_
    exact congrArg ((dgPoints.algebra (localSystems X Z)).app _) (SSet.Edge.id_edge _).symm

/-- **The zero section of the singularities lies in the global nilpotent cone.** -/
theorem zeroSectionLocus_subset_nilpotentSupport {η : classifyingPoints k H ⟶ Z.obj}
    (hη : IsClassifyingStack k H η)
    (hB : ∃ J : Ideal H, Minimal (fun I : Ideal H =>
      HopfAlgebra.IsOppositeBorelPair.IsSmoothConnected k I ∧
        Group.IsSolvable (HopfAlgebra.pointsOn k I)) J)
    (y : (smoothPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) :
    DG.zeroSectionLocus (algebraOf ((smoothPoints.algebra (localSystems X Z)).app _ y)).1 ⊆
      nilpotentSupport X H η y :=
  (zeroSectionLocus_subset_nilpotentPoints X hη hB y).trans nilpotentPoints_subset

/-- **For a smooth group in characteristic zero, such as a reductive one, the zero section lies in
the global nilpotent cone.** -/
theorem zeroSectionLocus_subset_nilpotentSupport_of_smooth [CharZero k] (hH : Algebra.Smooth k H)
    {η : classifyingPoints k H ⟶ Z.obj} (hη : IsClassifyingStack k H η)
    (y : (smoothPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) :
    DG.zeroSectionLocus (algebraOf ((smoothPoints.algebra (localSystems X Z)).app _ y)).1 ⊆
      nilpotentSupport X H η y :=
  have := hH
  zeroSectionLocus_subset_nilpotentSupport X hη
    (HopfAlgebra.exists_minimal_isSmoothConnected_isSolvable k H) y

end LanglandsStatement

end
