import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameDiscrete
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.SingularSupport.SupportedRetract
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SemilinearLift
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.LanglandsTheory.PerverseShift
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Point

/-!
# The values of crystals on the point

A smooth domain of dimension zero over an algebraically closed field is the field, so the values of
a crystal on the point at its charts have homology in the same degrees.

## Main results

* `LanglandsStatement.isHomologyBijective_ground`: algebras of charts of dimension zero.
* `LanglandsStatement.valueVanishes_point_iff`: the values at two charts of the point.
* `LanglandsStatement.mem_perverseCoconnective_point_iff`: the coconnective part.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat CommDGAlgCat

noncomputable section

/-- Isomorphic modules have vanishing homology in the same degrees. -/
theorem MainEquivalence.PerverseExamples.homologyVanishes_of_iso {k : Type u} [Field k] [CharZero k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {x y : (moduleCategory R) _⦋0⦌}
    (e : hoObj x ≅ hoObj y) {n : ℤ} (hx : (moduleOf R x).toDGModule.HomologyVanishes n) :
    (moduleOf R y).toDGModule.HomologyVanishes n := by
  obtain ⟨g, h, hgh⟩ := exists_maps_of_retract
    ({ i := e.inv, r := e.hom, retract := e.inv_hom_id } : Retract (hoObj y) (hoObj x))
  exact hx.of_maps g h hgh

/-- Over an algebraically closed field a domain of finite type and dimension zero is the field. -/
theorem IsAlgClosed.bijective_algebraMap_of_ringKrullDim {k R : Type*} [Field k] [IsAlgClosed k]
    [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [IsDomain R] (h : ringKrullDim R = 0) :
    Function.Bijective (algebraMap k R) := by
  have : Ring.KrullDimLE 0 R := by
    rw [Ring.krullDimLE_iff, h]
    rfl
  have hf : IsField R := Ring.KrullDimLE.isField_of_isDomain
  have : Module.Finite k R := by
    let := hf.toField
    exact finite_of_finite_type_of_isJacobsonRing k R
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

namespace LanglandsStatement

variable {k : Type u} [Field k]

/-- A map from the ground algebra to a smooth integral algebra of dimension zero is bijective on
homology. -/
theorem isHomologyBijective_ground [IsAlgClosed k] {A : CommDGAlgCat.{u} k}
    (hA : IsSmoothIntegralOfDimension A 0) (φ : groundAlgebra k ⟶ A) : IsHomologyBijective φ := by
  have := hA.isDomain
  have := hA.smooth
  refine isHomologyBijective_of_degree_zero φ (fun q hq x hx _ => ⟨0, ?_⟩) (fun q hq x hx hd => ?_)
    ?_
  · rw [map_zero]
    exact (eq_zero_of_mem_groundDeg k hq hx).symm
  · have := hA.discrete q hq
    obtain ⟨w, -, e⟩ := (toHomologyModule_eq_zero_iff _).1
      (Subsingleton.elim (toHomologyModule A q ⟨x, hx, hd⟩) 0)
    exact ⟨w, e⟩
  · let e := zeroHomologyGroundEquiv k
    have h' : ⇑(zeroHomologyMap φ) = algebraMap k A.zeroHomology ∘ e := by
      funext x
      obtain ⟨c, rfl⟩ := e.symm.surjective x
      have hc : c = algebraMap k k c := rfl
      simp only [Function.comp, AlgEquiv.apply_symm_apply]
      rw [hc, AlgEquiv.commutes, AlgHom.commutes]
      rfl
    rw [h']
    exact (IsAlgClosed.bijective_algebraMap_of_ringKrullDim hA.dimension).comp e.bijective

variable [CharZero k]

/-- The value of a crystal at a dg point, as a tuple of one module. -/
theorem tupleOf_sectionValue_eq {X : ClassicalPrestack k}
    (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) :
    tupleOf (Prestack.sectionValue X.deRham F y) = Prestack.valueTuple X.deRham F y := by
  rw [Prestack.sectionValue_eq_underlyingEvaluation]
  rfl

omit [CharZero k] in
/-- The tuple of a module has vanishing homology where the module has. -/
theorem moduleOf_vanishes_iff {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (x : (moduleCategory R) _⦋0⦌) (n : ℤ) :
    (∀ i, ((tupleOf ((moduleCategoryIncl R).app _ x)).obj i).toDGModule.HomologyVanishes n) ↔
      (moduleOf R x).toDGModule.HomologyVanishes n := by
  rw [tupleOf_moduleCategoryIncl]
  exact ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

section Edges

variable [IsAlgClosed k] {X : ClassicalPrestack k}
  (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)
  {y y' : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y y')

include e

/-- Along an edge from a dg point over the field to a chart of dimension zero the homology of the
value of a crystal does not change. -/
theorem exists_homology_ground
    (h₀ : (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex (groundSemifree k))
    (hy : IsSmoothQuasiFiniteChart X 0 y') :
    ∃ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : groundAlgebra k ⟶ S.1)
      (M : SemifreeModule (groundAlgebra k).obj) (N : SemifreeModule S.1.obj),
      tupleOf (Prestack.sectionValue _ F y) = oneTuple (groundSemifree k) M ∧
      tupleOf (Prestack.sectionValue _ F y') = oneTuple S N ∧
      Function.Bijective (zeroHomologyMap φ) ∧
      ∀ n, ∃ g : M.toDGModule.homology n →ₛₗ[(zeroHomologyMap φ).toRingHom]
        N.toDGModule.homology n, Function.Bijective g := by
  obtain ⟨S, hS⟩ : ∃ S, (Prestack.dgPoints.algebra X.deRham).app _ y' =
    algebraVertex S := ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq (R := groundSemifree k) (S := S)
    ((e.map (Prestack.dgPoints.algebra X.deRham)).ofEq h₀ hS)
  have hA := hy.1
  rw [hS] at hA
  have hb : IsHomologyBijective φ := isHomologyBijective_ground hA φ
  have hb₀ := bijective_zeroHomologyMap_of_isHomologyBijective hb
  obtain ⟨M, N, hM, hN, h⟩ := Prestack.exists_homology_baseChange F e
    (isFlatMap_of_isHomologyBijective hb) hφ.symm
  refine ⟨S, φ, M, N, (tupleOf_sectionValue_eq F y).trans hM,
    (tupleOf_sectionValue_eq F y').trans hN, hb₀, fun n => ?_⟩
  obtain ⟨g, hg⟩ := h n
  exact ⟨g, hg.bijective hb₀⟩

/-- Along such an edge the value of a crystal has homology in the same degrees. -/
theorem valueVanishes_ground_iff
    (h₀ : (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex (groundSemifree k))
    (hy : IsSmoothQuasiFiniteChart X 0 y') (n : ℤ) :
    ValueVanishes X F y' n ↔ ValueVanishes X F y n := by
  obtain ⟨S, φ, M, N, hM, hN, -, h⟩ := exists_homology_ground F e h₀ hy
  obtain ⟨g, hg⟩ := h n
  unfold ValueVanishes
  rw [hM, hN]
  have hone : ∀ {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (P : SemifreeModule R.1.obj),
      (∀ a, ((oneTuple R P).obj a).toDGModule.HomologyVanishes n) ↔
        Subsingleton (P.toDGModule.homology n) := fun P =>
    Iff.trans ⟨fun h => h (0 : Fin 1), fun h _ => h⟩ (DGModule.homologyVanishes_iff_subsingleton n)
  exact (hone N).trans ((Equiv.ofBijective g hg).subsingleton_congr.symm.trans
    (hone (R := groundSemifree k) M).symm)

end Edges

variable [IsAlgClosed k]
  (F : (Prestack.QCoh (affineSpacePrestack k 0).deRham : SSet.{u + 1}) _⦋0⦌)
  {y y' : (Prestack.dgPoints (affineSpacePrestack k 0).deRham : SSet.{u + 1}) _⦋0⦌}

omit [IsAlgClosed k] in
/-- A dg point of the point over the field has edges to all dg points. -/
theorem nonempty_edge_point (h₀ : (Prestack.dgPoints.algebra (affineSpacePrestack k 0).deRham).app
    _ y = algebraVertex (groundSemifree k)) : Nonempty (SSet.Edge y y') :=
  ((Prestack.isStronglyInitial_dgPoint_iff _ (trivialFibrations_deRham_affineSpace_zero k) y).1
    (h₀ ▸ isStronglyInitial_groundSemifree k)).nonempty_edge y'

/-- The values of a crystal on the point at two charts have homology in the same degrees. -/
theorem valueVanishes_point_iff (hy : IsSmoothQuasiFiniteChart (affineSpacePrestack k 0) 0 y)
    (hy' : IsSmoothQuasiFiniteChart (affineSpacePrestack k 0) 0 y') (n : ℤ) :
    ValueVanishes (affineSpacePrestack k 0) F y n ↔
      ValueVanishes (affineSpacePrestack k 0) F y' n := by
  obtain ⟨y₀, h₀, -⟩ := Prestack.exists_isEquivalence_vect
    (isCoCartesianFibration_moduleFamilyProj k) _ (trivialFibrations_deRham_affineSpace_zero k)
  obtain ⟨e⟩ := nonempty_edge_point (y' := y) h₀
  obtain ⟨e'⟩ := nonempty_edge_point (y' := y') h₀
  exact (valueVanishes_ground_iff F e h₀ hy n).trans (valueVanishes_ground_iff F e' h₀ hy' n).symm

variable {F}

/-- **A crystal on the point is coconnective exactly when its cohomology is in degrees at least
zero.** -/
theorem mem_perverseCoconnective_point_iff
    (hy : IsSmoothQuasiFiniteChart (affineSpacePrestack k 0) 0 y) :
    F ∈ perverseCoconnective (affineSpacePrestack k 0) ↔
      ∀ n > 0, ValueVanishes (affineSpacePrestack k 0) F y n := by
  refine ⟨fun h n hn => h 0 y hy n (by simpa [excludedDegrees] using hn), fun h d w hw n hn => ?_⟩
  obtain rfl : d = 0 := Nat.le_zero.1 (LanglandsTheory.dimension_le_of_chart_affineSpace hw)
  exact (valueVanishes_point_iff F hw hy n).2 (h n (by simpa [excludedDegrees] using hn))

end LanglandsStatement

end
