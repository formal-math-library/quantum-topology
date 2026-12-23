/-
Empty surfaces, fillings and diagrams.
-/
import Canon.Lasagna.HomologyClass
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant

/-!
# Empty surfaces and fillings

The surface without points, the filling without balls and without surface, a filling by balls
alone, and the diagram without balls and without surface.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The surface without points, as a type. -/
def EmptySurface : Type := PEmpty.{1}

instance : IsEmpty EmptySurface := inferInstanceAs (IsEmpty PEmpty.{1})

instance : TopologicalSpace EmptySurface := inferInstanceAs (TopologicalSpace PEmpty.{1})

instance : DiscreteTopology EmptySurface := ⟨rfl⟩

instance : ChartedSpace (EuclideanHalfSpace 2) EmptySurface := ChartedSpace.empty _ _

/-- The orientation of the surface without points. -/
def emptySurfaceOrientation : Manifold.Orientation (𝓡∂ 2) EmptySurface where
  toFun := isEmptyElim
  locally_const := isEmptyElim

/-- The surface without points. -/
def Surface.empty [IsManifold I ∞ W] [T2Space W] : Surface I W where
  carrier := ∅
  boundary := ∅
  frames := ∅
  normal := ∅
  exists_parametrization' := by
    refine ⟨EmptySurface, inferInstance, inferInstance, inferInstance, inferInstance,
      IsManifold.empty _, emptySurfaceOrientation, isEmptyElim, isEmptyElim,
      fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
      (Set.range_eq_empty _).symm, by simp [Set.eq_empty_of_isEmpty],
      (Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_).symm, (Set.range_eq_empty _).symm⟩
    obtain ⟨s, -⟩ := hp
    exact isEmptyElim s

variable [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}

@[simp] theorem OrientedFramedLink.carrier_empty :
    (OrientedFramedLink.empty I W).carrier = ∅ :=
  Set.image_empty _

/-- The empty link in the 3-sphere. -/
abbrev SphereLink.empty : SphereLink :=
  OrientedFramedLink.empty (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- Disjoint balls with empty links and no surface. -/
def Filling.balls {ι : Type} [Finite ι] (b : ι → Ball o)
    (hb : Pairwise fun i j => Disjoint (b i).image (b j).image) :
    Filling o (OrientedFramedLink.empty I W) fun _ : ι => SphereLink.empty where
  ball := b
  surface := Surface.empty
  disjoint' := hb
  inter_image' i := by simp [Surface.empty]
  crosses' i := ⟨by simp [Surface.empty], fun v hv => hv.elim,
    by simp [OrientedFramedLink.empty]⟩
  inter_boundary' := by simp [Surface.empty]
  crosses_boundary' v hv := hv.elim
  framing_boundary' := Set.empty_subset _
  boundary_eq' := by simp [Surface.empty]

/-- The filling without balls and without surface. -/
def Filling.empty : Filling o (OrientedFramedLink.empty I W) (Fin.elim0 : Fin 0 → SphereLink) where
  ball := Fin.elim0
  surface := Surface.empty
  disjoint' := fun i => i.elim0
  inter_image' i := i.elim0
  crosses' i := i.elim0
  inter_boundary' := by simp [Surface.empty]
  crosses_boundary' v hv := hv.elim
  framing_boundary' := Set.empty_subset _
  boundary_eq' := by simp [Surface.empty]

/-- The diagram without balls and without surface. -/
def Diagram.empty : Diagram (Fin.elim0 : Fin 0 → SphereLink) SphereLink.empty where
  ball := Fin.elim0
  surface := Surface.empty
  disjoint' := fun i => i.elim0
  inter_image' i := i.elim0
  crosses' i := i.elim0
  image_subset' i := i.elim0
  carrier_subset' := Set.empty_subset _
  crosses_standard' := ⟨by simp [Surface.empty], fun v hv => hv.elim,
    by simp [OrientedFramedLink.empty]⟩
  boundary_eq' := by simp [Surface.empty]

/-- The ball of radius `r` about `c` in `ℝ⁴`. -/
def Ball.affine (c : EuclideanSpace ℝ (Fin 4)) (r : ℝ) (hr : 0 < r) :
    Ball (Manifold.Orientation.euclidean 4) where
  toFun p := c + r • p
  exists_open' := by
    have hd : ∀ p : EuclideanSpace ℝ (Fin 4),
        HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) => c + r • q)
          (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) p :=
      fun p => ((hasFDerivAt_id p).const_smul r).const_add c
    refine ⟨Set.univ, isOpen_univ, Set.subset_univ _,
      (contDiff_const.add (contDiff_id.const_smul r)).contMDiff.contMDiffOn,
      fun p _ q _ h => smul_right_injective _ hr.ne' (add_left_cancel h), fun p _ => ?_,
      fun _ _ => BoundarylessManifold.isInteriorPoint⟩
    refine ⟨LinearEquiv.smulOfNeZero ℝ _ r hr.ne', fun v => ?_, ?_⟩
    · rw [mfderiv_eq_fderiv, (hd p).fderiv]
      rfl
    · change _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4)) (finCongr _)
        (_root_.Orientation.map _ (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 4)) r hr.ne')
          _) = _
      have key : ∀ x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
          (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))),
          _root_.Orientation.map _
            (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 4)) r hr.ne') x = x := fun x => by
        refine (Orientation.map_eq_iff_det_pos x _ (Fintype.card_fin _)).2 ?_
        have e : ((LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 4)) r hr.ne' :
            EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) :
            EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
            r • LinearMap.id := rfl
        rw [e, LinearMap.det_smul, LinearMap.det_id, mul_one]
        positivity
      exact congrArg (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4)) (finCongr _)) (key _)

end Lasagna

end
