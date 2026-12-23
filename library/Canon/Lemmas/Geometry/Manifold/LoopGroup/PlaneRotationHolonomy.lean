/-
The plane as the holonomy manifold of itself, and a trivial action of the circle with a moving
moment map.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.OneParameter
import Canon.Lemmas.Geometry.Manifold.LoopGroup.PlaneRotationLoopSpace
import Canon.Lemmas.Manifold.CircleVelocity
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Plane models

The loops of a finite group are constant, so the plane is the holonomy manifold of itself. With
the circle acting trivially, the area form and the map `v ↦ exp (i v₀)` meet every axiom of a
quasi-Hamiltonian space but the moment map condition.

## Main results

* `LieGroup.PlaneRotation.isHolonomyManifold_id`.
* `LieGroup.PlaneRotation.loopConnectionForm_eq_zero`.
* `LieGroup.PlaneRotation.mfderiv_circleExp_fst_ne_zero`.
-/

open Function
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup.PlaneRotation

attribute [local instance] rotCharts lieGroup_rot

variable {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- The only connection of a finite group has trivial holonomy. -/
theorem loopHolonomy_rot (A : LoopConnection (EuclideanSpace ℝ (Fin 0)) s) :
    (loopHolonomy A 1 : Rot) = 1 := by
  have : Subsingleton (LoopConnection (EuclideanSpace ℝ (Fin 0)) s) :=
    LoopGauge.subsingleton_vec _
  rw [Subsingleton.elim A (SobolevCircle.Vec.const (1 : ℝ)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 0) (fun _ : ℝ => (1 : Rot)) 0 (1 : ℝ)))]
  exact (existsUnique_isHolonomy.choose_spec.1).apply_const contMDiff_const
    (fun _ _ => (mul_one 1).symm) rfl 1

/-- The two-form of the connections of a finite group vanishes. -/
theorem loopConnectionForm_eq_zero (m : OrthogonalStructure (𝓡 0) Rot) :
    loopConnectionForm (s := s) m = 0 := funext fun A => by
  have : Subsingleton (LoopConnection (EuclideanSpace ℝ (Fin 0)) s) :=
    LoopGauge.subsingleton_vec _
  ext v
  exact (loopConnectionForm (s := s) m A).map_coord_zero 0
    (Subsingleton.elim (α := LoopConnection (EuclideanSpace ℝ (Fin 0)) s) _ _)

variable [MulAction Rot Plane] (hact : ∀ g : Rot, ∃ L : Plane →L[ℝ] Plane,
  (∀ v, g • v = L v) ∧ ∀ ε, Manifold.pullback (𝓡 2) (𝓡 2) L (area ε) = area ε)
include hact

/-- The plane is the holonomy manifold of itself, the projection being the identity. -/
theorem isHolonomyManifold_id {ε : ℝ} (hε : ε ≠ 0) :
    letI := MulAction.compHom Plane (SobolevLoop.evalHom (E := EuclideanSpace ℝ (Fin 0))
      (G := Rot) (s := s) (0 : AddCircle (1 : ℝ)))
    IsHolonomyManifold (𝓡 2) (𝓡 2) rotForm (area ε)
      (fun _ : Plane => (0 : LoopConnection (EuclideanSpace ℝ (Fin 0)) s))
      (fun _ : Plane => (1 : Rot)) id := by
  let := MulAction.compHom Plane (SobolevLoop.evalHom (E := EuclideanSpace ℝ (Fin 0))
      (G := Rot) (s := s) (0 : AddCircle (1 : ℝ)))
  refine ⟨isHamiltonianLoopSpace hact hε, surjective_id, contMDiff_id, fun x => ?_,
    fun x y => ⟨fun h => ⟨1, one_mem _, (one_smul _ x).trans h⟩, ?_⟩, fun γ x => rfl,
    fun x => (loopHolonomy_rot _).symm⟩
  · rw [mfderiv_id]
    exact fun v => ⟨v, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    show x = SobolevLoop.evalHom (0 : AddCircle (1 : ℝ)) γ • x
    rw [MonoidHom.mem_ker.1 hγ, one_smul]

omit hact [MulAction Rot Plane] in
/-- The first coordinate moves the value in the circle. -/
theorem mfderiv_circleExp_fst_ne_zero (p : Plane) :
    mfderiv (𝓡 2) (𝓡 1) (fun v : Plane => Circle.exp (v 0)) p ≠ 0 := fun h => by
  have hl : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (fun v : Plane => v 0) p :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contMDiff.mdifferentiableAt (n := ∞) (by simp))
  have hv : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (p 0) :=
    Manifold.mdifferentiableAt_circleExp _
  have hc := mfderiv_comp_apply (I'' := 𝓡 1) (g := Circle.exp) (f := fun v : Plane => v 0) p hv hl
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hl' : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun v : Plane => v 0) p =
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :=
    ContinuousLinearMap.mfderiv_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  rw [hl', show Circle.exp ∘ (fun v : Plane => v 0) = fun v : Plane => Circle.exp (v 0) from rfl,
    h] at hc
  refine Manifold.circleExpVelocity_ne_zero (p 0) ?_
  have h1 := Manifold.mfderiv_circleExp_apply (p 0) 1
  rw [one_smul] at h1
  refine h1.symm.trans (Eq.trans ?_ hc.symm)
  refine congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (p 0)) ?_
  show (1 : ℝ) = (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0
  simp

end LieGroup.PlaneRotation

end
