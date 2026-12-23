/-
The curvature of a connection on a cylinder, on the slices.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderFrame

/-!
# The curvature of a connection on a cylinder, on the slices

* `FurtherProofs.PropertyP.timeSlice`: the path of the forms on the slices.
* `FurtherProofs.PropertyP.curvature_cylinderFrame_succ_succ`: the curvature of the slices.
* `FurtherProofs.PropertyP.curvature_cylinderFrame_zero_succ`: the mixed part.
-/

open scoped ContDiff Quaternion
open Set Manifold
open InstantonFloer (isLocalFrameOn_cylinderFrame)
namespace FurtherProofs.PropertyP

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  [T2Space N] [CompactSpace N] {f : Fin 3 → (y : N) → TangentSpace I y}
  (hf : IsLocalFrameOn I E ∞ f univ) {A : Fin 4 → ℝ × N → ℍ[ℝ]}
  (hA : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))

include hA

/-- **The mixed part of the curvature** on a cylinder. -/
theorem curvature_cylinderFrame_zero_succ (i : Fin 3) (t : ℝ) (y : N) :
    curvature (isLocalFrameOn_cylinderFrame hf) A 0 i.succ (t, y) =
      deriv (fun s => A i.succ (s, y)) t -
        covDeriv f (fun i y => A i.succ (t, y)) (fun y => A 0 (t, y)) i y := by
  have h : ∀ i, MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) (A i) (t, y) := fun i =>
    (hA i _).mdifferentiableAt (by simp)
  simp only [curvature, extDeriv, frameDeriv_cylinderFrame_zero (h i.succ),
    frameDeriv_cylinderFrame_succ (h 0), structureFunction_cylinderFrame_eq_zero hf (Or.inl rfl),
    zero_smul, Finset.sum_const_zero, sub_zero, covDeriv, Ring.lie_def]
  abel

/-- **The curvature of the slices** of a cylinder. -/
theorem curvature_cylinderFrame_succ_succ (i j : Fin 3) (t : ℝ) (y : N) :
    curvature (isLocalFrameOn_cylinderFrame hf) A i.succ j.succ (t, y) =
      curvature hf (fun i y => A i.succ (t, y)) i j y := by
  have h : ∀ i, MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) (A i) (t, y) := fun i =>
    (hA i _).mdifferentiableAt (by simp)
  simp only [curvature, extDeriv, frameDeriv_cylinderFrame_succ (h _), Fin.sum_univ_succ (n := 3),
    structureFunction_cylinderFrame_time hf, structureFunction_cylinderFrame_succ hf, zero_smul,
    zero_add]

end Curvature

/-- The path of the forms on the slices of a form on a cylinder. -/
def timeSlice {M : Type*} (A : Fin 4 → ℝ × M → ℍ[ℝ]) (t : ℝ) : Fin 3 → M → ℍ[ℝ] :=
  fun i x => A i.succ (t, x)

end FurtherProofs.PropertyP
