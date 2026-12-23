/-
The equations of anti-self-duality for metrics which are carried back along equivalences.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Transfer

/-!
# Metrics which are carried back

An equivalence of two four-manifolds with bundles carries each metric of the second one back to a
metric of the first one.  Then the equations of anti-self-duality without perturbations correspond.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.metricProblem`: the equations for a family of
  metrics.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.isImage_comap`
-/

open scoped Manifold ContDiff Quaternion
open Manifold
open FurtherProofs.PropertyP (valueTurn)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The rotations of the values keep the first component. -/
theorem formMap_valueTurn_single (R : Matrix (Fin 4) (Fin 4) ℝ) (V : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (p : ℍ[ℝ]) : formMap (valueTurn R) (V : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (WithLp.toLp 2 (Pi.single 0 p)) =
      WithLp.toLp 2 (Pi.single 0 (V p)) := by
  ext i : 1
  rw [formMap_apply_eq]
  refine Fin.cases ?_ (fun i => ?_) i
  · exact congrArg V (PropertyP.formTurn_valueTurn_zero R _)
  · refine (congrArg V (PropertyP.formTurn_valueTurn_succ R _ i)).trans ?_
    simp

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {T' : MetricFrame I' N 4} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} {Λ : Type*}

/-- The equation of anti-self-duality for the metrics `G`, without perturbations and conditions. -/
def metricProblem (F : QuaternionBundle T) (G : Λ → T.Stretch) : Problem F.theory Λ Unit where
  metric := G
  term _ _ _ := 0
  condition _ _ := ()

/-- **Metrics which are carried back** give the image of the equations. -/
theorem IsEquivalence.isImage_comap (h : F'.IsEquivalence F j U K) (G : Λ → T.Stretch) :
    h.IsImage (F.metricProblem G)
      (F'.metricProblem fun l => (G l).comap h.contMDiff h.det_derivMatrix_pos) where
  isIsometry l :=
    { contMDiffOn := h.isPositive.contMDiffOn
      contMDiffOn_symm := h.isPositive.contMDiffOn_symm
      exists_turn := fun x hx => ⟨_, (G l).comapTurn_mem h.contMDiff h.det_derivMatrix_pos x,
        fun i => (h.isBundleMap.stretch _ (G l) fun x _ => (G l).comap_mul_derivMatrix
          h.contMDiff h.det_derivMatrix_pos x).mfderiv_frame i hx⟩ }
  term_eq _ _ _ _ := (map_zero _).symm
  condition_eq _ _ := rfl

end QuaternionBundle

end FurtherProofs.InstantonKnot
