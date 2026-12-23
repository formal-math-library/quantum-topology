/-
Regular critical points of a slice term as critical points of a perturbed Chern-Simons function.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.QuietTimes
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TermGradient

/-!
# Regular slice terms

A slice term which is on the twisted connections the gradient of a perturbation of the Chern-Simons
function has the same critical points, and the same linearised equation at them.  If its critical
points are regular and fall into finitely many classes, then the gradient lines have the limits of
the theory of the perturbed Chern-Simons function.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.isRegularSystem`: regular critical points.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily vectorField hessian)

noncomputable section

namespace FurtherProofs.PropertyP.SliceTerm

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {G κ : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x : κ → Form M}
  {S : SliceTerm e.isFrame q} (hS : ∀ A, IsConnection (𝓡 3) q A → P.gradient π A = S.toFun A)

include hS

/-- **Regular critical points** of the term. -/
theorem isRegularSystem (hx : ∀ j, S.IsCritical (x j)) (hreg : ∀ j, S.IsRegular (x j))
    (hall : ∀ A, S.IsCritical A → ∃ j, ∃ u ∈ gaugeGroup (𝓡 3) q,
      gaugeTransform e.toFun u A = x j) : IsRegularSystem P π q x where
  isConnection j := (hx j).1
  vectorField_eq j := (vectorField_eq_zero_iff hS (hx j).1).2 (hx j)
  eq_zero j b hb h := by
    refine (hreg j 0 b contMDiff_const (fun _ => rfl) (fun _ _ => by simp) hb (fun y => ?_)
      fun i y => ?_).2
    · have h1 : InstantonFloer.Closed.covAdjoint e (x j) b y + 0 = 0 :=
        congrFun (congrArg Prod.fst h) y
      rw [add_zero, InstantonFloer.Closed.covAdjoint, neg_eq_zero] at h1
      exact h1
    · have h1 : InstantonFloer.Closed.covDeriv e (x j) 0 i y +
          InstantonFloer.Closed.starCovCurl e (x j) b i y + P.gradientDeriv π (x j) b i y = 0 :=
        congrFun (congrFun (congrArg Prod.snd h) i) y
      have h2 : InstantonFloer.Closed.covDeriv e (x j) 0 i y = covDeriv e.toFun (x j) 0 i y := rfl
      have h3 : covDeriv e.toFun (x j) 0 i y = 0 := by
        simp [covDeriv, Pi.zero_def, frameDeriv_fun_const, Ring.lie_def]
      rw [gradientDeriv_eq hS (hx j).1 hb, h2, h3, zero_add] at h1
      rw [h3, ← h1]
      rfl
  exists_gaugeTransform_eq A hA h := hall A ((vectorField_eq_zero_iff hS hA).1 h)

end FurtherProofs.PropertyP.SliceTerm
