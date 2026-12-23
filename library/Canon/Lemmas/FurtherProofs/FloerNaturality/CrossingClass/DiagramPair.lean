/-
A lower and an upper circle of a diagram that meet once, as a pair of circles with discs.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.CrossingClass.DiscPair

/-!
# Circles of a diagram that meet once

A lower and an upper circle of a pointed Heegaard diagram that meet in one point bound discs in
the two handlebodies and have independent directions at the point, because the circles of a
diagram cross transversally.

## Main results

* `FurtherProofs.CrossingClass.isDiscPair_diagram`.
-/

noncomputable section

open Set Metric Function HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.CrossingClass

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The direction of a circle on a surface in a three-manifold. -/
theorem direction_surface {ι : S → X} (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) {c : Circle → S}
    (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (s : Circle) :
    direction (ι ∘ c) s = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (c s) (velocity c s) := by
  have hd := MOV.mdifferentiableAt_angle hc s 0
  have key : ∀ p, p = c s →
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (c s) := by
    rintro _ rfl
    rfl
  rw [MOV.velocity_eq_mfderiv hd]
  exact (mfderiv_comp_apply (0 : ℝ) (hι.mdifferentiable (by simp) _) hd (1 : ℝ)).trans
    (congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      L (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ : ℝ => c (s * Circle.exp θ)) 0 (1 : ℝ)))
      (key _ (by rw [Circle.exp_zero, mul_one])))

end Surface

/-- Plane vectors whose determinant does not vanish are independent. -/
theorem linearIndependent_of_im_ne_zero {v w : ℂ} (h : (conj v * w).im ≠ 0) :
    LinearIndependent ℝ ![v, w] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h1 : a * (conj v * w).im = (conj (a • v + b • w) * w).im := by
    simp
    ring
  have h2 : b * (conj v * w).im = (conj v * (a • v + b • w)).im := by
    simp
    ring
  rw [hab, map_zero, zero_mul, Complex.zero_im] at h1
  rw [hab, mul_zero, Complex.zero_im] at h2
  exact ⟨(mul_eq_zero.1 h1).resolve_right h, (mul_eq_zero.1 h2).resolve_right h⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **A lower and an upper circle of a diagram that meet once** are a pair with discs. -/
theorem isDiscPair_diagram (D : AnalyticDiagram o) {i j : Fin (D.genus + 1 - 1)} {q : D.Surface}
    (h : range (D.lower i) ∩ range (D.upper j) = {q}) :
    IsDiscPair D.lowerBody D.upperBody (D.inclusion ∘ D.lower i) (D.inclusion ∘ D.upper j) := by
  have hD := D.isDiagram
  have hι := hD.complexStructure
  obtain ⟨-, -, hab⟩ := DiagramClasses.isCurveFamily_and_crosses hD (a := D.lower) (b := D.upper)
    fun _ _ => ⟨rfl, rfl⟩
  have ha := (PointedDiagram.isSmoothEmbedding_lift hι (fun _ => rfl)
    (hD.lower_isSmoothEmbedding i)).contMDiff
  have hb := (PointedDiagram.isSmoothEmbedding_lift hι (fun _ => rfl)
    (hD.upper_isSmoothEmbedding j)).contMDiff
  refine ⟨hD.lower_isSmoothEmbedding i, hD.upper_isSmoothEmbedding j, hD.isPointed.lower_subset i,
    hD.isPointed.upper_subset j, ?_, ?_, ?_⟩
  · obtain ⟨⟨s, hs⟩, t, ht⟩ := h.ge (mem_singleton q)
    refine ⟨s, t, congrArg D.inclusion (hs.trans ht.symm), ?_, ?_⟩
    · rw [range_comp, range_comp, ← image_inter hι.isEmbedding.injective, h, image_singleton,
        comp_apply, hs]
    · have key : ∀ p, D.lower i s = p → ∀ v : ℂ,
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.inclusion p v : EuclideanSpace ℝ (Fin 3)) =
            mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.inclusion (D.lower i s) v := by
        rintro _ rfl _
        rfl
      let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.inclusion (D.lower i s)
      have h1 := (linearIndependent_of_im_ne_zero (hab i j s t (hs.trans ht.symm))).map'
        L.toLinearMap (LinearMap.ker_eq_bot.2 (hι.injective_mfderiv _))
      have h2 : ![direction (D.inclusion ∘ D.lower i) s, direction (D.inclusion ∘ D.upper j) t] =
          L.toLinearMap ∘ ![velocity (D.lower i) s, velocity (D.upper j) t] := by
        funext k
        fin_cases k
        · exact direction_surface hι.contMDiff ha s
        · exact (direction_surface hι.contMDiff hb t).trans (key _ (hs.trans ht.symm) _)
      exact h2 ▸ h1
  · obtain ⟨F, hF, hFA, -, hFa⟩ := hD.isPointed.lower_bounds i
    exact ⟨F, hF.continuous, hFA, hFa⟩
  · obtain ⟨F, hF, hFA, -, hFa⟩ := hD.isPointed.upper_bounds j
    exact ⟨F, hF.continuous, hFA, hFa⟩

end FurtherProofs.CrossingClass

end
