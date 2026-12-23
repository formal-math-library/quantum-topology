/-
Tame holonomy perturbations lie in Banach spaces of perturbations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Involutive
import Canon.Lemmas.FurtherProofs.SingularForms.PerturbationSpace
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.SliceTerm

/-!
# Tame perturbations and Banach spaces of perturbations

The weights of tame holonomy perturbations grow faster than all powers of the sizes of the data.  So
the cylinder functions and their gradients, with all their derivatives, are bounded by multiples of
the weights, and they give a Banach space of perturbations.

## Main results

* `SingularInstanton.IsTameSpace.isPerturbationSpace`: Banach spaces of tame perturbations.
* `SingularInstanton.IsTame.exists_isHolonomyPerturbation`: their elements.
* `SingularInstanton.IsTame.exists_isSphere`: their slice terms over orbifolds.
* `SingularInstanton.IsTame.contDiff_line`: tame perturbations are smooth along lines.
* `SingularInstanton.IsTame.hasDifferentiableGradient`: so are their gradients, once.
-/

open scoped ContDiff Manifold Quaternion
open Metric

namespace SingularInstanton

open FurtherProofs.Orbifold OrbifoldSpace

variable {G : Gram} {A₀ : Form}

/-- **Banach spaces of tame perturbations** are Banach spaces of perturbations. -/
theorem IsTameSpace.isPerturbationSpace {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {F : ℕ → Form → ℝ} {C : ℕ → ℝ}
    (h : IsTameSpace Γ.complement G A₀ F C) (hG : IsOrbifoldMetric Γ G)
    (hA : IsSingularModel Γ A₀) : IsPerturbationSpace Γ.complement G A₀ F C := by
  obtain ⟨ζ, T, E, R, hζ, hs⟩ := hG.exists_isSphere hA
  let _ : MeasurableSpace (ConeSphere ζ) := borel _
  have _ : BorelSpace (ConeSphere ζ) := ⟨rfl⟩
  obtain ⟨P, hP, hP1, hP2⟩ := hs.exists_sliceTerms_of_isTameSpace
    (fun y => mem_regular_coneSphere hζ) h
  obtain ⟨⟨c, hc, hcC⟩, -⟩ := IsSphere.weights_of_isTameSpace h
  obtain ⟨-, l, q, g, μ, hq, -⟩ := h
  exact hs.isPerturbationSpace (fun i => ⟨_, _, _, _, hq i⟩) hP hP1 hc hcC hP2

variable {V : Set ℍ[ℝ]} {f : Form → ℝ}

/-- **Tame perturbations** are elements of Banach spaces of perturbations. -/
theorem IsTame.exists_isHolonomyPerturbation (h : IsTame V G A₀ f) :
    ∃ f', IsHolonomyPerturbation V G A₀ f' ∧ ∀ B ∈ configurationSpace V G A₀, f B = f' B := by
  obtain ⟨⟨n, Γ, rfl, hG, hA⟩, F, C, hF, π, hπ, hf⟩ := h
  exact ⟨_, ⟨F, C, hF.isPerturbationSpace hG hA, π, hπ, rfl⟩, hf⟩

/-- **The function of a slice term** over an orbifold, from a tame perturbation. -/
theorem IsTame.exists_isSphere (h : IsTame V G A₀ f) : ∃ (ζ : SimpleFunction)
    (T : MetricFrame (𝓡 3) (ConeSphere ζ) 3) (E : QuaternionBundle T) (R : Gram)
    (_ : MeasurableSpace (ConeSphere ζ)) (_ : BorelSpace (ConeSphere ζ)) (P : SliceTerm E),
    IsSphere V G A₀ R E (fun x => x.1) ∧ P.IsSmoothTerm ∧ ∀ B ∈ configurationSpace V G A₀,
      P.function (toForm V R (fun x => x.1) E (B - A₀)) = f B := by
  obtain ⟨n, Γ, rfl, hG, hA⟩ := h.1
  obtain ⟨ζ, T, E, R, hζ, hs⟩ := hG.exists_isSphere hA
  let _ : MeasurableSpace (ConeSphere ζ) := borel _
  have hb : BorelSpace (ConeSphere ζ) := ⟨rfl⟩
  obtain ⟨P, hP, hf⟩ := hs.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ) h
  exact ⟨ζ, T, E, R, _, hb, P, hs, hP, hf⟩

/-- **Tame perturbations are smooth** along the lines of the configuration space. -/
theorem IsTame.contDiff_line (h : IsTame V G A₀ f) {B b : Form}
    (hB : B ∈ configurationSpace V G A₀) (hb : IsOrbifoldSmooth V G A₀ (0, b)) :
    ContDiff ℝ ∞ fun s : ℝ => f (B + s • b) := by
  obtain ⟨ζ, T, E, R, _, _, P, hs, hP, hf⟩ := h.exists_isSphere
  rw [hs.function_line hf hB hb]
  exact P.contDiff_function_line hP (hs.isConnection_toForm hB)
    (hs.isConnection_toForm_of_isOrbifoldSmooth hb)

/-- **The gradient** of a tame perturbation is differentiable. -/
theorem IsTame.hasDifferentiableGradient (h : IsTame V G A₀ f) :
    HasDifferentiableGradient V G A₀ f := by
  obtain ⟨ζ, T, E, R, _, _, P, hs, -, hf⟩ := h.exists_isSphere
  exact hs.hasDifferentiableGradient hf

end SingularInstanton
