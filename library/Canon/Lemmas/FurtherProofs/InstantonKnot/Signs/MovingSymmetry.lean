/-
Symmetries which keep the signs of operators for all parameters.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingNormal
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSigns

/-!
# Symmetries and parameters

Let operators over a manifold with ends depend on their limits and on a parameter.  A symmetry which
keeps their coherent signs for some limits and for one parameter keeps them for all limits and for
all parameters.

## Main result

* `FurtherProofs.InstantonKnot.IsEndSymmetry.carriesSigns`.
-/

open Filter Function

namespace FurtherProofs.InstantonKnot

variable {ι κ Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] {l : Filter ι} [l.NeBot]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {E₀ F₀ : κ → Type*} [∀ k, NormedAddCommGroup (E₀ k)]
  [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)]
  [DecidableEq κ] [Finite κ] {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)} {𝓛 : κ → Type*}
  {Y : ∀ k, ι → ι → Pieces (E₀ k) (F₀ k) (E₀ k × E₀ k) (F₀ k × F₀ k)} {D : Z → E →L[ℝ] F}
  {𝒟 : (∀ k, 𝓛 k) → Z → Set (E →L[ℝ] F)} {𝒟₀ : ∀ k, 𝓛 k → 𝓛 k → Set (E₀ k →L[ℝ] F₀ k)}
  {σ : (∀ k, 𝓛 k) → Z → BorderFunction E F}
  {σ₀ : ∀ k, 𝓛 k → 𝓛 k → BorderFunction (E₀ k) (F₀ k)} {χ : (∀ k, 𝓛 k) → ∀ k, 𝓛 k → ℤ}
  {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F} {a₀ : ∀ k, E₀ k ≃L[ℝ] E₀ k} {b₀ : ∀ k, F₀ k ≃L[ℝ] F₀ k}
  {g : ∀ k, 𝓛 k → 𝓛 k}

/-- **The signs are kept for all limits and parameters** if they are kept for some. -/
theorem IsEndSymmetry.carriesSigns
    (hg : ∀ z, IsEndSymmetry l P (fun x => 𝒟 x z) 𝒟₀ σ₀ χ a b a₀ b₀ g)
    (h : ∀ z, HasEnds l P Y (fun x => 𝒟 x z) 𝒟₀) (hσ₀ : ∀ k s t, Orients (𝒟₀ k s t) (σ₀ k s t))
    (hχ : ∀ x k t, χ x k t * χ x k t = 1) (hσ : ∀ x, OrientsMoving D (𝒟 x) (σ x))
    (hm : ∀ x k t z, Multiplies l (P k) (χ x k t) (𝒟 (update x k t) z) (σ (update x k t) z) (𝒟 x z)
      (σ x z) (𝒟₀ k (x k) t) (σ₀ k (x k) t)) {x₀ : ∀ k, 𝓛 k} {z₀ : Z}
    (h₀ : IsMultiple 1 (𝒟 x₀ z₀) (σ x₀ z₀)
      ((σ (fun k => g k (x₀ k)) z₀).carried a.symm b.symm)) (x : ∀ k, 𝓛 k) (z : Z) :
    CarriesSigns (𝒟 x z) (σ x z) (𝒟 (fun k => g k (x k)) z) (σ (fun k => g k (x k)) z) a b where
  mem := (hg z).mem
  sign_eq {p q S} hS hi := by
    have h1 := (hσ x).isMultiple ((hσ fun k => g k (x k)).of_carried (hσ x).toIsMoving
      fun z T => (hg z).mem) ((hg z₀).isMultiple_one (h z₀) hσ₀ hχ (fun x => (hσ x).orients z₀)
        (fun x k t => hm x k t z₀) h₀ x) z S hS hi
    rw [one_mul] at h1
    exact h1

end FurtherProofs.InstantonKnot
