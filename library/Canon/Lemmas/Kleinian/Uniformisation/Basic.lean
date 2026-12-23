/-
Shared vocabulary of the lemmas towards simultaneous uniformisation.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger

/-!
# Maps of given dilatation off the real line

The lemmas towards simultaneous uniformisation glue two maps of the half-planes along the real
line.  This file says what it means for a map to have a given dilatation on an open set, and
names the plane without the real line.

## Main definitions

* `Kleinian.Uniformisation.IsDilatationOn`: a sense-preserving `C¹` map with a given dilatation.
* `Kleinian.Uniformisation.offLine`: the plane without the real line.
-/

open Complex Set
open StableMappingClass.Moduli

namespace Kleinian.Uniformisation

/-- On the set `U` the map `f` is continuously differentiable and sense preserving, and its
Wirtinger derivatives satisfy `∂̄f = μ ∂f`. -/
structure IsDilatationOn (μ f : ℂ → ℂ) (U : Set ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 f U
  normSq_lt : ∀ z ∈ U, normSq (wirtingerBar f z) < normSq (wirtinger f z)
  equation : ∀ z ∈ U, wirtingerBar f z = μ z * wirtinger f z

/-- The plane without the real line. -/
def offLine : Set ℂ :=
  {z | z.im ≠ 0}

/-- The plane without the real line is open. -/
theorem isOpen_offLine : IsOpen offLine :=
  isOpen_ne.preimage continuous_im

/-- The dilatation of such a map has modulus less than one. -/
theorem IsDilatationOn.norm_lt_one {μ f : ℂ → ℂ} {U : Set ℂ} (h : IsDilatationOn μ f U) {z : ℂ}
    (hz : z ∈ U) : ‖μ z‖ < 1 := by
  have h1 := h.normSq_lt z hz
  rw [h.equation z hz, normSq_mul, normSq_eq_norm_sq] at h1
  by_contra h2
  have h3 : 1 ≤ ‖μ z‖ ^ 2 := one_le_pow₀ (not_lt.1 h2)
  nlinarith [normSq_nonneg (wirtinger f z)]

/-- Only the values of the dilatation on the set matter. -/
theorem IsDilatationOn.congr {μ ν f : ℂ → ℂ} {U : Set ℂ} (h : IsDilatationOn μ f U)
    (he : EqOn μ ν U) : IsDilatationOn ν f U :=
  ⟨h.contDiffOn, h.normSq_lt, fun z hz => by rw [← he hz, h.equation z hz]⟩

/-- The property passes to smaller sets. -/
theorem IsDilatationOn.mono {μ f : ℂ → ℂ} {U V : Set ℂ} (h : IsDilatationOn μ f U) (hVU : V ⊆ U) :
    IsDilatationOn μ f V :=
  ⟨h.contDiffOn.mono hVU, fun z hz => h.normSq_lt z (hVU hz), fun z hz => h.equation z (hVU hz)⟩

end Kleinian.Uniformisation
