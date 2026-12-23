/-
Curves of functions that an operator moves along with a frame.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Equation
import Canon.Lemmas.FurtherProofs.LaszloRoute.Scalings

/-!
# Curves that move with a frame

An operator that depends on the time moves a frame of functions, each up to a number of its own, as
the connection of a bundle of projective spaces moves its flat sections.  The coefficients of a
curve that it moves up to numbers then solve linear equations.  If some curve with non-zero
coefficients is moved as well, all the numbers of the frame agree, and the coefficients stay on one
line.

## Main results

* `FurtherNotions.hasDerivAt_coefficients`: the equations for the coefficients.
* `FurtherNotions.exists_div_eq_mul_div`: the coefficients stay on one line.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace FurtherNotions

variable {X : Type*} {d : ℕ} {F : Fin d → ℝ → X → ℂ} {φ : ℝ → X → ℂ} {t₀ : ℝ}

/-- A curve of functions in the spans of a frame has differentiable coefficients. -/
theorem exists_differentiable_coefficients (hF : LinearIndependent ℂ fun i => F i t₀)
    (hFd : ∀ t i p, DifferentiableAt ℝ (fun τ => F i τ p) t)
    (hφd : ∀ t p, DifferentiableAt ℝ (fun τ => φ τ p) t)
    (hφ : ∀ t, φ t ∈ Submodule.span ℂ (range fun i => F i t)) :
    ∃ x : ℝ → Fin d → ℂ, ∀ᶠ t in 𝓝 t₀, φ t = ∑ i, x t i • F i t ∧
      ∀ i, DifferentiableAt ℝ (fun τ => x τ i) t := by
  let E := Finsupp.llift ℂ ℂ ℂ X
  have hE (f : ℝ → X → ℂ) (t : ℝ) (hf : ∀ p, DifferentiableAt ℝ (fun τ => f τ p) t)
      (u : X →₀ ℂ) : DifferentiableAt ℝ (fun τ => E (f τ) u) t := by
    simp only [E, Finsupp.llift_apply, Finsupp.lift_apply, Finsupp.sum]
    exact DifferentiableAt.fun_sum fun p _ => (hf p).const_smul (u p)
  obtain ⟨x, hx⟩ := LaszloRoute.exists_differentiable_coordinates (F := fun i τ => E (F i τ))
    (φ := fun τ => E (φ τ)) (t₀ := t₀) (hF.map' E.toLinearMap E.ker)
    (.of_forall fun t i => hE _ t (hFd t i)) (.of_forall fun t => hE _ t (hφd t))
    (.of_forall fun t => by
      have := Submodule.mem_map_of_mem (f := E.toLinearMap) (hφ t)
      rwa [Submodule.map_span, ← range_comp] at this)
  refine ⟨x, hx.mono fun t ht => ⟨E.injective ?_, ht.2⟩⟩
  rw [ht.1, map_sum]
  simp

/-- If an operator moves the functions of a frame and a curve of functions, each up to a number,
then each coefficient of the curve moves by the difference of the two numbers. -/
theorem hasDerivAt_coefficients {t : ℝ} (hF : LinearIndependent ℂ fun i => F i t)
    {x : ℝ → Fin d → ℂ} (hx : ∀ᶠ τ in 𝓝 t, φ τ = ∑ i, x τ i • F i τ)
    (hxd : ∀ i, DifferentiableAt ℝ (fun τ => x τ i) t) {A : (X → ℂ) →ₗ[ℂ] (X → ℂ)} {a : Fin d → ℂ}
    {b : ℂ} (ha : ∀ i p, HasDerivAt (fun τ => F i τ p) (A (F i t) p + a i * F i t p) t)
    (hb : ∀ p, HasDerivAt (fun τ => φ τ p) (A (φ t) p + b * φ t p) t) (i : Fin d) :
    HasDerivAt (fun τ => x τ i) ((b - a i) * x t i) t := by
  refine (hxd i).hasDerivAt.congr_deriv (sub_eq_zero.1 ?_)
  refine Fintype.linearIndependent_iff.1 hF
    (fun i => deriv (fun τ => x τ i) t - (b - a i) * x t i) (funext fun p => ?_) i
  have h₁ := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hxd i).hasDerivAt.mul (ha i p)
  have h₂ := (h₁.congr_of_eventuallyEq (f₁ := fun τ => φ τ p)
    (hx.mono fun τ hτ => by simp [hτ])).unique (hb p)
  rw [hx.self_of_nhds, map_sum] at h₂
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib] at h₂ ⊢
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h₂
  rw [← h₂]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Let an operator `A` move a frame `F`, and curves `φ` and `G` in its spans, each up to numbers.
If no coefficient `w` of `G` vanishes, then the coefficients `z` of `φ`, divided by those of `G`,
stay on one line. -/
theorem exists_div_eq_mul_div {A : ℝ → (X → ℂ) →ₗ[ℂ] (X → ℂ)} {G : ℝ → X → ℂ}
    (hF : ∀ t, LinearIndependent ℂ fun i => F i t)
    (hFA : ∀ i t, ∃ a : ℂ, ∀ p, HasDerivAt (fun τ => F i τ p) (A t (F i t) p + a * F i t p) t)
    (hφA : ∀ t, ∃ a : ℂ, ∀ p, HasDerivAt (fun τ => φ τ p) (A t (φ t) p + a * φ t p) t)
    (hGA : ∀ t, ∃ a : ℂ, ∀ p, HasDerivAt (fun τ => G τ p) (A t (G t) p + a * G t p) t)
    {z w : ℝ → Fin d → ℂ} (hz : ∀ t, φ t = ∑ i, z t i • F i t)
    (hw : ∀ t, G t = ∑ i, w t i • F i t) (hφ : ∀ t, φ t ≠ 0) (hw₀ : ∀ t i, w t i ≠ 0) (t : ℝ) :
    ∃ b : ℂ, ∀ i, z t i / w t i = b * (z 0 i / w 0 i) := by
  choose a ha using hFA
  choose b hb using hφA
  choose g hg using hGA
  have key {ψ : ℝ → X → ℂ} {y : ℝ → Fin d → ℂ} {β : ℝ → ℂ} (hy : ∀ t, ψ t = ∑ i, y t i • F i t)
      (hψ : ∀ t p, HasDerivAt (fun τ => ψ τ p) (A t (ψ t) p + β t * ψ t p) t) (t : ℝ) (i : Fin d) :
      HasDerivAt (fun τ => y τ i) ((β t - a i t) * y t i) t := by
    refine hasDerivAt_coefficients (hF t) (.of_forall hy) (fun i => ?_) (fun i => ha i t) (hψ t) i
    obtain ⟨x, hx⟩ := exists_differentiable_coefficients (hF t)
      (fun t i p => (ha i t p).differentiableAt) (fun t p => (hψ t p).differentiableAt)
      fun t => hy t ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, rfl⟩)
    refine (hx.self_of_nhds.2 i).congr_of_eventuallyEq (hx.mono fun τ hτ => ?_)
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (hF τ) (fun i => y τ i - x τ i)
      (by simp only [sub_smul, Finset.sum_sub_distrib, ← hy, ← hτ.1, sub_self]) i)
  have hr (t : ℝ) (i : Fin d) : HasDerivAt (fun τ => z τ i / w τ i)
      ((b t - g t) * (z t i / w t i)) t := by
    refine ((key hz hb t i).div (key hw hg t i) (hw₀ t i)).congr_deriv ?_
    have := hw₀ t i
    field_simp
    ring
  obtain ⟨r, hr⟩ := FurtherTheory.Faithful.exists_smul_eq_of_deriv_eq_smul
    (y := fun i τ => z (τ * t) i / w (τ * t) i) (a := fun τ => t * (b (τ * t) - g (τ * t)))
    (fun i τ _ => by
      refine ((hr (τ * t) i).scomp τ (hasDerivAt_mul_const t)).congr_deriv ?_
      rw [Complex.real_smul]
      ring) fun τ _ => by
      by_contra! h0
      exact hφ (τ * t) (by simp [hz, fun i => (div_eq_zero_iff.1 (h0 i)).resolve_right (hw₀ _ i)])
  exact ⟨r, fun i => by simpa using hr i⟩

end FurtherNotions

end
