/-
A smooth closed curve without double points, of any period, is the image of a knot.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Knots from closed curves of any period

A smooth curve `γ : ℝ → F` of period `L > 0` in a normed space, with nowhere vanishing velocity,
that takes the same value only at parameters differing by a multiple of `L`, is the image of a
knot `Knot.Link 𝓘(ℝ, F) F 1`: rescale the parameter to the period `2π`.

* `Knot.Link.exists_apply_eq`: the knot, as a parametrised curve.
* `Knot.Link.exists_carrier_eq_range`: the knot with its image.
-/

open scoped ContDiff Manifold

namespace Knot

/-- A smooth curve of period `L > 0` with nowhere vanishing velocity, injective modulo `L`, becomes
a knot when its parameter is rescaled to the period `2π`. -/
theorem Link.exists_apply_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ → F} {L : ℝ} (hL : 0 < L) (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ L)
    (hd : ∀ t, deriv γ t ≠ 0) (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * L) :
    ∃ K : Link 𝓘(ℝ, F) F 1, ∀ i θ, K i θ = γ (L / (2 * Real.pi) * θ) := by
  have hpi := Real.pi_pos
  -- the factor that rescales the period `2π` to the period `L`
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = L / (2 * Real.pi) := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := by
    rw [ha]
    positivity
  have haL : a * (2 * Real.pi) = L := by
    rw [ha]
    field_simp
  have hcd : ContDiff ℝ ∞ fun θ : ℝ => γ (a * θ) := hγ.comp (contDiff_const.mul contDiff_id)
  have hperiod : Function.Periodic (fun θ : ℝ => γ (a * θ)) (2 * Real.pi) := fun θ => by
    show γ (a * (θ + 2 * Real.pi)) = γ (a * θ)
    rw [mul_add, haL, hper]
  have hderiv : ∀ θ, deriv (fun θ : ℝ => γ (a * θ)) θ ≠ 0 := fun θ => by
    have hg : HasDerivAt γ (deriv γ (a * θ)) (a * θ) :=
      (hγ.differentiable (by simp) _).hasDerivAt
    have hm : HasDerivAt (fun θ : ℝ => a * θ) a θ := hasDerivAt_const_mul a
    have h1 : HasDerivAt (fun θ : ℝ => γ (a * θ)) (a • deriv γ (a * θ)) θ :=
      HasDerivAt.scomp θ hg hm
    rw [HasDerivAt.deriv h1]
    exact smul_ne_zero ha0 (hd _)
  have hinj' : ∀ s t, γ (a * s) = γ (a * t) → ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    fun s t h => by
      obtain ⟨k, hk⟩ := hinj _ _ h
      refine ⟨k, mul_left_cancel₀ ha0 ?_⟩
      rw [mul_sub, hk, mul_left_comm, haL]
  exact ⟨Link.ofContDiff (fun _ θ => γ (a * θ)) (fun _ => hcd) (fun _ => hperiod)
    (fun _ => hderiv) (fun i j s t h => ⟨Subsingleton.elim i j, hinj' s t h⟩),
    fun i θ => by rw [← ha]; rfl⟩

/-- A smooth curve of period `L > 0` with nowhere vanishing velocity, injective modulo `L`, is
the image of a knot. -/
theorem Link.exists_carrier_eq_range {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ → F} {L : ℝ} (hL : 0 < L) (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ L)
    (hd : ∀ t, deriv γ t ≠ 0) (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * L) :
    ∃ K : Link 𝓘(ℝ, F) F 1, K.carrier = Set.range γ := by
  obtain ⟨K, hK⟩ := Link.exists_apply_eq hL hγ hper hd hinj
  refine ⟨K, ?_⟩
  ext x
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range, hK]
  constructor
  · rintro ⟨i, θ, rfl⟩
    exact ⟨L / (2 * Real.pi) * θ, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨0, t / (L / (2 * Real.pi)), by
      rw [mul_div_cancel₀ _ (by positivity : L / (2 * Real.pi) ≠ 0)]⟩

end Knot
