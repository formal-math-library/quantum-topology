/-
The reducible classes of the surface group of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.AbelianCoordinates
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The classes of the commuting representations in genus two

The classes of the representations with commuting values, not all in the centre of `SU(2)`, form a
connected set, and there are only finitely many classes of representations with central values.
-/

open FurtherTheory.Faithful FlatConnection Set
open scoped Quaternion

namespace FurtherNotions.HitchinFormula

/-- The quadruple of unit complex numbers with given angles belongs to a representation. -/
theorem exists_quad_eq_angles (θ : Fin 2 × Fin 2 → ℝ) :
    ∃ ρ : Tip.Rep, Tip.quad ρ = fun x => Tip.flat (Real.cos (θ x), Real.sin (θ x), 0) := by
  have hu : ∀ x, ‖Tip.flat (Real.cos (θ x), Real.sin (θ x), 0)‖ = 1 := fun x =>
    (Tip.norm_flat_eq_one_iff _).2 (by simp)
  have hc : ∀ x y, Tip.flat (Real.cos (θ x), Real.sin (θ x), 0) *
      Tip.flat (Real.cos (θ y), Real.sin (θ y), 0) *
      star (Tip.flat (Real.cos (θ x), Real.sin (θ x), 0)) *
      star (Tip.flat (Real.cos (θ y), Real.sin (θ y), 0)) = 1 := fun x y => by
    rw [((Tip.commute_flat_iff _ _).2 (by simp)).eq, mul_assoc (Tip.flat _),
      Tip.mul_star_of_norm (hu x), mul_one, Tip.mul_star_of_norm (hu y)]
  exact Tip.exists_quad_eq hu (by rw [Tip.relator, hc, hc, mul_one])

/-- A point of the circle has an angle. -/
theorem exists_angle {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have h1 : ‖(⟨c, s⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h, Real.sqrt_one]
  refine ⟨Complex.arg ⟨c, s⟩, ?_, ?_⟩
  · rw [Complex.cos_arg (norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)), h1, div_one]
  · rw [Complex.sin_arg, h1, div_one]

/-- The imaginary parts of a quadruple vanish when its members are real. -/
theorem imaginaryParts_eq_zero_iff {a : Tip.Quadruple} :
    Tip.imaginaryParts a = 0 ↔ ∀ x, a x = (((a x).re : ℝ) : ℍ[ℝ]) := by
  refine ⟨fun h x => Quaternion.star_eq_self.1 (sub_eq_zero.1 (congrArg (fun v => v x) h)).symm,
    fun h => ?_⟩
  ext1 x
  exact sub_eq_zero.2 (Quaternion.star_eq_self.2 (h x)).symm

/-- **The classes of the commuting representations whose values are not all central form a
connected set.** -/
theorem isPreconnected_abelianClasses : IsPreconnected {m : SpecialUnitaryModuli 2 2 0 |
    ∃ ρ : Tip.Rep, Quotient.mk'' ρ = m ∧ Tip.IsCommuting (Tip.quad ρ) ∧
      Tip.imaginaryParts (Tip.quad ρ) ≠ 0} := by
  choose R hR using exists_quad_eq_angles
  have hRc : Continuous fun θ => (Quotient.mk'' (R θ) : SpecialUnitaryModuli 2 2 0) := by
    refine continuous_quotient_mk'.comp (Tip.isInducing_quad.continuous_iff.2 ?_)
    simp only [Function.comp_def, hR]
    fun_prop
  have hS : ∀ θ, Tip.imaginaryParts (Tip.quad (R θ)) = 0 ↔
      θ ∈ univ.pi fun _ => range fun n : ℤ => (n : ℝ) * Real.pi := fun θ => by
    rw [imaginaryParts_eq_zero_iff, mem_univ_pi]
    refine forall_congr' fun x => ?_
    rw [hR, mem_range, ← Real.sin_eq_zero_iff]
    simp [Quaternion.ext_iff]
  have h1 := ((countable_univ_pi fun _ => countable_range _).isConnected_compl_of_one_lt_rank
    (s := univ.pi fun _ : Fin 2 × Fin 2 => range fun n : ℤ => (n : ℝ) * Real.pi)
    (by simp)).isPreconnected.image _ hRc.continuousOn
  convert h1 using 1
  ext m
  constructor
  · rintro ⟨ρ, rfl, hc, h0⟩
    obtain ⟨x₀, hx₀⟩ := not_forall.1 fun h => h0 (imaginaryParts_eq_zero_iff.2 h)
    obtain ⟨ε, c, s, hε, ρ', hρ', hcs, hs, -, hq⟩ := Tip.exists_quad_eq_shift (x₀ := x₀) hc
      fun h => hx₀ (by
        have hI := mul_self_nonneg (Tip.quad ρ x₀).imI
        have hJ := mul_self_nonneg (Tip.quad ρ x₀).imJ
        have hK := mul_self_nonneg (Tip.quad ρ x₀).imK
        rw [Tip.dotIm] at h
        ext
        · simp
        · exact mul_self_eq_zero.1 (by linarith)
        · exact mul_self_eq_zero.1 (by linarith)
        · exact mul_self_eq_zero.1 (by linarith))
    choose θ hθ using fun x => exists_angle (c := ε x * c (x + x₀)) (s := ε x * s (x + x₀))
      (by linear_combination (c (x + x₀) ^ 2 + s (x + x₀) ^ 2) * hε x + hcs (x + x₀))
    have h2 : R θ = ρ' := Tip.quad_injective (by
      rw [hR, hq]
      ext x <;> simp [Tip.shift_apply, hθ])
    refine ⟨θ, fun h3 => ?_, (congrArg Quotient.mk'' h2).trans hρ'⟩
    obtain ⟨n, hn⟩ := h3 ((0, 0) + x₀) (mem_univ _)
    have h4 := (hθ ((0, 0) + x₀)).2
    rw [← hn, Real.sin_int_mul_pi, Tip.add_add_self] at h4
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one (hε _)) hs.ne' h4.symm
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨R θ, rfl, fun x y => ?_, fun h => hθ ((hS θ).1 h)⟩
    rw [hR]
    exact (Tip.commute_flat_iff _ _).2 (by simp)

/-- **There are finitely many classes of representations with central values.** -/
theorem finite_centralClasses : {m : SpecialUnitaryModuli 2 2 0 |
    ∃ ρ : Tip.Rep, Quotient.mk'' ρ = m ∧ Tip.imaginaryParts (Tip.quad ρ) = 0}.Finite := by
  have h1 : {ρ : Tip.Rep | Tip.imaginaryParts (Tip.quad ρ) = 0}.Finite := by
    refine ((Set.Finite.pi fun _ => Set.toFinite {(1 : ℍ[ℝ]), -1}).preimage
      Tip.quad_injective.injOn).subset fun ρ hρ x _ => ?_
    have h2 := imaginaryParts_eq_zero_iff.1 hρ x
    have h3 := Tip.isUnitary_quad ρ x
    rw [h2, Quaternion.norm_coe] at h3
    rw [h2]
    rcases (abs_eq zero_le_one).1 h3 with h4 | h4 <;> simp [h4]
  exact (h1.image Quotient.mk'').subset fun m ⟨ρ, h2, h3⟩ => ⟨ρ, h3, h2⟩

end FurtherNotions.HitchinFormula
