/-
The projection of an odd symplectic space onto an embedded one.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Laplacian

/-!
# Projections onto embedded odd symplectic spaces

A linear map that preserves odd symplectic forms embeds its source as a factor: it is the section
of exactly one projection for which the form is the sum of the form of the source and that of the
fibre.  This is the linear case of an odd symplectic fibration.

## Main results

* `FurtherNotions.BVBFV.existsUnique_symplecticProjection`: the projection.
-/

open BVBFV

universe u

namespace FurtherNotions.BVBFV

/-- **A linear map preserving odd symplectic forms is the section of exactly one symplectic
projection:** the form is the sum of the form of the projections and of that of what is left. -/
theorem existsUnique_symplecticProjection {V V₀ : ℤ → Type u} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℝ (V g)] [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]
    {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ}
    (hb : IsOddSymplectic b) (hb₀ : IsOddSymplectic b₀) {Φ : ∀ g, V₀ g →ₗ[ℝ] V g}
    (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y) :
    ∃! π : ∀ g, V g →ₗ[ℝ] V₀ g, (∀ g x, π g (Φ g x) = x) ∧ ∀ g h v w, b g h v w =
      b₀ g h (π g v) (π h w) + b g h (v - Φ g (π g v)) (w - Φ h (π h w)) := by
  have hbij : ∀ g, Function.Bijective (b₀ g (-1 - g)) := fun g =>
    ⟨(injective_iff_map_eq_zero _).2 fun v hv => hb₀.eq_zero_of_pairing (g := -1 - g) (by ring)
      fun w => by rw [hb₀.2.2.2.1, hv, LinearMap.zero_apply], fun φ => by
      obtain ⟨w, hw⟩ := hb₀.exists_pairing_eq (g := -1 - g) (h := g) (by ring) φ
      exact ⟨w, LinearMap.ext fun v => (hb₀.2.2.2.1 _ _ _ _).trans (hw v)⟩⟩
  let π : ∀ g, V g →ₗ[ℝ] V₀ g := fun g =>
    (LinearEquiv.ofBijective (b₀ g (-1 - g)) (hbij g)).symm.toLinearMap.comp
      ((b g (-1 - g)).compl₂ (Φ (-1 - g)))
  have hπ : ∀ g h v y, b₀ g h (π g v) y = b g h v (Φ h y) := fun g h v y => by
    by_cases hg : g + h = -1
    · obtain rfl : h = -1 - g := by omega
      exact LinearMap.congr_fun
        ((LinearEquiv.ofBijective (b₀ g (-1 - g)) (hbij g)).apply_symm_apply _) y
    · rw [hb₀.2.2.1 g h hg, hb.2.2.1 g h hg]
      rfl
  have hu : ∀ {g} {x y : V₀ g}, (∀ h z, b₀ g h x z = b₀ g h y z) → x = y := fun h =>
    sub_eq_zero.1 (hb₀.2.2.2.2 _ _ fun k z => by
      rw [map_sub, LinearMap.sub_apply, h, sub_self])
  refine ⟨π, ⟨fun g x => hu fun h z => (hπ g h _ z).trans (hΦ g h x z), fun g h v w => ?_⟩,
    fun ρ ⟨h1, h2⟩ => funext fun g => LinearMap.ext fun v => hu fun h z => ?_⟩
  · have e : b g h (Φ g (π g v)) w = b₀ g h (π g v) (π h w) := by
      rw [hb.2.2.2.1, ← hπ, hb₀.2.2.2.1]
    simp only [map_sub, LinearMap.sub_apply, e, hΦ, ← hπ g h v]
    ring
  · rw [hπ, h2 g h v, h1, sub_self, map_zero, add_zero]

end FurtherNotions.BVBFV
