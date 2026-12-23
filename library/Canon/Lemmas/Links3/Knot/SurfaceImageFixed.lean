/-
Diffeomorphisms of the slab that fix its two ends pointwise.
-/
import Canon.Published3.Knot.SurfaceImage

/-!
# Diffeomorphisms that fix the ends of the slab

A diffeomorphism of `ℝ³ × ℝ` that fixes every point of the level `a` carries every oriented link at
this height to itself.  So the image of a link cobordism under a diffeomorphism of the slab that
fixes both ends pointwise is a link cobordism between the same links.

## Main results

* `Published3.carriesLink_of_fixed`, `Published3.carriesEnds_of_fixed`.
-/

open scoped Manifold ContDiff

namespace Published3

open Knot

/-- A diffeomorphism that fixes every point of the level `a` carries every link at this height to
itself. -/
theorem carriesLink_of_fixed {n : ℕ}
    (ψ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ)) {a : ℝ}
    (h : ∀ x, ψ (x, a) = (x, a))
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    CarriesLink ψ a L L := by
  constructor
  · ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨y, u⟩, ⟨hy, hu⟩, e⟩
      obtain rfl : u = a := hu
      rw [h] at e
      exact e ▸ ⟨hy, rfl⟩
    · rintro ⟨hx, ht⟩
      obtain rfl : t = a := ht
      exact ⟨(x, t), ⟨hx, rfl⟩, h x⟩
  · intro i s j t e
    rw [h] at e
    have hd := ((ψ.contMDiff.contDiff.differentiable (by simp) (L i s, a)).hasFDerivAt.comp (L i s)
      ((hasFDerivAt_id (𝕜 := ℝ) (L i s)).prodMk (hasFDerivAt_const a (L i s)))).unique
      (((hasFDerivAt_id (𝕜 := ℝ) (L i s)).prodMk
        (hasFDerivAt_const a (L i s))).congr_of_eventuallyEq (.of_forall h))
    have hv := DFunLike.congr_fun hd (deriv (L i) s)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] at hv
    rw [hv, L.deriv_eq_of_apply_eq (congrArg Prod.fst e)]
    exact real_inner_self_pos.2 (L.deriv_ne_zero j t)

/-- A diffeomorphism of the slab that fixes both ends pointwise carries every pair of links at the
two ends to itself. -/
theorem carriesEnds_of_fixed {n₀ n₁ : ℕ}
    (ψ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ))
    (hψ : ∀ p, 0 ≤ (ψ p).2 ∧ (ψ p).2 ≤ 1 ↔ 0 ≤ p.2 ∧ p.2 ≤ 1)
    (h : ∀ x, ψ (x, 0) = (x, 0) ∧ ψ (x, 1) = (x, 1))
    (L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀)
    (L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁) :
    CarriesEnds ψ L₀ L₁ L₀ L₁ :=
  ⟨hψ, carriesLink_of_fixed ψ (fun x => (h x).1) L₀, carriesLink_of_fixed ψ (fun x => (h x).2) L₁⟩

end Published3
