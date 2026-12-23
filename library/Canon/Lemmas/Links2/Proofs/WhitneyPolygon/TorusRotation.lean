import Canon.Lemmas.FloerAnalysis.TRI.PolygonAngles
import Canon.Published2.TorusRotation

/-!
# The rotation of a torus along a path

The proofs about polygons in a symmetric product take the rotation of a torus along a path from
parametrisations of its curves, the official version from the curves as subsets.  For disjoint
simple closed curves the two agree.

## Main result

* `hasEdgeTurn_iff_hasTorusRotation`: the turns along a path are the official rotations.
-/

open HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
open Set FloerAnalysis.Polygon
open scoped Manifold

namespace Published2.Links.WhitneyPolygon

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- For a family of disjoint simple closed curves, every path and every frame along it, the turn of
the torus of the curves along the path is the official rotation of its tangent spaces. -/
theorem hasEdgeTurn_iff_hasTorusRotation {q : (Fin d → S) → X} {c : Fin d → Circle → S}
    (hc : IsCurveFamily c) {γ : ℝ → X} {Ψ : ℝ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ δ : ℝ} :
    HasEdgeTurn q c γ Ψ t₀ t₁ δ ↔ HasTorusRotation q (fun k => range (c k)) γ Ψ t₀ t₁ δ := by
  constructor
  · rintro ⟨σ, ϑ, hϑ, hδ, hσ⟩
    refine ⟨ϑ, hϑ, hδ.symm, fun t ht => ⟨fun j => c j (σ t j), fun j => velocity (c j) (σ t j),
      frameDet q c (σ t) (Ψ t), ?_⟩⟩
    obtain ⟨e₁, e₂, e₃⟩ := hσ t ht
    refine ⟨e₁, fun k => ⟨mem_range_self _, ?_⟩, rfl, e₂, ?_⟩
    · simpa using isTangentVector_range_real_mul (hc.contMDiff k) (σ t k) 1
    · rw [e₃]
      exact sq_eq_norm_mul_turn e₂
  · rintro ⟨ϑ, hϑ, hδ, h⟩
    have key : ∀ t ∈ Icc t₀ t₁, ∃ σ : Fin d → Circle, q (fun j => c j (σ j)) = γ t ∧
        frameDet q c σ (Ψ t) ≠ 0 ∧ Complex.exp (ϑ t * Complex.I) = turn (frameDet q c σ (Ψ t)) := by
      intro t ht
      obtain ⟨p, τ, D, h₁, h₂, h₃, h₄, h₅⟩ := h t ht
      choose σ hσ using fun k => (h₂ k).1
      obtain rfl : (fun k => c k (σ k)) = p := funext hσ
      choose r hr using fun k => (isTangentVector_range_iff (hc.contMDiff k) (hc.injective k)
        (hc.velocity_ne_zero k)).1 (h₂ k).2
      have hD : D = (∏ k, (r k : ℂ)) * frameDet q c σ (Ψ t) := by
        rw [h₃, frameDet, ← Matrix.det_mul_row]
        congr 1
        ext i k
        change Ψ t (quotientDeriv q (fun j => c j (σ j)) (Pi.single k (τ k))) i =
          r k * Ψ t (quotientDeriv q (fun j => c j (σ j)) (Pi.single k (velocity (c k) (σ k)))) i
        rw [hr k, show (r k : ℂ) * velocity (c k) (σ k) = (r k : ℂ) • velocity (c k) (σ k)
          from rfl, Pi.single_smul, map_smul, map_smul]
        rfl
      have hn : ((‖D‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 h₄)
      have hr0 : ∀ k, turn (r k : ℂ) = 1 := fun k => by
        have h0 : (r k : ℂ) ≠ 0 :=
          Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul (hD ▸ h₄)) k (Finset.mem_univ k)
        rw [turn, div_pow, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow |r k|, sq_abs,
          Complex.ofReal_pow, div_self (pow_ne_zero 2 h0)]
      refine ⟨σ, h₁, right_ne_zero_of_mul (hD ▸ h₄), ?_⟩
      rw [← mul_right_inj' hn, ← h₅, sq_eq_norm_mul_turn h₄, hD, turn_mul, turn_prod]
      simp [hr0]
    choose! σ hσ using key
    exact ⟨σ, ϑ, hϑ, hδ.symm, hσ⟩

end Published2.Links.WhitneyPolygon
