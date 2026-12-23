/-
The limit of the integral of a framed knot and its push-offs.
-/
import Canon.Lemmas.Kontsevich.Pushoff.Exponential
import Canon.Lemmas.Kontsevich.Pushoff.Limit

/-!
# The limit of the integral of a framed knot and its push-offs

For every small `ε > 0` the integral `Z(K, K_ε)` is `exp (w Θ / 2)` times its unframed part, and the
unframed part tends to the unframed Kontsevich integral of `K`. So the values of linear functionals
at the terms of `Z(K, K_ε)` tend to their values at the terms of the framed integral
(`Kontsevich.Pushoff.tendsto_preliminaryFramedIntegral`).
-/

open ChordDiagram Filter Topology

noncomputable section

namespace Kontsevich

namespace Pushoff

/-- **The limit of the integral of a framed knot and its push-offs**, in every degree and tested by
linear functionals: it is the unframed integral times the exponential of the framing number. -/
theorem tendsto_preliminaryFramedIntegral (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.toLink.IsMorse)
    (hframing : ∀ s, deriv (fun u => K.toFun 0 u 2) s = 0 → ∀ᶠ u in 𝓝 s, K.framing 0 u 2 = 0)
    {w : ℤ} (hw : K.IsSelfLinkingNumber w) (m : ℕ) (φ : Space ℂ 1 →ₗ[ℂ] ℂ) :
    Tendsto (fun ε => φ (preliminaryFramedIntegral K ε m)) (𝓝[>] 0)
      (𝓝 (φ (framedIntegral K.toLink (fun _ => w) m))) := by
  obtain ⟨G, c, s, up, ξ, ε, η, h⟩ := exists_isArcs K hK hframing
  -- the value at the term of degree `m` as a sum of functionals of the unframed terms
  have hsum : ∀ x : Completed ℂ 1, φ ((framedIntegral.expTheta ((w : ℂ) / 2) *
      framedIntegral.toFramed x) m) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (φ ∘ₗ LinearMap.mulLeft ℂ (framedIntegral.expTheta ((w : ℂ) / 2) p.1 : Space ℂ 1) ∘ₗ
          unframedSection ℂ 1) (x p.2) := by
    intro x
    rw [Space.Completed.mul_apply, map_sum]
    rfl
  have hlim := tendsto_finsetSum (Finset.HasAntidiagonal.antidiagonal m) fun p _ =>
    h.tendsto_term p.2 (φ ∘ₗ LinearMap.mulLeft ℂ
      (framedIntegral.expTheta ((w : ℂ) / 2) p.1 : Space ℂ 1) ∘ₗ unframedSection ℂ 1)
  rw [framedIntegral_eq_mul, mul_comm, hsum]
  refine hlim.congr' ?_
  filter_upwards [eventually_eq_expTheta_mul_toFramed h hw] with u hu
  rw [hu, hsum]
  rfl

end Pushoff

end Kontsevich

end
