import Canon.Lemmas.FurtherTheory.ChargeChern.ActionLaws
import Canon.Lemmas.FurtherTheory.ChargeChern.ZeroSurgeryEuler
import Canon.Lemmas.FurtherTheorems.SurgeryNumber.ChernClass

/-!
# The surgery framed by zero on the unknot

The spinᶜ structures of `S¹ × S²`, the surgery with the coefficient `0` on the great circle, are
told apart by a degree, which conjugation changes to its negative.  The structure glued from
structures with the Chern classes `k` and `j` has the degree `(k + j) / 2`, along whatever tube of
the circle.

## Main results

* `FurtherTheorems.SurgeryNumber.exists_degree_greatCircle_zero`
-/

open FurtherTheory FurtherTheory.ChargeChern Knot.SphereTube Manifold3.IsChargeStructure
open SmoothEulerStructure
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheorems.SurgeryNumber

variable {M : Type} [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- **The degrees of the structures of `S¹ × S²`.** -/
theorem exists_degree_greatCircle_zero
    (hψ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o ψ) :
    ∃ D : SmoothEulerStructure (𝓡 3) M → ℤ, Function.Injective D ∧ (∀ σ, D σ.conj = -D σ) ∧
      ∀ (r : ℕ) (U : Knot.Tube greatCircle) (m x y k j : ℤ) (C l : Knot.Link (𝓡 3) M 1)
        (V : Knot.Tube C) (W : Knot.Tube l) (s : ℝ → ℝ) (w : ℝ → ℂ)
        (u : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y)
        (u₀ u₁ G : ∀ x : M, TangentSpace (𝓡 3) x) (hG : IsRelativeVectorField (𝓡 3) G),
        Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) U (fun _ => m) (fun _ => r) o ψ →
        r * x - m * y = 1 → (∀ t a θ : ℝ, V 0 (t, Complex.exp (a + θ * Complex.I)) =
          ψ (U 0 (y * t - r * θ, Complex.exp (a + (x * t - m * θ) * Complex.I)))) →
        IsChargeField U (fun _ => k) u →
        (∀ y ∈ U.exterior, u₀ (ψ y) = mfderiv (𝓡 3) (𝓡 3) ψ y (u y)) →
        Continuous s → Continuous w →
        (∀ t, l 0 t = V 0 (s t, w t) ∧ s (t + 2 * Real.pi) = s t + j * (2 * Real.pi)) →
        HasChernClassOn {innerCollar V 0} (solidTorus V 0) W u₁ → IsGluedField V u₀ u₁ G →
        k + j = 2 * D (SmoothEulerStructure.mk G hG) := by
  obtain ⟨f, α, hf, hα⟩ := exists_angle hψ
  obtain ⟨μ, hμ⟩ := exists_meridian hψ
  obtain ⟨D, hinj, -, hD, -⟩ := exists_degree_isEulerChernClass_iff hψ hf hα
  refine ⟨D, hinj, fun σ => ?_, ?_⟩
  · obtain ⟨c, hc, -⟩ := existsUnique_isEulerChernClass_zeroSurgery hψ o σ
    have h1 := (hD o _ _).1 hc
    have h2 := (hD o _ _).1 hc.conj
    rw [map_neg] at h2
    omega
  · intro r U m x y k j C l V W s w u u₀ u₁ G hG hU hd hV hu hu₀ hs hw hl hu₁ hgl
    obtain ⟨c, hc, hσ⟩ := exists_isEulerChernClass_fillingTube hU
      hd (by simpa using hV) hu hu₀ hs hw hl hu₁ hgl hG hψ.2.1 (μ := μ)
      fun x => by rw [hμ, Circle.coe_exp]; push_cast; rfl
    have hm := Manifold3.ZeroSurgery.windingHom_meridian hf hα 1 (μ := μ) fun s => by
      rw [hμ, Int.cast_one, mul_one]
    have h1 : (r : ℤ) * α c = 1 :=
      (map_zsmul α (r : ℤ) c).symm.trans ((congrArg α hc).trans hm)
    have h2 : (k * (r : ℤ) + j) * α c = 2 * D (SmoothEulerStructure.mk G hG) :=
      (map_zsmul α (k * (r : ℤ) + j) c).symm.trans ((hD o _ _).1 hσ)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨hr, hc'⟩ | ⟨hr, -⟩
    · rw [hr, hc'] at h2
      linarith
    · omega

end FurtherTheorems.SurgeryNumber
