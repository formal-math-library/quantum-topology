/-
The Kontsevich integral of a Morse link as the integral of a function with values in the chord
diagrams.
-/
import Canon.Lemmas.Kontsevich.Link.BridgeMorse

/-!
# The formula of the Kontsevich integral

The term of degree `m` of the Kontsevich integral of a Morse link is an integral over `m` heights of
a sum over the pairings with values in the space of unframed chord diagrams.  The integral
converges.

## Main results

* `Kontsevich.map_integral_eq_integral`
-/

open ChordDiagram MeasureTheory Set

noncomputable section

namespace Kontsevich

open LinkInvariance

variable {n : ℕ} {L : Link3 n}

/-- **The formula of `Kontsevich.integral`.**  For a Morse link the integral over the regular levels
`t₁ > … > t_m` of the sum over all pairings `P` of `(-1)^↓ D_P ∏ (dz_j - dz_j') / (z_j - z_j')`,
with values in the space of unframed chord diagrams, converges, and it is `(2πi)^m` times the term
of degree `m` of the Kontsevich integral.  An integral of vectors is read here through the linear
functionals `ℓ`. -/
theorem map_integral_eq_integral (hL : L.IsMorse) (m : ℕ) {f : (Fin m → ℝ) → ReducedSpace ℂ n}
    (hf : ∀ τ, f τ =
      ∑ᶠ P ∈ {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ) | ∀ j, integral.IsChord L (τ j) (P j)},
        integral.weight L P •
          ReducedSpace.of ℂ (ofEndpoints fun j b => bif b then (P j).2 else (P j).1))
    (ℓ : ReducedSpace ℂ n →ₗ[ℂ] ℂ) :
    IntegrableOn (fun τ => ℓ (f τ)) (integral.levels L m) ∧
      ℓ (integral L m) = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
        ∫ τ in integral.levels L m, ℓ (f τ) := by
  classical
  obtain ⟨M, hP⟩ := exists_linkPicture_presents hL
  obtain ⟨P, φ, s, hs⟩ := LinkPicture.presents_iff.1 hP
  have hfin := OnCircles.finite_order n m
  have hℓ : ∀ τ ∈ integral.levels L m, ℓ (f τ) = ∑ D ∈ hfin.toFinset,
      integral.integrand L m D τ * ℓ (ReducedSpace.of ℂ D) := by
    intro τ hτ
    have hA : {Q : Fin m → (Fin n × ℝ) × (Fin n × ℝ) |
        ∀ j, integral.IsChord L (τ j) (Q j)}.Finite := by
      refine (finite_range fun (w : Fin m → Fin M.c × Fin M.c) j =>
        edgeChord L P φ s (w j) (τ j)).subset fun Q hQ => ?_
      choose e f _ _ _ hq using fun j => hs.exists_edgeChord_of_isChord (hτ.2 j) (hQ j)
      exact ⟨fun j => (e j, f j), (funext hq).symm⟩
    have hD : ∀ D, integral.integrand L m D τ = ∑ Q ∈ hA.toFinset with
        ofEndpoints (fun j b => bif b then (Q j).2 else (Q j).1) = D, integral.weight L Q := by
      intro D
      refine finsum_mem_eq_sum_of_inter_support_eq _ (congrArg (· ∩ _) (Set.ext fun Q => ?_))
      simp [integral.pairings]
    simp only [hf, finsum_mem_eq_finite_toFinset_sum _ hA, map_sum, map_smul, smul_eq_mul, hD,
      Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (t := hfin.toFinset)
      (g := fun Q : Fin m → (Fin n × ℝ) × (Fin n × ℝ) =>
        ofEndpoints fun j b => bif b then (Q j).2 else (Q j).1)
      fun Q _ => hfin.mem_toFinset.2 (order_ofEndpoints _)]
    refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun Q hQ => ?_
    rw [(Finset.mem_filter.1 hQ).2]
  have hint : ∀ D, IntegrableOn (fun τ => integral.integrand L m D τ * ℓ (ReducedSpace.of ℂ D))
      (integral.levels L m) := by
    intro D
    by_cases hD : D.HasIsolatedChord
    · simp only [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD, map_zero, mul_zero]
      exact integrableOn_zero
    · exact (isConvergent_of_isMorse hL m D hD).mul_const _
  have hS : MeasurableSet (integral.levels L m) := hs.measurableSet_regular m
  have hsum : IntegrableOn (fun τ => ∑ D ∈ hfin.toFinset,
      integral.integrand L m D τ * ℓ (ReducedSpace.of ℂ D)) (integral.levels L m) :=
    integrable_finsetSum _ fun D _ => hint D
  refine ⟨hsum.congr_fun (fun τ hτ => (hℓ τ hτ).symm) hS, ?_⟩
  rw [setIntegral_congr_fun hS hℓ, integral_finsetSum _ fun D _ => hint D, Finset.mul_sum]
  refine (congrArg ℓ (finsum_mem_eq_finite_toFinset_sum (s := {D : OnCircles n | D.order = m})
    (fun D => integral.coefficient L m D • ReducedSpace.of ℂ D) hfin)).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [map_smul, smul_eq_mul, integral.coefficient_eq, integral_mul_const, mul_assoc]

end Kontsevich

end
