/-
Integration over the space of the fixed stable maps with boundary.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BorderedSpace
import Canon.Lemmas.GromovWitten.FixedMaps.FixedOrbifold

/-!
# Integration over the fixed maps with boundary

The fixed maps with boundary that have a closed part form the same space as the closed fixed maps.
A disc of winding `μ` has `μ` automorphisms, so that the integral is divided by the product of the
windings.

## Main definitions

* `GromovWitten.FixedMaps.borderedIntegral`: integration over the fixed maps with boundary.

## Main results

* `GromovWitten.FixedMaps.card_joinFixed_eq`: the number of automorphisms.
* `GromovWitten.FixedMaps.isOrbifoldIntegral_borderedIntegral`: it is the integral of an orbifold.
* `GromovWitten.FixedMaps.borderedIntegral_pullback`: the integral of a class of the closed part.
-/

noncomputable section

namespace GromovWitten.FixedMaps

variable {P Q : ℕ} {g n d h : ℕ} {μ : Fin h → ℕ} {ε : ℝ} {hP : 0 < P} {hQ : 0 < Q}
  {hPQ : P.Coprime Q} {hμ : ∀ j, 0 < μ j} {hgd : 0 < d ∨ 2 < 2 * g + (h + n)}

/-- The number of automorphisms of a closed map with discs. -/
theorem card_joinFixed_eq (x : FixedSpace g h n d) :
    BorderedMap.card (joinFixed ε hP hQ hPQ hμ x : BorderedMap.Moduli P Q ε g n d μ) =
      (∏ j, μ j) * x.automorphismCount := by
  obtain ⟨F, hx, hF⟩ := x.2
  rw [card_joinFixed hx hF, FixedSpace.automorphismCount_eq hx, mul_comm]

/-- **Integration over the fixed maps with boundary.**  A map with `a` automorphisms counts
`1 / a`. -/
def borderedIntegral (ε : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) (hμ : ∀ j, 0 < μ j)
    (hgd : 0 < d ∨ 2 < 2 * g + (h + n)) :
    ComplexCohomology (BorderedMap.fixedLocus P Q ε g n d μ) →ₗ[ℂ] ℂ :=
  (∏ j, (μ j : ℂ))⁻¹ • FixedSpace.integral ∘ₗ (ComplexCohomology.pullback
    (joinFixedHomeomorph ε hP hQ hPQ hμ hgd : C(FixedSpace g h n d, _))).toLinearMap

/-- The integral is that of an orbifold in which the weights are the numbers of automorphisms. -/
theorem isOrbifoldIntegral_borderedIntegral :
    have := (joinFixedHomeomorph ε hP hQ hPQ hμ hgd).t2Space
    have := (joinFixedHomeomorph ε hP hQ hPQ hμ hgd).compactSpace
    StableMappingClass.Moduli.IsOrbifoldIntegral
      (fun x : BorderedMap.fixedLocus P Q ε g n d μ => BorderedMap.card x.1)
      (borderedIntegral ε hP hQ hPQ hμ hgd) := by
  intro _ _
  have h := FixedSpace.isOrbifoldIntegral_integral.map
    (weight' := fun x : BorderedMap.fixedLocus P Q ε g n d μ => BorderedMap.card x.1)
    (joinFixedHomeomorph ε hP hQ hPQ hμ hgd)
    (Finset.prod_ne_zero_iff.2 fun j _ => (hμ j).ne') (card_joinFixed_eq (hPQ := hPQ))
  rwa [Nat.cast_prod] at h

/-- The integral of a class that depends on the closed part alone. -/
theorem borderedIntegral_pullback (x : ComplexCohomology (FixedSpace g h n d)) :
    borderedIntegral ε hP hQ hPQ hμ hgd (ComplexCohomology.pullback
      ((joinFixedHomeomorph ε hP hQ hPQ hμ hgd).symm : C(_, FixedSpace g h n d)) x) =
      (∏ j, (μ j : ℂ))⁻¹ * FixedSpace.integral x := by
  rw [borderedIntegral, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    smul_eq_mul]
  congr 2
  refine (AlgebraicTopology.singularCohomologyRingMap_map ℂ _ _ _).trans ?_
  rw [Homeomorph.symm_comp_toContinuousMap]
  exact congrArg (fun f : _ →ₐ[ℂ] _ => f x) (AlgebraicTopology.singularCohomologyRingMap_id ℂ)

end GromovWitten.FixedMaps
