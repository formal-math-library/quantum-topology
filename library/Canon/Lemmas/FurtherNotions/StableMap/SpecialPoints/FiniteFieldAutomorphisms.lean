import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.WeierstrassPlaces

/-!
# Finitely many automorphisms of a function field preserve sufficiently many places

In genus at least two the Weierstrass places are preserved by every automorphism, so there are only
finitely many automorphisms.

## Main results

* `FurtherNotions.StableMap.finite_algEquiv`: finiteness for stable marked curves.
-/

open AlgebraicSet CurveField Checks.IdealPointModel

namespace FurtherNotions.StableMap

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  [CharZero k]

/-- Finitely many automorphisms preserve a set of places that is not empty. -/
theorem finite_algEquiv_of_nonempty {B : Set (Place k K)} (hB : B.Finite) (hne : B.Nonempty)
    (h : 2 < 2 * genus k K + B.ncard) :
    {σ : K ≃ₐ[k] K | ∀ v ∈ B, placeMap σ v ∈ B}.Finite := by
  obtain ⟨p, hp⟩ := hne
  refine Set.Finite.of_finite_fibers (fun σ : K ≃ₐ[k] K => placeMap σ p)
    (hB.subset (by rintro _ ⟨σ, hσ, rfl⟩; exact hσ p hp)) ?_
  rintro _ ⟨τ, hτ, rfl⟩
  have hmul (σ : K ≃ₐ[k] K) (v w : Place k K) (hvw : placeMap σ v = placeMap τ w) :
      placeMap (τ⁻¹ * σ) v = w :=
    (placeMap_bijective τ).1 <| by
      rw [← hvw]
      exact congrArg (placeMap · v) (mul_inv_cancel_left τ σ)
  have himage : placeMap τ '' B = B := Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.2 hτ)
    (Set.ncard_image_of_injective _ (placeMap_bijective τ).1).ge hB
  refine ((finite_setOf_placeMap_eq hB h p).image (τ * ·)).subset fun σ hσ =>
    ⟨τ⁻¹ * σ, ⟨hmul σ p p hσ.2, fun v hv => ?_⟩, mul_inv_cancel_left τ σ⟩
  obtain ⟨w, hw, hvw⟩ := himage.symm ▸ hσ.1 v hv
  exact hmul σ v w hvw.symm ▸ hw

/-- **The function field of a curve has only finitely many automorphisms that preserve a set of
places** with three elements in genus zero and one in genus one. -/
theorem finite_algEquiv {B : Set (Place k K)} (hB : B.Finite)
    (h : 2 < 2 * genus k K + B.ncard) :
    {σ : K ≃ₐ[k] K | ∀ v ∈ B, placeMap σ v ∈ B}.Finite := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · rw [Set.ncard_empty] at h
    obtain ⟨h1, h2⟩ := finite_and_nonempty_weierstrassPlaces (k := k) (K := K) (by omega)
    refine (finite_algEquiv_of_nonempty h1 h2 (by omega)).subset fun σ _ v hv => ?_
    exact IsWeierstrassPlace.map hv σ
  · exact finite_algEquiv_of_nonempty hB hne h

end FurtherNotions.StableMap
