/-
One-forms on isomorphic bundles if the ends are numbered in another way.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Reindexed
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.CarriedForms

/-!
# One-forms on isomorphic bundles and the numbering of the ends

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed.areCarried_iff`: one-forms correspond
  for every numbering of the ends.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.areCarried_of_areSymmetric`: one-forms on one
  bundle which correspond under an automorphism.
-/

open scoped Quaternion
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T T' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ κ' : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {N' : κ' → SliceDatum J} {ε' : κ' → ℝ} {W : F.Ends N ε} {W' : F'.Ends N ε} {V : F.Ends N' ε'}
  {V' : F'.Ends N' ε'} {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {A A' : M → FormSpace}

/-- **One-forms which correspond** under an isomorphism, for the ends in another order. -/
theorem IsReindexed.areCarried_iff {e : κ' ≃ κ} (h : V.IsReindexed W e) (h' : V'.IsReindexed W' e)
    (hG : ∀ k, HEq (G' k) (G (e k))) : V'.AreCarried V G' A' A ↔ W'.AreCarried W G A' A := by
  refine h'.elim (motive := fun {N' ε'} V' => ∀ (V : F.Ends N' ε')
    (G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])), V.IsReindexed W e →
      (∀ k, HEq (G' k) (G (e k))) → (V'.AreCarried V G' A' A ↔ W'.AreCarried W G A' A))
        (fun V G' h hG => ?_) V G' h hG
  obtain rfl : G' = fun k => G (e k) := funext fun k => eq_of_heq (hG k)
  have h1 (k : κ') : V.endAt k = W.endAt (e k) := eq_of_heq (h.endAt_heq k)
  refine exists_congr fun U => exists_congr fun b => and_congr_right fun _ => and_congr_left
    fun _ => exists_congr fun R => ?_
  simp only [h1]
  exact ⟨fun h => e.surjective.forall.2 h, fun h k => h (e k)⟩

/-- One-forms which correspond under an automorphism. -/
theorem areCarried_of_areSymmetric [I.Boundaryless] (h : F.AreSymmetric (W.symmetries G) A A') :
    W.AreCarried W G A' A := by
  obtain ⟨U, ⟨-, R, hR⟩, b, h, rfl⟩ := h
  exact ⟨U, b, h.isBundleMap, ⟨R, fun k t ht => ⟨fun _ => rfl, hR k t ht⟩⟩, h.carry_apply A⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
