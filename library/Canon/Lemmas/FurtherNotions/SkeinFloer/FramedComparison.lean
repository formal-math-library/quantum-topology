/-
Perverse sheaves of the framed Lagrangians in the twisted character variety.
-/
import Canon.Lemmas.FurtherTheory.SkeinFloer.FramedMarking
import Canon.Lemmas.FurtherNotions.SkeinFloer.FramedPair

/-!
# Perverse sheaves of the framed Lagrangians

The framed Lagrangians of a Heegaard splitting can be taken in the twisted character variety or in
any other model of it, with any spin structures: the perverse sheaves are the same.

## Main results

* `FurtherNotions.isPerverseSheafOfPair_framedLagrangians_iff`
-/

open FarTopology.SkeinFloer hiding Coord IsPerverseSheafOfPair
open FurtherTheory.LagrangianFloer Set
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}
  {h : Manifold3.IsHeegaardSplitting g U₀ U₁}

/-- **The framed Lagrangians in the twisted character variety** have the perverse sheaves of all
framed Lagrangians with the same base point and standard generators, for all spin structures. -/
theorem isPerverseSheafOfPair_framedLagrangians_iff (L : FramedLagrangians h)
    {L₀ L₁ : SpinLagrangian (isHolomorphicSymplecticForm_form g)}
    (hL₀ : L₀.carrier = framedLagrangian (inter_subset_left (t := U₁)) _ L.generators)
    (hL₁ : L₁.carrier = framedLagrangian (inter_subset_right (s := U₀)) _ L.generators)
    {j : L.intersection → TwistedCharacterVariety (g + 1)} (hj : IsIntersection ⟨L₀, L₁⟩ j)
    (hj' : ∀ x ρ, (∀ s, (ρ.1 (.of (s.map Fin.castSucc Fin.castSucc))).1 = matrixAt x.1 s) →
      (ρ.1 (.of (.inl (Fin.last g)))).1 = !![Complex.I, 0; 0, -Complex.I] →
      (ρ.1 (.of (.inr (Fin.last g)))).1 = !![0, 1; -1, 0] → j x = TwistedCharacterVariety.mk ρ)
    (k : Type) [CommRing k] (K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))) :
    IsPerverseSheafOfPair k hj K ↔ IsPerverseSheafOfPair k L.isIntersection K := by
  obtain ⟨A, m, hm, hm', hf, h₀, h₁⟩ :=
    exists_explicitPair h ⟨L.basePoint, L.basePoint.2.1⟩ L.generators
  obtain ⟨i, hi, hmi, hK⟩ := L.exists_isPerverseSheafOfPair_explicit_iff hm hm' hf h₀ h₁
  obtain ⟨ι, hι, h1, h2, h3, hι₀, hι₁⟩ := exists_isOpenEmbedding hm hm' hf h₀ h₁
  obtain ⟨w₀, w₁, hw₀, hw₁⟩ := FurtherTheory.SkeinFloer.exists_words h _ L.generators
  have hs₀ := FramedLagrangians.simplyConnectedSpace_preimage hm.isEmbedding
    (hm' ▸ fun _ hx => hx.1) (FurtherTheory.SkeinFloer.simplyConnectedSpace_factoringTuples
      ((inclusionMap inter_subset_left _).comp L.generators.toMonoidHom) hw₀).1
  have hs₁ := FramedLagrangians.simplyConnectedSpace_preimage hm.isEmbedding
    (hm' ▸ fun _ hx => hx.1) (FurtherTheory.SkeinFloer.simplyConnectedSpace_factoringTuples
      ((inclusionMap inter_subset_right _).comp L.generators.toMonoidHom) hw₁).1
  rw [← h₀] at hs₀
  rw [← h₁] at hs₁
  obtain rfl : j = ι ∘ i := funext fun x => by
    obtain ⟨ρ, hρ⟩ := exists_matrices_eq (MulEquiv.refl _)
      (stabilise_mem_twistedRepresentations x.2.1.1.1 x.2.1.1.2)
    obtain ⟨h1, h2, h3⟩ := (matrices_eq_stabilise_iff (commutatorProduct_of_mem x.2.1) ρ).1 hρ
    exact (hj' x ρ h1 h2 h3).trans (hι _ _ (hρ.trans (congrArg stabilise (hmi x).symm))).symm
  exact (isPerverseSheafOfPair_iff_of_isOpenEmbedding (B := ⟨L₀, L₁⟩) h1 h2 h3 (hι₀.trans hL₀.symm)
    (hι₁.trans hL₁.symm) hs₀ hs₁ k hi _ K).symm.trans (hK k K).symm

end FurtherNotions

end
