/-
A confined pair with a form that tames on a given compact set.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExactPair
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalTaming

/-!
# Confined pairs with large compact sets

The compact set of a confined pair contains the holomorphic discs.  An exact form that tames on a
larger compact set serves as well, if there is one.  In the suspension of a pair that does not move
there is one for every compact set.

## Main results

* `SeidelSmith.IsExactPair.isConfinedPair`: exact pairs that contain the discs are confined.
* `SeidelSmith.IsComparison.exists_isConfinedPair_superset`: the comparison of a pair with itself.
-/

open Set Metric HeegaardFloer EmbeddedKahler FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

/-- An exact pair is confined if its compact set contains the holomorphic discs. -/
theorem IsExactPair.isConfinedPair {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {Tα Tβ K : Set X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W} {θ : W → W →L[ℝ] ℝ} {gα gβ : W → ℝ}
    (h : IsExactPair Tα Tβ J e θ gα gβ K) (hK : ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ,
      ∀ u : C(closedBall (0 : ℂ) 1, X), IsWhitneyDisk Tα Tβ x y u →
        IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u → ∀ z, u z ∈ K) :
    IsConfinedPair Tα Tβ J e θ gα gβ K where
  straight := h.straight
  tamedPath := h.tamedPath
  isClosed_fst := h.isStripTarget.isClosed_one
  isClosed_snd := h.isStripTarget.isClosed_zero
  finite_inter := h.finite_inter
  contMDiff := h.contMDiff
  isClosedEmbedding := h.isClosedEmbedding
  injective_mfderiv := h.isStripTarget.injective_mfderiv
  contDiff_form := h.contDiff_form
  contDiff_fst := h.contDiff_one
  contDiff_snd := h.contDiff_zero
  isPrimitiveOn_fst := h.isPrimitiveOn_one
  isPrimitiveOn_snd := h.isPrimitiveOn_zero
  isCompact := h.isCompact
  taming_pos := h.taming_pos
  mem_of_disc := hK

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  {ι : M → E} {L V : Set M} {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {deg : M → ℤ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)}

/-- **The comparison of a pair with itself is confined**, with a form that tames on any given
compact set. -/
theorem IsComparison.exists_isConfinedPair_superset
    (hA : IsComparison J (fun _ => id) L V (fun _ => deg) A) (hι : IsKahlerEmbedding (d := d) ι)
    (hJ : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x (v : Fin d → ℂ), v ≠ 0 → 0 < inducedForm ι x v (J t s x v))
    (hT : IsStraightPair (d := d) L V) (hL : IsExactSubset (d := d) ι L)
    (hV : IsExactSubset (d := d) ι V) {K : Set (M × PlanePair)} (hK : IsCompact K) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W)
      (e : M × PlanePair → W) (θ : W → W →L[ℝ] ℝ) (kα kβ : W → ℝ) (K' : Set (M × PlanePair))
      (ℓ : W →L[ℝ] E), K ⊆ K' ∧
        IsConfinedPair (restingSet L) (movingSet (fun _ => id) V) A e θ kα kβ K' ∧
        ∀ p, ℓ (e p) = ι p.1 := by
  obtain ⟨O, hO, -⟩ := hA.exists_isSuspension
  obtain ⟨W, _, _, _, e, θ, kα, kβ, K', h⟩ := hA.exists_isConfinedPair
  obtain ⟨k, hk, hkV⟩ := hV
  have hF : IsExactMotion (d := d) ι (fun _ => id) (fun _ => id) V :=
    ⟨contMDiff_snd, contMDiff_snd, fun _ _ => rfl, fun _ _ => rfl, fun _ => k,
      hk.comp contMDiff_snd, fun _ _ => hkV⟩
  have hT' : IsStraightPair (d := d) L (id '' V) := (image_id V).symm ▸ hT
  obtain ⟨e', θ', g₀, g₁, h'⟩ := hO.exists_isExactTaming (fun _ => hJ _) hι hF hT' hT' hL
    (h.isCompact.union hK)
  have h1 := (h'.prodMk (hι.1.contMDiff.comp (contMDiff_fst.comp contMDiff_ofJoined))).isExactPair
    h.straight h.tamedPath h.isStripTarget
  exact ⟨_, _, _, inferInstance, _, _, _, _, _,
    (ContinuousLinearMap.snd ℝ _ E).comp (ContinuousLinearMap.fst ℝ _ W), subset_union_right,
    h1.isConfinedPair fun x hx y hy u hu hu' z => .inl (h.mem_of_disc x hx y hy u hu hu' z),
    fun _ => rfl⟩

end SeidelSmith
