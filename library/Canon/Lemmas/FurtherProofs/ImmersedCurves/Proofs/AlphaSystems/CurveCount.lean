/-
Curves which together do not separate a closed surface number at most its genus.
-/
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.DiagramExistence.CutGenus

/-!
# Counting curves which do not separate

Disjoint simple closed curves of a closed surface with connected complement form, in the standard
surface, a cut system, whose size the Euler characteristic bounds.

These are lemmas of
`Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.Proofs.CurveCount`, over fewer files.

## Main results

* `Surface.IsOfType.card_le_of_isConnected_compl`.
-/

noncomputable section

open Set Function
open Surface

namespace FurtherProofs.ImmersedCurves

namespace Surface

/-- **Curves which together do not separate number at most the genus.** -/
theorem IsOfType.card_le_of_isConnected_compl {X : Type*} [TopologicalSpace X] {g n : ℕ}
    (hX : IsOfType X g 0 0) {a : Fin n → Set X} (ha : ∀ i, IsSimpleClosedCurve (a i))
    (had : Pairwise (Disjoint on a)) (hac : IsConnected (⋃ i, a i)ᶜ) : n ≤ g := by
  obtain ⟨d⟩ := hX.nonempty_homeomorph_standardCollar
  set M := Canon.StandardCollar.surface g
  have : ConnectedSpace M.carrier :=
    inferInstanceAs (ConnectedSpace (Canon.HandlebodyProfile.Surface g))
  obtain ⟨G, z, -, hz⟩ := exists_homeomorph_forall_image_eq_range
    (fun i => (ha i).image d.symm.isEmbedding)
    (fun i j hij => (disjoint_image_iff d.symm.injective).2 (had hij))
  let k : M.carrier ≃ₜ X := G.symm.trans d
  have hzr : ∀ i, (z i).range = k ⁻¹' a i := fun i => by
    rw [← hz i, ← image_comp, show ⇑G ∘ ⇑d.symm = ⇑k.symm from rfl, k.image_symm]
  have hcut : Canon.IsCutSystem z := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · show Disjoint (z i).range (z j).range
      rw [hzr, hzr]
      exact (had hij).preimage _
    · rw [iUnion_congr hzr, ← preimage_iUnion, ← preimage_compl, ← k.image_symm]
      exact hac.image _ k.symm.continuous.continuousOn
  have := Canon.IsCutSystem.eulerChar_le (S := M) (Canon.StandardSurface.hasEulerChar_surface g)
    hcut
  omega

end Surface

end FurtherProofs.ImmersedCurves
