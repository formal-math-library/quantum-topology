import Canon.Bridge.Proofs.Heegaard.Tunnel.GluedCut
import Canon.Bridge.Proofs.Surface.MappingClass

/-!
# Sets moved by flows

When a chain of flows carries one set of a closed oriented three-manifold onto another, so does an
orientation-preserving diffeomorphism, the composite of the maps at time one.

## Main results

* `FurtherProofs.DInvariant.SmallFacts.exists_diffeomorph_of_isFlowMovable`: the diffeomorphism.
-/

open Set

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.SmallFacts

/-- A chain of flows gives an orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_of_isFlowMovable {M : Canon.ClosedOrientedManifold 3}
    {U V : Set M.carrier} (h : Canon.IsFlowMovable 3 U V) : ∃ f : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
      Canon.IsOrientationPreserving M.orientation M.orientation f ∧ f '' U = V := by
  induction h with
  | refl => exact ⟨.refl _ _ _, (Canon.IsSmoothlyIsotopicToId.id ∅).isOrientationPreserving _,
      image_id U⟩
  | tail _ hstep ih =>
    obtain ⟨f, hf, rfl⟩ := ih
    obtain ⟨ψ, Y, _, hψ, rfl⟩ := hstep
    have hinv : ∀ s x, ψ (-s) (ψ s x) = x := fun s x => by
      rw [← hψ.map_add, neg_add_cancel, hψ.map_zero]
    have hinv' : ∀ s x, ψ s (ψ (-s) x) = x := fun s x => by
      rw [← hψ.map_add, add_neg_cancel, hψ.map_zero]
    have hneg : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M.carrier => ψ (-p.1) p.2 :=
      hψ.contMDiff.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
    have hslice : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (ψ s) := fun s =>
      hψ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    have ho : Canon.IsOrientationPreserving M.orientation M.orientation (ψ 1) :=
      Canon.IsSmoothlyIsotopicToId.isOrientationPreserving _ (P := ∅)
        ⟨fun p => ψ p.1 p.2, fun p => ψ (-p.1) p.2, hψ.contMDiff, hneg, hinv, hinv',
          fun _ _ h => h.elim, hψ.map_zero, fun _ => rfl⟩
    exact ⟨f.trans ⟨⟨ψ 1, ψ (-1), hinv 1, hinv' 1⟩, hslice 1, hslice (-1)⟩,
      ho.comp hf ((hslice 1).mdifferentiable (by simp)) (f.contMDiff.mdifferentiable (by simp)),
      image_comp (ψ 1) f U⟩

end FurtherProofs.DInvariant.SmallFacts
