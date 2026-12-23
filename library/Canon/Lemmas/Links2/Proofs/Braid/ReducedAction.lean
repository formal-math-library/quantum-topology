/-
Artin's action with reduced words, and the official representation.
-/
import Canon.Braid.ArtinRepresentation
import Canon.Surface.Wajnryb.Proofs.Algebra.BraidIdentities

/-!
# Artin's action with reduced words

The proofs on the mapping class group decide identities of braids by Artin's action on a free group
with infinitely many letters, whose values are computed as reduced words.  It is the official
representation on the first letters, one for each strand, and fixes the other letters.

## Main results

* `Published2.Links.Braid.eq_reducedAction_iff`: the action is the extension of the official
  representation by the identity.
-/

namespace Published2.Links.Braid

open _root_.Braid Surface.Wajnryb

/-- **Artin's action with reduced words.**  The automorphism by which a braid on `n` strands acts in
the proofs is the one that extends its official automorphism of the free group on the first `n`
letters and fixes the other letters. -/
theorem eq_reducedAction_iff {n : ℕ} {b : BraidGroup n} {f : MulAut (FreeGroup ℕ)} :
    f = reducedAction n b ↔
      (∀ x, f (FreeGroup.map Fin.val x) = FreeGroup.map Fin.val (artinRepresentation n b x)) ∧
        ∀ k, n ≤ k → f (FreeGroup.of k) = FreeGroup.of k := by
  have h (x) : FreeGroup.map Fin.val (artinRepresentation n b x) =
      BraidGroup.artinAction n b (FreeGroup.map Fin.val x) :=
    map_val_artinRepresentation (fun i x => by
      rw [artinRepresentation, BraidGroup.lift_σ]
      rfl) b x
  rw [reducedAction_eq]
  refine ⟨?_, fun hf => MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun k => ?_)⟩
  · rintro rfl
    exact ⟨fun x => (h x).symm, fun k hk => artinAction_of_ge b hk⟩
  · rcases lt_or_ge k n with hk | hk
    · have := (hf.1 (FreeGroup.of ⟨k, hk⟩)).trans (h _)
      rwa [FreeGroup.map.of] at this
    · exact (hf.2 k hk).trans (artinAction_of_ge b hk).symm

end Published2.Links.Braid
