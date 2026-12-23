/-
The gluing map of a Heegaard splitting of two pieces.
-/
import Canon.Lemmas.Links3.Heegaard.HandlebodyDouble
import Canon.Lemmas.Manifold3.HeegaardGluingMap
import Canon.Published3.Heegaard.GluingMap

/-!
# The gluing map of a Heegaard splitting of two pieces

The proofs choose parametrisations of the two pieces of a Heegaard splitting by the standard
handlebody, and a gluing map for them.  It is the official gluing map of these parametrisations.

## Main results

* `Published3.Links.HeegaardGluing.isGluingMap_iff_eq`
-/

open Manifold3 Published3.Heegaard Topology

namespace Published3.Links.HeegaardGluing

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}

/-- The official gluing map of the parametrised pieces of a Heegaard splitting is the chosen one. -/
theorem isGluingMap_iff_eq (h : IsHeegaardSplitting g H₁ H₂)
    (S : frontier (handlebody g) ≃ₜ frontier (handlebody g)) :
    IsGluingMap h.fstEmbedding h.sndEmbedding S ↔
      S = ((boundaryHomeo g).trans h.gluingMap).trans (boundaryHomeo g).symm := by
  have hS := fun x => h.sndEmbedding_gluingMap (boundaryHomeo g x)
  constructor
  · intro hT
    ext1 x
    obtain ⟨_, e⟩ := (hT.inl_eq_inr_iff _ _).1 (hS x).symm
    exact Subtype.ext e
  · rintro rfl
    have : CompactSpace (handlebody g) := isCompact_iff_compactSpace.1 (isCompact_handlebody g)
    refine ⟨.of_surjective_continuous ?_ (h.isEmbedding_fstEmbedding.continuous.sumElim
      h.isEmbedding_sndEmbedding.continuous), h.isEmbedding_fstEmbedding.injective,
      h.isEmbedding_sndEmbedding.injective, fun x y => ⟨fun e => ?_, fun ⟨hx, e⟩ => ?_⟩⟩
    · rw [← Set.range_eq_univ, Set.Sum.elim_range, h.range_union_range]
    · have hx := (h.fstEmbedding_mem_range_iff x).1 ⟨y, e.symm⟩
      exact ⟨hx, congrArg Subtype.val (h.isEmbedding_sndEmbedding.injective ((hS ⟨x, hx⟩).trans e))⟩
    · exact (hS ⟨x, hx⟩).symm.trans (congrArg h.sndEmbedding (Subtype.ext e))

end Published3.Links.HeegaardGluing
