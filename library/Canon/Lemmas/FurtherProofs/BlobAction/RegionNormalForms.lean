/-
Normal forms of blob diagrams in a region modulo degenerate ones.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.RegionChains

/-!
# Normal forms of the diagrams in a region
-/

open CategoryTheory Opposite Function PLBlob PLBlob.SystemOfFields PLBlob.LocalRelations
open scoped Classical

universe w

namespace FurtherProofs.BlobAction

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]
  {U : LocalRelations S K} {C : Set (S.Field X.boundary)} {r : Region S X}

/-- Each diagram in a region is a combination of diagrams on balls of the region, modulo degenerate
ones. -/
theorem chainsIn_labelsIn_le (m : ℕ) : chainsIn (labelsIn U C r) m ≤
    degenerateChains U C r m ⊔ chainsIn (outermost r.blobs (labelsIn U C r)) m := by
  refine chainsIn_le_sup (isCollapse r).res_mem (fun Q => ?_) (fun {D Q b} hD hDQ hb hbD => ?_)
    (fun {D Q} hD hQ => ?_) m
  · by_cases hQ : ∀ b ∈ Q, ∃ D ∈ r.blobs, b ≤ D
    · exact .inr hQ
    · refine .inl (eq_bot_iff.2 (labelsIn_induction fun x v h _ => absurd h.1 hQ))
  · refine labelsIn_induction (N := (labelsIn U C r (insert D Q)).map
      (SignedTuples.res (U.labels C) (Finset.subset_insert D Q))) fun x v h hx => ?_
    have hmin : ¬Minimal (· ∈ insert D Q) D := fun h' =>
      h.not_le hD hDQ b hb (h'.2 (Finset.mem_insert_of_mem hb) hbD)
    exact ⟨_, config_mem_labelsIn (h.insert_ball hD) v, res_config_of_not_minimal
      (isDiagram_insert_of_not_minimal hx (h.isCut_insert hD) hmin) _
        (Finset.erase_insert hDQ).symm (Finset.mem_insert_self D Q) hmin⟩
  · exact labelsIn_induction fun x v h _ => config_mem_iSup hD h (.inl hQ)

end FurtherProofs.BlobAction
