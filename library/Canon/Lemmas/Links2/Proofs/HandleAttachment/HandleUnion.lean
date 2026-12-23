import Canon.Lemmas.FundamentalGroup.HandleUnion
import Canon.Published2.HandleAttachment.Basic

/-!
# Spaces with handles of index two

The proofs on the fundamental group use a space that is the union of a closed copy of `B` and of
closed handles `D × D`, `D` the closed disc, with their attaching circles. For finitely many handles
this says that the space comes from `B` by attaching handles in the official sense, and that the
attaching circles are the restrictions of the attaching maps to the circles over the centre of the
second disc.
-/

open Metric Set Topology

namespace Published2.Links.HandleAttachment

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] {ι : Type*} {n : ℕ}

/-- **The unions with handles of the proofs are the official attachments of handles** `D² × D²`: for
a family of handles numbered by `σ`, the space is such a union exactly if it arises by attaching the
handles along some maps `φ j` of `S¹ × D²`, with attaching circles `a ↦ φ j (a, 0)`. The proofs have
no boundary of `B`, so the maps may have any values. -/
theorem isHandleUnion_iff (σ : Fin n ≃ ι) (i : C(B, X))
    (e : ι → C(closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1, X)) (att : ι → C(Circle, B)) :
    FundamentalGroup.IsHandleUnion i e att ↔
      ∃ φ : Fin n → sphere (0 : ℂ) 1 × closedBall (0 : ℂ) 1 → B,
        HandleAttachment.IsAttachment φ i (fun j => e (σ j)) univ ∧
          ∀ (j : Fin n) (a : Circle), att (σ j) a =
            φ j (⟨a, mem_sphere_zero_iff_norm.2 a.norm_coe⟩, ⟨0, mem_closedBall_self zero_le_one⟩) := by
  constructor
  · intro h
    have hex (j : Fin n) (p : sphere (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
        ∃ z, i z = e (σ j) (⟨p.1, sphere_subset_closedBall p.1.2⟩, p.2) :=
      (h.meet (σ j) _).2 (mem_sphere_zero_iff_norm.1 p.1.2)
    choose φ hφ using hex
    refine ⟨φ, ⟨h.isClosedEmbedding, fun j => h.isClosedEmbedding_handle _, fun _ _ => mem_univ _,
      fun j x y => (hφ j (x, y)).symm, fun j p z hz => (h.meet (σ j) p).1 ⟨z, hz.symm⟩,
      fun j k hjk => Set.disjoint_left.2 ?_, eq_univ_of_forall fun x => ?_⟩, fun j a => ?_⟩
    · rintro _ ⟨q, rfl⟩ ⟨q', hq'⟩
      exact hjk (σ.injective (h.disjoint _ _ _ _ hq'.symm))
    · rcases h.cover x with hx | ⟨k, hk⟩
      · exact .inl hx
      · exact .inr (mem_iUnion.2 ⟨σ.symm k, by simpa using hk⟩)
    · exact h.isClosedEmbedding.injective ((h.attach (σ j) a _ rfl rfl).trans (hφ j _).symm)
  · rintro ⟨φ, h, hatt⟩
    have hσ (k : ι) : ∃ j, σ j = k := σ.surjective k
    refine ⟨h.isClosedEmbedding_base, fun k => ?_, fun x => ?_, fun k q => ?_, fun k l q q' hq => ?_,
      fun k a q h1 h2 => ?_⟩
    · obtain ⟨j, rfl⟩ := hσ k
      exact h.isClosedEmbedding_handle j
    · rcases (h.union ▸ mem_univ x : x ∈ range i ∪ ⋃ j, range (e (σ j))) with hx | hx
      · exact .inl hx
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        exact .inr ⟨σ j, hj⟩
    · obtain ⟨j, rfl⟩ := hσ k
      exact ⟨fun ⟨z, hz⟩ => h.norm_eq_one j q z hz.symm, fun hq =>
        ⟨φ j (⟨q.1, mem_sphere_zero_iff_norm.2 hq⟩, q.2), (h.glue j _ _).symm⟩⟩
    · obtain ⟨j, rfl⟩ := hσ k
      obtain ⟨m, rfl⟩ := hσ l
      by_contra hne
      exact Set.disjoint_left.1 (h.disjoint fun hjm => hne (congrArg σ hjm)) ⟨q, rfl⟩ ⟨q', hq.symm⟩
    · obtain ⟨j, rfl⟩ := hσ k
      rw [hatt, ← h.glue]
      exact congrArg _ (Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm))

end Published2.Links.HandleAttachment
