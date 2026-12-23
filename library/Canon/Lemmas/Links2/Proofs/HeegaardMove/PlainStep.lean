import Canon.Lemmas.FloerAnalysis.BP.PairFrame
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram

/-!
# Plain steps are the Heegaard moves that keep the genus

The proofs on extra basepoints join pointed diagrams with further points by steps that are neither
stabilisations nor destabilisations.  These are the official pointed Heegaard moves between diagrams
of the same genus.

## Main results

* `Published2.Links.HeegaardMove.plainStep_iff`
-/

open Set FloerAnalysis FloerAnalysis.PointedDiagram

namespace Published2.Links.HeegaardMove

/-- Disjoint circles are counted by their images, also after a map that is injective on them. -/
private theorem ncard_circles {S S' : Type*} {n : ℕ} {γ : Fin n → Circle → S} {f : S → S'}
    (hγ : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hf : InjOn f (⋃ i, range (γ i))) : (range fun i => range (f ∘ γ i)).ncard = n := by
  refine (ncard_range_of_injective (Transport.injective_range_of_disjoint fun i j hij => ?_)).trans
    (Nat.card_fin n)
  simp only [range_comp, disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
  exact disjoint_left.1 (hγ hij) hx (hf (mem_iUnion_of_mem j hy) (mem_iUnion_of_mem i hx) h ▸ hy)

variable {D D' : PointedDiagram} {z : Set D.Surface} {z' : Set D'.Surface}

/-- The number of lower circles of a diagram. -/
private theorem ncard_lower (D : PointedDiagram) : (range (range ∘ D.lower)).ncard = D.d :=
  ncard_circles D.lower_disjoint (injOn_id _)

/-- A map that is injective on the basepoints keeps their number. -/
private theorem k_eq {f : D.Surface → D'.Surface} (hf : InjOn f (range D.w))
    (h : f '' range D.w = range D'.w) : D'.k = D.k := by
  have h1 := congrArg ncard h
  rwa [hf.ncard_image, ncard_range_of_injective D.w_injective,
    ncard_range_of_injective D'.w_injective, Nat.card_fin, Nat.card_fin, eq_comm] at h1

/-- A plain step keeps the genus. -/
private theorem genus_eq (h : BP.PlainStep ⟨D, z⟩ ⟨D', z'⟩) : D'.genus = D.genus := by
  have key : D'.k = D.k ∧ D'.d = D.d := by
    rcases h with ⟨e, ⟨-, hl, -, hw⟩, -⟩ | ⟨e, hw, -, ⟨F, -, -, hF, hd⟩, -⟩ | ⟨e, hw, -, h⟩
    · exact ⟨k_eq e.injective.injOn hw, (ncard_lower D').symm.trans ((congrArg ncard hl).symm.trans
        (ncard_circles D.lower_disjoint e.injective.injOn))⟩
    · refine ⟨k_eq e.injective.injOn hw, ?_⟩
      rw [← ncard_lower D', ← hF]
      exact ncard_circles (f := id) (hd 1 ⟨zero_le_one, le_rfl⟩).2 (injOn_id _)
    · refine ⟨k_eq e.injective.injOn hw, ?_⟩
      obtain ⟨-, σ, -⟩ | ⟨-, σ, -⟩ := h <;> exact (Fin.equiv_iff_eq.1 ⟨σ⟩).symm
  have := D.d_add_one
  have := D'.d_add_one
  omega

/-- A stabilisation raises the genus by one. -/
private theorem genus_eq_add_one (h : D.IsStabilisation z D' z') : D'.genus = D.genus + 1 := by
  obtain ⟨p, a, b, c, f, hp, -, hs, ht, -, -, -, hl, -, hw, -⟩ := h
  simp only [mem_union, not_or] at hp
  have hf : InjOn f {p}ᶜ := hs ▸ f.injOn
  have hsub := subset_compl_singleton_iff.2 hp.1.1.1
  have hk := k_eq (hf.mono (subset_compl_singleton_iff.2 hp.1.2)) hw
  have hd : D'.d = D.d + 1 := by
    rw [← ncard_lower D', hl, ncard_insert_of_notMem _ (finite_range _),
      ncard_circles D.lower_disjoint (hf.mono hsub)]
    rintro ⟨i, hi⟩
    have hx : f (D.lower i 1) ∈ f.target :=
      f.map_source (hs ▸ hsub (mem_iUnion_of_mem i (mem_range_self 1)))
    rw [ht] at hx
    exact hx (.inl (hi ▸ mem_range_self (1 : Circle)))
  have := D.d_add_one
  have := D'.d_add_one
  omega

/-- **Plain steps** between pointed diagrams with further points are exactly the official pointed
Heegaard moves that keep the genus. -/
theorem plainStep_iff {P Q : Σ E : PointedDiagram, Set E.Surface} :
    BP.PlainStep P Q ↔ IsMove P.1 P.2 Q.1 Q.2 ∧ Q.1.genus = P.1.genus := by
  refine ⟨fun h => ⟨h.moveStep, genus_eq h⟩, ?_⟩
  rintro ⟨h | h | h | h | h, hg⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · have := genus_eq_add_one h
    omega
  · have := genus_eq_add_one h
    omega

end Published2.Links.HeegaardMove
