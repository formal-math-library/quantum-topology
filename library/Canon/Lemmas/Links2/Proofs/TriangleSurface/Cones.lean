import Canon.Lemmas.Links3.SimplicialComplex.Join
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Cones
import Canon.Published2.PureComplex
import Canon.Published2.SimplicialComplex.Generated

/-!
# Cones on families of segments

## Main results

* `Published2.Links.TriangleSurface.coe_cones`
-/

open Published2.PureComplex Published2.SimplicialComplex

namespace Published2.Links.TriangleSurface

/-- **The triangles from apices on segments are those of the joins** of each apex with the complex
of the segments of its group, if the apex is no end of a segment of the group. -/
theorem coe_cones {ι E : Type*} [DecidableEq E] [AddCommGroup E] [Module ℝ E] {J : Finset ι}
    {v : ι → E} {G : ι → Finset (Finset E)} (hG : ∀ j ∈ J, ∀ e ∈ G j, e.card = 2 ∧ v j ∉ e) :
    (Canon.PLDisc.cones J v G : Set (Finset E)) =
      ⋃ j ∈ J, facets (Published3.join (generatedBy {{v j}}) (generatedBy (G j : Set (Finset E)))) 2 := by
  have aux : ∀ {F : Set (Finset E)} {s}, s ∈ insert ∅ (generatedBy F).faces →
      s = ∅ ∨ ∃ t ∈ F, s ⊆ t := Or.imp_right And.right
  ext u
  simp only [Canon.PLDisc.cones, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion,
    Set.mem_image, SetLike.mem_coe, exists_prop]
  refine exists_congr fun j => and_congr_right fun hj => ⟨?_, ?_⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨h2, hv⟩ := hG j hj e he
    have hne : e.Nonempty := Finset.card_pos.1 (by omega)
    exact ⟨Published3.mem_join_iff.2 ⟨Finset.insert_nonempty _ _, {v j}, e,
      .inr ⟨Finset.singleton_nonempty _, _, rfl, subset_rfl⟩, .inr ⟨hne, e, he, subset_rfl⟩, rfl⟩,
      by rw [Finset.card_insert_of_notMem hv, h2]⟩
  · rintro ⟨hu, hc⟩
    obtain ⟨-, s, t, hs, ht, rfl⟩ := Published3.mem_join_iff.1 hu
    have h := Finset.card_union_le s t
    have hs1 : s ⊆ {v j} := by
      rcases aux hs with rfl | ⟨_, rfl, h⟩
      exacts [Finset.empty_subset _, h]
    have hs2 := Finset.card_le_card hs1
    rw [Finset.card_singleton] at hs2
    rcases aux ht with rfl | ⟨e, he, hte⟩
    · simp only [Finset.card_empty] at h
      omega
    · have he2 := (hG j hj e he).1
      have ht2 := Finset.card_le_card hte
      refine ⟨e, he, ?_⟩
      rw [Finset.eq_of_subset_of_card_le hs1 (by rw [Finset.card_singleton]; omega),
        Finset.eq_of_subset_of_card_le hte (by omega)]
      rfl

end Published2.Links.TriangleSurface
