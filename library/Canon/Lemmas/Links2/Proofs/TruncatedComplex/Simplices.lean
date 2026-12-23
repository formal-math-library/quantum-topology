import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.OfTetrahedra
import Canon.Published2.TruncatedComplex

/-!
# Unions of simplices with truncated vertices

The proofs cut the union of a finite family of simplices off at the ideal vertices, as
`Canon.truncatedSimplices`. This is the official `Published2.TruncatedComplex.polyhedron`. In the
proofs there may be infinitely many vertices that lie in no simplex of the family.

## Main results

* `Published2.Links.TruncatedComplex.truncatedSimplices_eq`: finitely many vertices.
* `Published2.Links.TruncatedComplex.truncatedSimplices_eq_image`: all families.
-/

open Function

namespace Published2.Links.TruncatedComplex

/-- **Finitely many vertices.** For every family of simplices and every set of ideal vertices, the
union of the simplices with truncated vertices is the official one. -/
theorem truncatedSimplices_eq {W : Type} [DecidableEq W] [Fintype W] (Q : Finset (Finset W))
    (I : W → Prop) :
    Canon.truncatedSimplices Q I =
      Published2.TruncatedComplex.polyhedron (Q : Set (Finset W)) {w | I w} := by
  ext x
  refine and_congr ?_ Iff.rfl
  simp only [Set.mem_iUnion, exists_prop]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  refine ⟨fun ⟨h, h0, h1⟩ => ⟨⟨h0, ?_⟩, h⟩, fun ⟨⟨h0, h1⟩, h⟩ => ⟨h, h0, ?_⟩⟩
  · rwa [← Finset.sum_subset (Finset.subset_univ q) fun w _ hw => h w hw]
  · rwa [Finset.sum_subset (Finset.subset_univ q) fun w _ hw => h w hw]

/-- **All families.** Let `V` be a finite set of vertices that contains all simplices of the family.
The union of the simplices with truncated vertices consists of the points of the official one for
the vertex set `V`, with all further coordinates equal to zero. -/
theorem truncatedSimplices_eq_image {W : Type} [DecidableEq W] (Q : Finset (Finset W))
    (I : W → Prop) {V : Finset W} (hV : ∀ q ∈ Q, q ⊆ V) :
    Canon.truncatedSimplices Q I = (fun x : V → ℝ => extend Subtype.val x 0) ''
      Published2.TruncatedComplex.polyhedron {s | s.map (.subtype (· ∈ V)) ∈ Q} {v | I v} := by
  have hi : Injective (Subtype.val : V → W) := Subtype.val_injective
  ext x
  constructor
  · rintro ⟨⟨q, hq, h, h0, h1⟩, hx⟩
    have hqV : (q.subtype (· ∈ V)).map (.subtype (· ∈ V)) = q :=
      Finset.subtype_map_of_mem (hV q hq)
    refine ⟨x ∘ Subtype.val, ⟨Set.mem_iUnion₂.2 ⟨q.subtype (· ∈ V), ?_, ⟨fun v => h0 v, ?_⟩,
      fun v hv => h v fun hv' => hv (Finset.mem_subtype.2 hv')⟩, fun v hv => hx v hv⟩, ?_⟩
    · show (q.subtype (· ∈ V)).map (.subtype (· ∈ V)) ∈ Q
      rwa [hqV]
    · rw [← h1, Finset.sum_subset (hV q hq) fun w _ hw => h w hw]
      exact Finset.sum_coe_sort V x
    · funext w
      by_cases hw : w ∈ V
      · exact hi.extend_apply (x ∘ Subtype.val) 0 ⟨w, hw⟩
      · exact (extend_apply' _ _ _ fun ⟨v, hv⟩ => hw (hv ▸ v.2)).trans
          (h w fun hw' => hw (hV q hq hw')).symm
  · rintro ⟨y, ⟨hy, hI⟩, rfl⟩
    obtain ⟨s, hs, ⟨h0, h1⟩, h⟩ := Set.mem_iUnion₂.1 hy
    have key (w : W) (P : ℝ → Prop) (hP : P 0) (hP' : ∀ v : V, v = w → P (y v)) :
        P (extend Subtype.val y 0 w) := by
      by_cases hw : w ∈ V
      · exact (hi.extend_apply y 0 ⟨w, hw⟩).symm ▸ hP' ⟨w, hw⟩ rfl
      · exact (extend_apply' y (0 : W → ℝ) w fun ⟨v, hv⟩ => hw (hv ▸ v.2)).symm ▸ hP
    refine ⟨⟨_, hs, fun w hw => key w (· = 0) rfl fun v hv => h v fun hv' => hw ?_,
      fun w => key w (0 ≤ ·) le_rfl fun v _ => h0 v, ?_⟩,
      fun w hw => key w (· ≤ 2 / 3) (by norm_num) fun v hv => hI v (show I v from hv ▸ hw)⟩
    · exact Finset.mem_map.2 ⟨v, hv', hv⟩
    · rw [Finset.sum_map, ← h1, ← Finset.sum_subset (Finset.subset_univ s) fun v _ hv => h v hv]
      exact Finset.sum_congr rfl fun v _ => hi.extend_apply y 0 v

end Published2.Links.TruncatedComplex
