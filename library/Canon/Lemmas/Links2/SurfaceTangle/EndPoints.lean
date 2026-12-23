/-
Tangles with prescribed end points on the surface, by fibres.
-/
import Canon.Lemmas.Links2.SurfaceTangle.Ends
import Canon.Published2.SurfaceTangle.EndPoints

/-!
# Prescribed end points by fibres

A tangle has its ends over given distinct points exactly when over each of them there is a connected
non-empty part of the tangle, and there is no part of it over other points of the boundary.

## Main results

* `Published2.SurfaceTangle.hasEndsOver_iff_of_injective`: ends over distinct points, by fibres.
-/

open scoped Manifold ContDiff
open Set

namespace Published2.SurfaceTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {L : Type*} {T : SurfaceTangle I S L}

/-- A tangle has its ends over the distinct points `x i` exactly when these are boundary points,
the part of the tangle over each of them is connected and not empty, and there is no part of it
over other boundary points. -/
theorem hasEndsOver_iff_of_injective [T2Space S] {ι : Type*} {x : ι → S}
    (hx : Function.Injective x) :
    HasEndsOver T x ↔ (∀ i, x i ∈ I.boundary S ∧ IsConnected (T.1.1 ∩ Prod.fst ⁻¹' {x i})) ∧
      ∀ p ∈ T.1.1, p.1 ∈ I.boundary S → p.1 ∈ range x := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨fun i => ?_, fun p hp hb => ⟨_, (he ⟨p, hp, hb⟩).symm⟩⟩
    obtain ⟨p, hp⟩ := ConnectedComponents.surjective_coe (e i)
    have hpi : p.1.1 = x i := by rw [he, hp, e.symm_apply_apply]
    refine ⟨hpi ▸ p.2.2, ⟨p.1, p.2.1, hpi⟩, ?_⟩
    have hs : T.1.1 ∩ Prod.fst ⁻¹' {x i} = Subtype.val '' connectedComponent p := by
      ext q
      constructor
      · rintro ⟨hq, hqi⟩
        have hb : q.1 ∈ I.boundary S := (show q.1 = x i from hqi) ▸ hpi ▸ p.2.2
        refine ⟨⟨q, hq, hb⟩, ConnectedComponents.coe_eq_coe'.1 ?_, rfl⟩
        rw [hp, ← e.symm_apply_eq]
        exact hx ((he ⟨q, hq, hb⟩).symm.trans hqi)
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2.1, (fst_eq_of_mk_eq (ConnectedComponents.coe_eq_coe'.2 hy)).trans hpi⟩
    rw [hs]
    exact isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  · rintro ⟨h1, h2⟩
    choose p hp using fun i => (h1 i).2.nonempty
    have hb (i : ι) : (p i).1 ∈ I.boundary S := (show (p i).1 = x i from (hp i).2) ▸ (h1 i).1
    have hmk (i : ι) (q : ↥(T.1.1 ∩ Prod.fst ⁻¹' I.boundary S)) (hq : q.1.1 = x i) :
        ConnectedComponents.mk q = ConnectedComponents.mk ⟨p i, (hp i).1, hb i⟩ := by
      have hpre : IsPreconnected ((↑) ⁻¹' (T.1.1 ∩ Prod.fst ⁻¹' {x i}) :
          Set ↥(T.1.1 ∩ Prod.fst ⁻¹' I.boundary S)) := by
        refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
        rw [Subtype.image_preimage_coe, inter_eq_right.2]
        · exact (h1 i).2.isPreconnected
        · exact fun z hz => ⟨hz.1, by rw [mem_preimage, show z.1 = x i from hz.2]; exact (h1 i).1⟩
      exact ConnectedComponents.coe_eq_coe'.2 (hpre.subset_connectedComponent
        (x := ⟨p i, (hp i).1, hb i⟩) (hp i) ⟨q.2.1, hq⟩)
    refine ⟨Equiv.ofBijective (fun i => ConnectedComponents.mk ⟨p i, (hp i).1, hb i⟩)
      ⟨fun i j hij => hx ?_, fun c => ?_⟩, fun q => ?_⟩
    · rw [← (show (p i).1 = x i from (hp i).2), ← (show (p j).1 = x j from (hp j).2)]
      exact fst_eq_of_mk_eq hij
    · obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨i, hi⟩ := h2 q.1 q.2.1 q.2.2
      exact ⟨i, (hmk i q hi.symm).symm⟩
    · obtain ⟨i, hi⟩ := h2 q.1 q.2.1 q.2.2
      rw [← hi]
      congr 1
      rw [eq_comm, Equiv.symm_apply_eq]
      exact hmk i q hi.symm

end Published2.SurfaceTangle
