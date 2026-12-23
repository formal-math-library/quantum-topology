/-
Double curves of a disc that is folded along pairs of edges.
-/
import Canon.Lemmas.Links2.Proofs.TriangleSurface.Complex
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Surgery.Components
import Canon.Published2.SingularSurface.DoubleCurve

/-!
# Double curves of a folded disc

The proofs work with a disc `T` made of triangles, a map `g` of its vertices that identifies some
edges in pairs, and an involution `σ` of the vertices that exchanges the edges of each pair.  Their
double curves are sets `c` of such edges, each with the set `c'` of the edges that they are glued
to.  These are the official double curves of the singular disc `g`.

## Main results

* `Published2.Links.TriangleSurface.mem_doubleEdges_iff`: the pairs of edges agree.
* `Published2.Links.TriangleSurface.isDoubleCurve_iff`: the double curves agree.
-/

open Finset
open Canon.TriangleSurface (IsFolded IsCrossingSet partners mem_edges mem_vertices)
open Published2.SingularSurface (doubleEdges)

namespace Published2.Links.TriangleSurface

variable {α γ : Type*} [DecidableEq α] [DecidableEq γ] {T c c' : Finset (Finset α)} {g : α → γ}
  {σ : α → α}

/-- **The pairs of edges agree**: the double edges of a folded disc are the edges that the
involution moves to other edges, each with the edge to which it is moved. -/
theorem mem_doubleEdges_iff (h : IsFolded T g σ) {p : Finset α × Finset α} :
    p ∈ doubleEdges (complex T) g ↔ p.1 ∈ partners σ T ∧ p.2 = p.1.image σ := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, -, h6⟩
    rw [mem_complex_iff_mem_edges h3] at h1
    rw [mem_complex_iff_mem_edges h4] at h2
    rw [← coe_image, ← coe_image, coe_inj] at h6
    have h7 := (h.edge_eq _ h1 _ h2 h6).resolve_left h5.symm
    exact ⟨mem_filter.2 ⟨h1, h7 ▸ h2, h7 ▸ h5.symm⟩, h7⟩
  · obtain ⟨e, e'⟩ := p
    rintro ⟨he, rfl : e' = e.image σ⟩
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 he
    obtain ⟨h4, t, ht, het⟩ := mem_edges.1 h1
    have h5 := (mem_edges.1 h2).1
    refine ⟨(mem_complex_iff_mem_edges h4).2 h1, (mem_complex_iff_mem_edges h5).2 h2, h4, h5,
      h3.symm, (h.injOn_triangle t ht).mono het, ?_⟩
    rw [coe_image, Set.image_image]
    exact Set.image_congr fun v _ => (h.map_eq v).symm

/-- The double edges that are linked with one on a double curve are those on the curve. -/
theorem class_eq (h : IsFolded T g σ) (hc : Canon.TriangleSurface.IsDoubleCurve σ T c c')
    {e : Finset α} (he : e ∈ c) :
    {q | Relation.ReflTransGen (fun q r => r ∈ doubleEdges (complex T) g ∧
      ∃ v v', v ∈ q.1 ∧ v ∈ r.1 ∧ v' ∈ q.2 ∧ v' ∈ r.2 ∧ v ≠ v' ∧ g v = g v')
        (e, e.image σ) q} = (fun f => (f, f.image σ)) '' (c : Set (Finset α)) := by
  have hp {f} (hf : f ∈ c) : f ∈ partners σ T := hc.subset_partners (mem_union_left _ hf)
  refine Set.Subset.antisymm (fun q hq => ?_) ?_
  · induction hq with
    | refl => exact ⟨e, he, rfl⟩
    | @tail _ r _ hr ih =>
      obtain ⟨f, hf, rfl⟩ := ih
      obtain ⟨hr, v, -, hv, hv', -⟩ := hr
      obtain ⟨h1, h2⟩ := (mem_doubleEdges_iff h).1 hr
      refine ⟨r.1, ?_, Prod.ext rfl h2.symm⟩
      obtain h3 | h3 := mem_union.1
        (hc.closed f (mem_union_left _ hf) r.1 h1 ⟨v, mem_inter.2 ⟨hv, hv'⟩⟩)
      · exact h3
      · obtain h4 | h4 := hc.eq_or_disjoint
        · exact h4 ▸ h3
        · exact (disjoint_left.1 h4 (mem_vertices.2 ⟨f, hf, hv⟩) (mem_vertices.2 ⟨_, h3, hv'⟩)).elim
  · rintro _ ⟨f, hf, rfl⟩
    refine (hc.curve.connected e he f hf).lift (fun f => (f, f.image σ)) ?_
    rintro a b ⟨ha, hb, v, hv⟩
    rw [mem_inter] at hv
    exact ⟨(mem_doubleEdges_iff h).2 ⟨hp hb, rfl⟩, v, σ v, hv.1, hv.2, mem_image_of_mem σ hv.1,
      mem_image_of_mem σ hv.2, (h.ne_self v (mem_vertices.2 ⟨a, hp ha, hv.1⟩)).symm,
      (h.map_eq v).symm⟩

/-- **The double curves agree** for every folded disc: the set `c` of edges, with the partner `c'`,
is a double curve in the sense of `Canon.TriangleSurface.IsDoubleCurve` exactly when it is an
official double curve of the singular disc with this partner. -/
theorem isDoubleCurve_iff (h : IsFolded T g σ) :
    Canon.TriangleSurface.IsDoubleCurve σ T c c' ↔
      SingularSurface.IsDoubleCurve (complex T) g c c' := by
  have hfst (c : Finset (Finset α)) :
      Prod.fst '' ((fun f => (f, f.image σ)) '' (c : Set (Finset α))) = c := by
    rw [Set.image_image, Set.image_id']
  have hsnd (c : Finset (Finset α)) :
      Prod.snd '' ((fun f => (f, f.image σ)) '' (c : Set (Finset α))) =
        (c.image (Finset.image σ) : Finset (Finset α)) := by
    rw [Set.image_image, coe_image]
  constructor
  · intro hc
    obtain ⟨e, he⟩ := hc.curve.nonempty
    have hp {f} (hf : f ∈ c) : f ∈ partners σ T := hc.subset_partners (mem_union_left _ hf)
    refine ⟨(e, e.image σ), (mem_doubleEdges_iff h).2 ⟨hp he, rfl⟩, _, (class_eq h hc he).symm,
      fun v v' _ _ => ?_, ?_, (hfst c).symm, ?_⟩
    · refine (Set.encard_le_encard (t := (fun f => (f, f.image σ)) ''
        (c.filter (v ∈ ·) : Finset (Finset α))) ?_).trans ((Set.encard_image_le _ _).trans ?_)
      · rintro _ ⟨⟨f, hf, rfl⟩, hv, -⟩
        exact ⟨f, mem_coe.2 (mem_filter.2 ⟨hf, hv⟩), rfl⟩
      · rw [Set.encard_coe_eq_coe_finsetCard]
        by_cases hv : v ∈ Canon.TriangleSurface.vertices c
        · rw [hc.curve.card_at v hv]
          split_ifs <;> decide
        · rw [filter_eq_empty_iff.2 fun f hf hvf => hv (mem_vertices.2 ⟨f, hf, hvf⟩)]
          simp
    · rintro _ ⟨f, hf, rfl⟩ s hs t ht hs3 ht3 hfs hft hst
      rw [mem_complex_iff_mem h.card_eq three_ne_zero hs3] at hs
      rw [mem_complex_iff_mem h.card_eq three_ne_zero ht3] at ht
      rw [← coe_image, ← coe_image, coe_inj] at hst
      obtain rfl := h.injOn_image hs ht hst
      refine (mem_filter.1 (hp hf)).2.2 (coe_injective ?_)
      rw [← (h.injOn_triangle s hs).image_eq_image_iff hft hfs, coe_image, Set.image_image]
      exact Set.image_congr fun v _ => h.map_eq v
    · rw [hsnd, hc.image_eq]
  · rintro ⟨⟨e, e'⟩, hp, C, rfl, -, -, h1, h2⟩
    obtain ⟨he, rfl : e' = e.image σ⟩ := (mem_doubleEdges_iff h).1 hp
    have hσσ (s : Finset α) : (s.image σ).image σ = s := by
      rw [image_image, h.involutive.comp_self, image_id]
    obtain ⟨b, b', hb, -, heb⟩ := IsCrossingSet.exists_isDoubleCurve (T₀ := T) (C := partners σ T)
      ⟨subset_rfl, fun f hf => by
        obtain ⟨h1, h2, h3⟩ := mem_filter.1 hf
        exact mem_filter.2 ⟨h2, by rwa [hσσ], by rw [hσσ]; exact h3.symm⟩, fun _ _ f hf _ => hf,
        fun f hf s hs t ht hfs hft hst => iff_of_true
          ⟨f, (mem_filter.1 hf).1, s, hs, t, ht, hst, hfs, hft, rfl, rfl, rfl⟩ hf⟩ h he
    rw [class_eq h hb heb] at h1 h2
    rw [hfst, coe_inj] at h1
    rw [hsnd, hb.image_eq, coe_inj] at h2
    rwa [h1, h2]

end Published2.Links.TriangleSurface
