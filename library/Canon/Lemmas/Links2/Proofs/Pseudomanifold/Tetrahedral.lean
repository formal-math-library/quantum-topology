import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.VertexCones
import Canon.Lemmas.Links2.Pseudomanifold.DualGraph
import Canon.Lemmas.Links2.PureComplex

/-!
# Pseudomanifolds of tetrahedra in two versions

`Canon.GluingSpines.IsTetrahedralPseudomanifold` collects the hypotheses on a finite complex of
tetrahedra under which the links of its vertices are closed connected surfaces. It says that the
complex is a finite pseudomanifold of dimension three, locally strongly connected.

## Main results

* `Published2.Links.Pseudomanifold.reachable_iff`: joining tetrahedra around a face in two versions.
* `Published2.Links.Pseudomanifold.isTetrahedralPseudomanifold_iff`: the two versions agree.
-/

open Geometry

namespace Published2.Links.Pseudomanifold

open Published2.Pseudomanifold Published2.PureComplex

variable {V : Type*} {K : PreAbstractSimplicialComplex V} {n : ℕ}

/-- In a pure complex the facets of the star of a face are the facets that contain it. -/
theorem mem_facets_simplexStar (hK : IsPure K n) (s : K.faces) (a : Finset V) :
    a ∈ facets (K.simplexStar s) n ↔ a ∈ facets K n ∧ (s : Finset V) ⊆ a := by
  constructor
  · rintro ⟨⟨-, u, hu, hsu, hau⟩, ha⟩
    obtain ⟨t, ht, hut⟩ := hK u hu
    obtain rfl := Finset.eq_of_subset_of_card_le (hau.trans hut) (by rw [ht.2, ha])
    obtain rfl := hau.antisymm hut
    exact ⟨ht, hsu⟩
  · rintro ⟨ha, hsa⟩
    exact ⟨⟨Finset.card_pos.1 (by rw [ha.2]; omega), a, ha.1, hsa, subset_rfl⟩, ha.2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {X : SimplicialComplex ℝ E}

/-- Facets around a face are neighbours in the dual graph of its star exactly when they share all
vertices but one. -/
theorem adj_iff (hX : IsPure X.toPreAbstractSimplicialComplex n)
    (s : X.toPreAbstractSimplicialComplex.faces)
    (a b : facets (X.toPreAbstractSimplicialComplex.simplexStar s) n) :
    (dualGraph (X.toPreAbstractSimplicialComplex.simplexStar s) n).Adj a b ↔
      Canon.AdjAround X n s a b := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain ⟨ha', hsa⟩ := (mem_facets_simplexStar hX s a).1 ha
  obtain ⟨hb', hsb⟩ := (mem_facets_simplexStar hX s b).1 hb
  rw [dualGraph_adj_iff]
  exact ⟨fun h => ⟨⟨ha'.1, hsa, ha'.2⟩, ⟨hb'.1, hsb, hb'.2⟩, h⟩, fun h => h.2.2⟩

/-- Two facets around a face are joined in the dual graph of its star exactly when they are joined
by facets around the face of which consecutive ones share all vertices but one. -/
theorem reachable_iff (hX : IsPure X.toPreAbstractSimplicialComplex n)
    (s : X.toPreAbstractSimplicialComplex.faces)
    (a b : facets (X.toPreAbstractSimplicialComplex.simplexStar s) n) :
    (dualGraph (X.toPreAbstractSimplicialComplex.simplexStar s) n).Reachable a b ↔
      Relation.ReflTransGen (Canon.AdjAround X n s) a b := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  refine ⟨fun h => h.lift Subtype.val fun x y hxy => (adj_iff hX s x y).1 hxy, fun h => ?_⟩
  obtain ⟨b, hb⟩ := b
  change Relation.ReflTransGen _ _ b at h
  induction h with
  | refl => exact .refl
  | @tail x y hx hxy ih =>
    have hx' := (mem_facets_simplexStar hX s x).2 ⟨⟨hxy.1.1, hxy.1.2.2⟩, hxy.1.2.1⟩
    exact (ih hx').tail ((adj_iff hX s ⟨x, hx'⟩ ⟨y, hb⟩).2 hxy)

/-- **The two versions of pseudomanifolds of tetrahedra agree**: the hypotheses of the first one
say that the complex is finite, a pseudomanifold of dimension three and locally strongly
connected. -/
theorem isTetrahedralPseudomanifold_iff :
    Canon.GluingSpines.IsTetrahedralPseudomanifold X ↔
      X.faces.Finite ∧ IsPseudomanifold X.toPreAbstractSimplicialComplex 3 ∧
        IsLocallyStronglyConnected X.toPreAbstractSimplicialComplex 3 := by
  have hfacets (hfin : X.faces.Finite) (r : Finset E) :
      {s ∈ facets X.toPreAbstractSimplicialComplex 3 | r ⊆ s}.ncard =
        ((Canon.topFaces hfin 3).filter (r ⊆ ·)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext s
    simp [Canon.mem_topFaces, facets]
  constructor
  · intro h
    have hpure : IsPure X.toPreAbstractSimplicialComplex 3 := fun s hs => by
      obtain ⟨q, hq, hsq⟩ := h.exists_topFace hs
      exact ⟨q, (Canon.mem_topFaces h.finite).1 hq, hsq⟩
    refine ⟨h.finite, ⟨hpure, fun r hr => ?_⟩, fun s => ?_⟩
    · rw [hfacets h.finite, h.card_topFaces (mem_faces_of_mem_ridges three_pos hr) hr.2]
    · obtain ⟨t, ht, hst⟩ := hpure s s.2
      have : Nonempty (facets (X.toPreAbstractSimplicialComplex.simplexStar s) 3) :=
        ⟨⟨t, (mem_facets_simplexStar hpure s t).2 ⟨ht, hst⟩⟩⟩
      refine ⟨fun a b => (reachable_iff hpure s a b).2 ?_⟩
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      obtain ⟨ha, hsa⟩ := (mem_facets_simplexStar hpure s a).1 ha
      obtain ⟨hb, hsb⟩ := (mem_facets_simplexStar hpure s b).1 hb
      have ha' := (Canon.mem_topFaces h.finite).2 ha
      have hb' := (Canon.mem_topFaces h.finite).2 hb
      change Relation.ReflTransGen _ a b
      have hle := Finset.card_le_card (Finset.subset_inter hsa hsb)
      have hpos := Finset.card_pos.2 (X.nonempty_of_mem_faces s.2)
      obtain h1 | h2 | h3 | h4 : s.1.card = 1 ∨ s.1.card = 2 ∨ (a ∩ b).card = 3 ∨
          4 ≤ (a ∩ b).card := by omega
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h1
        rw [hv] at hsa hsb ⊢
        exact h.joined_vertex ha' (Finset.singleton_subset_iff.1 hsa) hb'
          (Finset.singleton_subset_iff.1 hsb)
      · obtain ⟨v, w, hvw, hs⟩ := Finset.card_eq_two.1 h2
        rw [hs] at hsa hsb ⊢
        exact h.joined_edge hvw ha' hsa hb' hsb
      · exact .single ⟨⟨ha.1, hsa, ha.2⟩, ⟨hb.1, hsb, hb.2⟩, h3⟩
      · have hab : a ∩ b = a :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (ha.2.trans_le h4)
        obtain rfl := Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 hab)
          (by rw [ha.2, hb.2])
        exact .refl
  · rintro ⟨hfin, h, h'⟩
    have hjoin (s : Finset E) (hs : s ∈ X.faces) (a b : Finset E) (ha : a ∈ Canon.topFaces hfin 3)
        (hb : b ∈ Canon.topFaces hfin 3) (hsa : s ⊆ a) (hsb : s ⊆ b) :
        Relation.ReflTransGen (Canon.AdjAround X 3 s) a b := by
      rw [Canon.mem_topFaces] at ha hb
      exact (reachable_iff h.isPure ⟨s, hs⟩
        ⟨a, (mem_facets_simplexStar h.isPure ⟨s, hs⟩ a).2 ⟨ha, hsa⟩⟩
        ⟨b, (mem_facets_simplexStar h.isPure ⟨s, hs⟩ b).2 ⟨hb, hsb⟩⟩).1
          ((h' ⟨s, hs⟩).preconnected _ _)
    refine ⟨hfin, fun s hs => ?_, fun r hr hr3 => ?_, fun v w hvw a ha hva b hb hvb => ?_,
      fun v a ha hva b hb hvb => ?_⟩
    · obtain ⟨t, ht, hst⟩ := h.isPure s hs
      exact ⟨t, (Canon.mem_topFaces hfin).2 ht, hst⟩
    · rw [← hfacets hfin, h.ncard_facets r (h.isPure.mem_ridges hr hr3)]
    · exact hjoin _ (X.down_closed ((Canon.mem_topFaces hfin).1 ha).1 hva
        (Finset.insert_nonempty _ _)) a b ha hb hva hvb
    · rw [← Finset.singleton_subset_iff] at hva hvb
      exact hjoin _ (X.down_closed ((Canon.mem_topFaces hfin).1 ha).1 hva
        (Finset.singleton_nonempty _)) a b ha hb hva hvb

end Published2.Links.Pseudomanifold
