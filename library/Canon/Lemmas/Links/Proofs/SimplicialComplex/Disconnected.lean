import Canon.Lemmas.SimplicialComplex.PLHomeomorphic
import Canon.Published.SimplicialComplex.Disconnected

/-!
# Disconnected simplicial complexes, defined twice

A simplicial complex is disconnected when its vertices fall into two non-empty parts such that no
simplex has vertices in both, `PreAbstractSimplicialComplex.IsDisconnected`, or when it is the union
of two non-empty subcomplexes without common simplex, `Published.SimplicialComplex.IsDisconnected`.
The two conditions are equivalent.

## Main results

* `Published.Links.Disconnected.isDisconnected_iff`: the equivalence.
-/

namespace Published.Links.Disconnected

variable {V : Type*}

/-- A simplicial complex with a simplex has a vertex. -/
theorem exists_singleton_mem {K : PreAbstractSimplicialComplex V} (hK : K ≠ ⊥) :
    ∃ v, {v} ∈ K.faces := by
  obtain ⟨s, hs⟩ : K.faces.Nonempty := Set.nonempty_iff_ne_empty.2 fun h =>
    hK (PreAbstractSimplicialComplex.ext h)
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hs).1
  exact ⟨v, (K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hv)
    (Finset.singleton_nonempty v)⟩

/-- The subcomplex of the simplices of `K` whose points lie in `S`. -/
def restrict (K : PreAbstractSimplicialComplex V) (S : Set V) : PreAbstractSimplicialComplex V where
  faces := {s | s ∈ K.faces ∧ (s : Set V) ⊆ S}
  isRelLowerSet_faces _ hs := ⟨(K.isRelLowerSet_faces hs.1).1, fun _ ht ht' =>
    ⟨(K.isRelLowerSet_faces hs.1).2 ht ht', (Finset.coe_subset.2 ht).trans hs.2⟩⟩

/-- **The two notions of a disconnected complex agree**: a simplicial complex satisfies
`PreAbstractSimplicialComplex.IsDisconnected` exactly when it satisfies
`Published.SimplicialComplex.IsDisconnected`. -/
theorem isDisconnected_iff (K : PreAbstractSimplicialComplex V) :
    K.IsDisconnected ↔ Published.SimplicialComplex.IsDisconnected K := by
  constructor
  · rintro ⟨S, ⟨x, hx, hxS⟩, ⟨y, hy, hyS⟩, hS⟩
    have ne {T : Set V} {z : V} (hz : z ∈ K.vertices) (hzT : z ∈ T) : restrict K T ≠ ⊥ := fun h =>
      (h ▸ (⟨hz, by simpa using hzT⟩ : {z} ∈ (restrict K T).faces) :
        {z} ∈ (⊥ : PreAbstractSimplicialComplex V).faces)
    refine ⟨restrict K S, restrict K Sᶜ, ne hx hxS, ne hy hyS, ?_, ?_⟩
    · refine PreAbstractSimplicialComplex.ext (Set.eq_empty_of_forall_notMem fun s hs => ?_)
      obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hs.1.1).1
      exact hs.2.2 hv (hs.1.2 hv)
    · refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨fun h => h.elim And.left And.left,
        fun hs => ?_⟩)
      obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hs).1
      by_cases hvS : v ∈ S
      · exact Or.inl ⟨hs, fun w hw => hS s hs v hv w hw hvS⟩
      · exact Or.inr ⟨hs, fun w hw hwS => hvS (hS s hs w hw v hv hwS)⟩
  · rintro ⟨L, M, hL, hM, hLM, rfl⟩
    have disj {s : Finset V} (hs : s ∈ L.faces) (hs' : s ∈ M.faces) : False :=
      (hLM ▸ (⟨hs, hs'⟩ : s ∈ (L ⊓ M).faces) : s ∈ (⊥ : PreAbstractSimplicialComplex V).faces)
    have low {N : PreAbstractSimplicialComplex V} {s : Finset V} (hs : s ∈ N.faces) {v : V}
        (hv : v ∈ s) : {v} ∈ N.faces :=
      (N.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    obtain ⟨v, hv⟩ := exists_singleton_mem hL
    obtain ⟨w, hw⟩ := exists_singleton_mem hM
    refine ⟨L.vertices, ⟨v, Or.inl hv, hv⟩, ⟨w, Or.inr hw, fun h => disj h hw⟩, ?_⟩
    rintro t (ht | ht) x hx y hy hxL
    · exact low ht hy
    · exact (disj hxL (low ht hx)).elim

end Published.Links.Disconnected
