/-
The graph of a stable map that the circle fixes.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Dissection
import Canon.Lemmas.GromovWitten.FixedMaps.Existence

/-!
# The graph of a fixed map

The vertices and the covers of a stable map that the circle fixes are the vertices and the edges of
a connected graph, and the degrees of the covers add up to the degree of the map.

## Main results

* `GromovWitten.FixedMaps.Dissection.connected_ends`: the graph is connected.
* `GromovWitten.FixedMaps.Dissection.sum_degree`: the sum of the degrees.
-/

open Function Set Topology GromovWitten.TorusKnotBrane
open scoped OnePoint

noncomputable section

namespace GromovWitten.FixedMaps

variable {g n d a b e : ℕ} {f : StableMap g n d}

/-- A function of the components of a stable map is constant if it agrees on the branches of every
node. -/
theorem StableMap.apply_eq_of_forall_node {T : Type*} {c : ConnectedComponents f.curve.carrier → T}
    (hc : ∀ k, c (ConnectedComponents.mk (f.curve.node k).1) =
      c (ConnectedComponents.mk (f.curve.node k).2)) (K L : ConnectedComponents f.curve.carrier) :
    c K = c L := by
  have := f.connected
  have := ChartedSpace.locallyConnectedSpace ℂ f.curve.carrier
  have hl : IsLocallyConstant (Quot.lift (fun x => c (ConnectedComponents.mk x))
      (by rintro x y ⟨k, hk⟩; simpa [hk] using hc k) : f.curve.Glued → T) := fun s =>
    isQuotientMap_quot_mk.isOpen_preimage.1
      ((isOpen_discrete (c ⁻¹' s)).preimage ConnectedComponents.continuous_coe)
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe L
  exact hl.apply_eq_of_preconnectedSpace (Quot.mk _ x) (Quot.mk _ y)

namespace Dissection

variable {ν : f.Numbering a b e} (D : Dissection ν)

/-- The vertices at which one component has points are joined. -/
theorem reachable_ends {x y : f.curve.carrier} {v w : Fin a ⊕ Fin b}
    (hx : f.LiesAt x (ν.vertex v)) (hy : f.LiesAt y (ν.vertex w)) (h : y ∈ connectedComponent x) :
    (incidenceGraph D.ends).Reachable v w := by
  by_cases hc : x ∈ f.contracted
  · rw [ν.eq_of_liesAt_vertex (hx.of_mem_connectedComponent h (hc y h)) hy]
  · obtain ⟨k, z, rfl⟩ := D.exists_cover hc
    obtain ⟨z', rfl⟩ : y ∈ range (D.cover k) := D.range_cover k z ▸ h
    have hadj : (incidenceGraph D.ends).Adj (.inl (D.ends k).1) (.inr (D.ends k).2) :=
      ⟨Sum.inl_ne_inr, .inl ⟨k, rfl, rfl⟩⟩
    rw [toFun_cover_eq_endPoint_iff.1 hx.1] at hx
    rw [toFun_cover_eq_endPoint_iff.1 hy.1] at hy
    rw [ν.eq_of_liesAt_vertex hx (D.liesAt_pole (k, v.isRight)),
      ν.eq_of_liesAt_vertex hy (D.liesAt_pole (k, w.isRight))]
    cases v.isRight <;> cases w.isRight
    exacts [.refl _, hadj.reachable, hadj.symm.reachable, .refl _]

/-- **The graph of a fixed map is connected.** -/
theorem connected_ends (hf : f.toModuli ∈ fixedLocus g n d) :
    (incidenceGraph D.ends).Connected := by
  have hv {x : f.curve.carrier} (hx : f.toFun x = (0 : ℂ) ∨ f.toFun x = ∞) :
      ∃ v, f.LiesAt x (ν.vertex v) :=
    hx.elim (fun h => (ν.exists_liesAt_vertex (s := false) h).imp fun _ => And.right)
      fun h => (ν.exists_liesAt_vertex (s := true) h).imp fun _ => And.right
  refine (SimpleGraph.connected_iff _).2 ⟨fun v w => ?_, ?_⟩
  · -- the components at a vertex that can be reached from `v`
    let c (K : ConnectedComponents f.curve.carrier) : Prop :=
      ∃ x u, ConnectedComponents.mk x = K ∧ f.LiesAt x (ν.vertex u) ∧
        (incidenceGraph D.ends).Reachable v u
    have hc {x y : f.curve.carrier} (h : s(x, y) ∈ f.curve.nodePairs)
        (hx : x ∈ f.curve.branchSet) :
        c (ConnectedComponents.mk x) → c (ConnectedComponents.mk y) := by
      rintro ⟨z, u, hz, hu, hvu⟩
      obtain ⟨u', hu'⟩ := hv (StableMap.toFun_eq_of_mem_specialSet hf (.inl hx))
      exact ⟨y, u', rfl, hu'.of_mem_nodePairs h,
        hvu.trans (D.reachable_ends hu hu' (ConnectedComponents.coe_eq_coe'.1 hz.symm))⟩
    obtain ⟨x, hx⟩ := StableMap.exists_liesAt (ν.vertex v)
    obtain ⟨y, hy⟩ := StableMap.exists_liesAt (ν.vertex w)
    obtain ⟨z, u, hz, hu, hvu⟩ : c (ConnectedComponents.mk y) :=
      (StableMap.apply_eq_of_forall_node (c := c) (fun k => propext
        ⟨hc ⟨k, rfl⟩ ⟨(k, false), rfl⟩, hc ⟨k, Sym2.eq_swap⟩ ⟨(k, true), rfl⟩⟩) _ _).mp
          ⟨x, v, rfl, hx, .refl _⟩
    exact hvu.trans (D.reachable_ends hu hy (ConnectedComponents.coe_eq_coe'.1 hz.symm))
  · obtain ⟨q⟩ := f.connected.toNonempty
    obtain ⟨x, -⟩ := Quot.exists_rep q
    by_cases hx : x ∈ f.contracted
    · exact (hv (StableMap.toFun_eq_of_contracted hf hx)).nonempty
    · obtain ⟨k, -⟩ := D.exists_cover hx
      exact ⟨.inl (D.ends k).1⟩

/-- **The degrees of the covers add up to the degree of the map.** -/
theorem sum_degree (hf : f.toModuli ∈ fixedLocus g n d) : ∑ k, D.degree k = d := by
  obtain ⟨w, hw⟩ := ((f.finite_ncard_ne.preimage OnePoint.coe_injective.injOn).union
    (finite_singleton (0 : ℂ))).infinite_compl.nonempty
  rw [mem_compl_iff, mem_union, not_or] at hw
  refine (ncard_preimage_eq D.degree_pos D.injective_cover (fun k => (D.cover_spec k).2.2) hw.2
    fun x hx => D.exists_cover fun h => ?_).symm.trans (not_not.1 hw.1)
  rcases StableMap.toFun_eq_of_contracted hf h with h | h <;> rw [hx] at h
  exacts [hw.2 (OnePoint.coe_injective h), OnePoint.coe_ne_infty w h]

end Dissection

end GromovWitten.FixedMaps
