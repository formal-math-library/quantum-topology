/-
Collapses keep polyhedra connected.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Matching
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Connected polyhedra and collapses

What is left of the removed simplex after an elementary collapse is star-shaped about the vertex
opposite to the free face.  So a polyhedron is connected exactly when what it collapses onto is.

## Main results

* `HandleCalculus.isConnected_iff_of_polyhedronCollapses`
-/

open Set Geometry Geometry.SimplicialComplex

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}

/-- The removed simplex meets the rest in a connected set, and with it the rest is all. -/
theorem exists_simplex_of_isElementaryCollapse (h : IsElementaryCollapse K L) :
    ∃ s : Finset E, K.space = L.space ∪ convexHull ℝ (s : Set E) ∧
      IsConnected (L.space ∩ convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨σ, τ, hσ, hτ, hτσ, hcard, hfree, hL⟩ := h
  have hmem : ∀ s, s ∈ L.faces ↔ s ∈ K.faces ∧ s ≠ σ ∧ s ≠ τ := fun s => by
    rw [hL, mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1
    (show (σ \ τ).card = 1 by rw [Finset.card_sdiff_of_subset hτσ]; omega)
  have hvσ : v ∈ σ ∧ v ∉ τ := Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)
  have hface : ∀ w ∈ τ, v ∈ σ.erase w ∧ σ.erase w ∈ L.faces := fun w hw => by
    have hvw : v ∈ σ.erase w := Finset.mem_erase.2 ⟨fun h => hvσ.2 (h ▸ hw), hvσ.1⟩
    refine ⟨hvw, (hmem _).2 ⟨K.down_closed hσ (Finset.erase_subset w σ) ⟨v, hvw⟩, fun h => ?_,
      fun h => hvσ.2 (h ▸ hvw)⟩⟩
    exact Finset.erase_eq_self.1 h (hτσ hw)
  obtain ⟨w₀, hw₀⟩ := K.nonempty_of_mem_faces hτ
  have hvA : v ∈ L.space ∩ convexHull ℝ (σ : Set E) :=
    ⟨L.convexHull_subset_space (hface w₀ hw₀).2 (subset_convexHull ℝ _ (hface w₀ hw₀).1),
      subset_convexHull ℝ _ hvσ.1⟩
  refine ⟨σ, Subset.antisymm (fun x hx => ?_) (union_subset (fun x hx => ?_)
    (K.convexHull_subset_space hσ)), ⟨v, hvA⟩, isPreconnected_of_forall v fun x hx => ?_⟩
  · obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    by_cases h : s = σ ∨ s = τ
    · exact .inr (h.elim (fun e => e ▸ hxs) fun e => convexHull_mono (Finset.coe_subset.2 hτσ)
        (e ▸ hxs))
    · exact .inl (L.convexHull_subset_space ((hmem s).2 ⟨hs, not_or.1 h⟩) hxs)
  · obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact K.convexHull_subset_space ((hmem s).1 hs).1 hxs
  · -- the point lies in a face of the simplex that contains the vertex
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx.1
    have hs' := (hmem s).1 hs
    obtain ⟨w, hw, hws⟩ := Finset.not_subset.1 fun h : τ ⊆ s =>
      (hfree s hs'.1 h).elim hs'.2.2 hs'.2.1
    have hx' : x ∈ convexHull ℝ (σ.erase w : Set E) := by
      refine convexHull_mono ?_ (K.inter_subset_convexHull hs'.1 hσ ⟨hxs, hx.2⟩)
      exact fun z hz => Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => hws (h ▸ hz.1), hz.2⟩)
    refine ⟨convexHull ℝ (σ.erase w : Set E), subset_inter
      (L.convexHull_subset_space (hface w hw).2) (convexHull_mono (Finset.erase_subset w σ)),
      subset_convexHull ℝ _ (hface w hw).1, hx', (convex_convexHull ℝ _).isPreconnected⟩

/-- An elementary collapse of a finite complex keeps its polyhedron connected or disconnected. -/
theorem isConnected_space_iff_of_isElementaryCollapse (hK : K.faces.Finite)
    (h : IsElementaryCollapse K L) : IsConnected K.space ↔ IsConnected L.space := by
  obtain ⟨s, hKL, hA⟩ := exists_simplex_of_isElementaryCollapse h
  have hs : IsPreconnected (convexHull ℝ (s : Set E)) := (convex_convexHull ℝ _).isPreconnected
  have hsc : IsClosed (convexHull ℝ (s : Set E)) := (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hLc : IsClosed L.space := by
    have hL : L.faces.Finite := by
      obtain ⟨σ, τ, -, -, -, -, -, hL⟩ := h
      exact hL ▸ hK.subset sdiff_subset
    exact (hL.isCompact_biUnion fun t _ => t.finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨v, hv⟩ := hA.nonempty
  refine ⟨fun hc => ⟨⟨v, hv.1⟩, ?_⟩, fun hc => hKL ▸ ⟨⟨v, .inl hv.1⟩,
    hc.isPreconnected.union v hv.1 hv.2 hs⟩⟩
  -- a separation of the rest has the common part on one side, and separates the whole
  rw [isPreconnected_closed_iff]
  intro U V hU hV hUV hLU hLV
  by_contra hne
  have key : ∀ U V : Set E, IsClosed U → IsClosed V → L.space ⊆ U ∪ V → (L.space ∩ V).Nonempty →
      L.space ∩ convexHull ℝ (s : Set E) ⊆ U → (L.space ∩ (U ∩ V)).Nonempty := by
    intro U V hU hV hUV ⟨y, hy⟩ hsub
    obtain ⟨x, -, hx | hx, hx'⟩ := isPreconnected_closed_iff.1 hc.isPreconnected
      (L.space ∩ U ∪ convexHull ℝ (s : Set E)) (L.space ∩ V) ((hLc.inter hU).union hsc)
      (hLc.inter hV) (fun x hx => (hKL ▸ hx).elim
        (fun hx => (hUV hx).imp (fun h => .inl ⟨hx, h⟩) fun h => ⟨hx, h⟩) fun hx => .inl (.inr hx))
      ⟨v, hKL ▸ .inl hv.1, .inr hv.2⟩ ⟨y, hKL ▸ .inl hy.1, hy⟩
    · exact ⟨x, hx.1, hx.2, hx'.2⟩
    · exact ⟨x, hx'.1, hsub ⟨hx'.1, hx⟩, hx'.2⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hA.isPreconnected U V hU hV
    (inter_subset_left.trans hUV) (by
      refine eq_empty_of_forall_notMem fun x hx => hne ⟨x, hx.1.1, hx.2⟩) with h | h
  · exact hne (key U V hU hV hUV hLV h)
  · exact hne (inter_comm U V ▸ key V U hV hU (union_comm U V ▸ hUV) hLU h)

/-- **A polyhedron is connected exactly when what it collapses onto is.** -/
theorem isConnected_iff_of_polyhedronCollapses {P Q : Set E} (h : PolyhedronCollapses P Q) :
    IsConnected P ↔ IsConnected Q := by
  obtain ⟨S, L, hS, rfl, rfl, hcol⟩ := h
  induction hcol with
  | refl => rfl
  | tail h₁ h₂ ih =>
    exact ih.trans (isConnected_space_iff_of_isElementaryCollapse (finite_of_reflTransGen h₁ hS) h₂)

/-- No nonempty polyhedron collapses onto nothing. -/
theorem nonempty_of_polyhedronCollapses {P Q : Set E} (h : PolyhedronCollapses P Q)
    (hP : P.Nonempty) : Q.Nonempty := by
  obtain ⟨S, L, hS, rfl, rfl, hcol⟩ := h
  induction hcol with
  | refl => exact hP
  | tail _ h₂ _ =>
    obtain ⟨s, -, hA⟩ := exists_simplex_of_isElementaryCollapse h₂
    exact hA.nonempty.mono inter_subset_left

end HandleCalculus
