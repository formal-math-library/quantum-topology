import Canon.Published2.GraphHomology.Basic

/-!
# Cycles of a graph and their images

## Main results

* `Published2.GraphHomology.mem_cycles`: a function on the oriented edges is a cycle if and only if
  it is a chain whose values on the edges that end at a vertex have sum zero.
* `Published2.GraphHomology.count_mem_chains`, `Published2.GraphHomology.count_mem_cycles`: the
  image of a chain, of a cycle, under a map of graphs is one.
-/

open Finsupp

namespace Published2.GraphHomology

variable {V L W K : Type*} {R : Type*} [CommRing R] {Γ : LinkGraph V L} {Δ : LinkGraph W K}

theorem mem_cycles {c : L → R} :
    c ∈ cycles R Γ ↔ c ∈ chains R Γ ∧ ∀ x, ∑ᶠ (e) (_ : Γ.target e = x), c e = 0 := by
  constructor
  · rintro ⟨⟨c, hc⟩, h, rfl⟩
    exact ⟨hc, fun x => congrFun h x⟩
  · exact fun h => ⟨⟨c, h.1⟩, funext h.2, rfl⟩

/-- The value of the chain of an edge path. -/
theorem pathChain_apply [DecidableEq L] (p : List L) (e : L) :
    (pathChain R Γ p : L → R) e = p.count e - p.count (Γ.reverse e) := by
  rw [pathChain]
  congr!

/-- The chain of an edge path as a sum. -/
theorem ofSupportFinite_pathChain (p : List L) :
    ofSupportFinite _ (pathChain R Γ p).2.1 = pathSum R p - pathSum R (Graph.inverse Γ p) := by
  classical
  ext e
  rw [Finsupp.sub_apply, ← mapDomain_reverse_pathSum, mapDomain_reverse_apply, pathSum_apply,
    pathSum_apply]
  exact pathChain_apply p e

/-- The boundary of the chain of an edge path is its last vertex minus its first one. -/
theorem boundary_pathChain [DecidableEq V] {x y : V} {p : List L} (h : Graph.IsEdgePath Γ x p y) :
    boundary R Γ (pathChain R Γ p) = Pi.single y 1 - Pi.single x 1 := by
  funext z
  refine (finsum_fiber (pathChain R Γ p).2.1 _ z).trans ?_
  have h1 := mapDomain_target_pathSum (R := R) h
  rw [ofSupportFinite_pathChain, mapDomain_sub, mapDomain_target_pathSum_inverse,
    sub_eq_sub_iff_add_eq_add.2 (h1.trans (add_comm _ _)), Finsupp.sub_apply, single_eq_pi_single,
    single_eq_pi_single]
  rfl

/-- The image of a chain under a map of graphs is a chain. -/
theorem count_mem_chains [DecidableEq K] (f : GraphMap Γ Δ) {c : L → R} (hc : c ∈ chains R Γ) :
    (fun k => ∑ᶠ e, c e * ((f.onEdge e).count k : R)) ∈ chains R Δ := by
  have h : (fun k => ∑ᶠ e, c e * ((f.onEdge e).count k : R)) =
      mapSum R f (ofSupportFinite c hc.1) := funext fun k => finsum_mul_count hc.1 f k
  rw [h]
  exact ⟨(mapSum R f (ofSupportFinite c hc.1)).hasFiniteSupport, mapSum_apply_reverse f hc.2⟩

/-- The image of a cycle under a map of graphs is a cycle. -/
theorem count_mem_cycles [DecidableEq K] (f : GraphMap Γ Δ) {c : L → R} (hc : c ∈ cycles R Γ) :
    (fun k => ∑ᶠ e, c e * ((f.onEdge e).count k : R)) ∈ cycles R Δ := by
  obtain ⟨hc, h0⟩ := mem_cycles.1 hc
  have h1 := count_mem_chains f hc
  refine mem_cycles.2 ⟨h1, fun x => ?_⟩
  have h2 : ofSupportFinite _ h1.1 = mapSum R f (ofSupportFinite c hc.1) :=
    Finsupp.ext fun k => finsum_mul_count hc.1 f k
  have h3 : mapDomain Γ.target (ofSupportFinite c hc.1) = 0 :=
    Finsupp.ext fun y => (finsum_fiber hc.1 _ y).symm.trans (h0 y)
  rw [finsum_fiber h1.1, h2, mapDomain_target_mapSum f hc.2, h3, mapDomain_zero]
  rfl

/-- The image of a sum of two chains. -/
theorem finsum_add_mul_count [DecidableEq K] (f : GraphMap Γ Δ) {c d : L → R}
    (hc : c.support.Finite) (hd : d.support.Finite) (k : K) :
    ∑ᶠ e, (c + d) e * ((f.onEdge e).count k : R) =
      ∑ᶠ e, c e * ((f.onEdge e).count k : R) + ∑ᶠ e, d e * ((f.onEdge e).count k : R) := by
  have h : (c + d).support.Finite := (hc.union hd).subset (Function.support_add c d)
  rw [finsum_mul_count hc, finsum_mul_count hd, finsum_mul_count h, ofSupportFinite_add hc hd h,
    map_add, Finsupp.add_apply]

/-- The image of a multiple of a chain. -/
theorem finsum_smul_mul_count [DecidableEq K] (f : GraphMap Γ Δ) (r : R) {c : L → R}
    (hc : c.support.Finite) (k : K) :
    ∑ᶠ e, (r • c) e * ((f.onEdge e).count k : R) =
      r • ∑ᶠ e, c e * ((f.onEdge e).count k : R) := by
  have h : (r • c).support.Finite := hc.subset (Function.support_const_smul_subset r c)
  rw [finsum_mul_count hc, finsum_mul_count h, ofSupportFinite_smul r hc h, map_smul,
    Finsupp.smul_apply]

end Published2.GraphHomology
