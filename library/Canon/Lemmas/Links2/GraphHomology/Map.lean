import Canon.Published2.GraphHomology.Map

/-!
# The maps on chains and cycles of graphs: paths, identity and composition

## Main results

* `Published2.GraphHomology.chainMap_pathChain`: the image of the chain of an edge path is the chain
  of the image of the path.
* `Published2.GraphHomology.boundary_chainMap`: the map on chains commutes with the boundary.
* `Published2.GraphHomology.chainMap_id`, `Published2.GraphHomology.chainMap_comp`: functoriality.
-/

open Finsupp

namespace Published2.GraphHomology

variable {V L W K U J : Type*} {R : Type*} [CommRing R] {Γ : LinkGraph V L} {Δ : LinkGraph W K}
  {Θ : LinkGraph U J}

/-- The image of a chain as a sum. -/
theorem ofSupportFinite_chainMap (f : GraphMap Γ Δ) (c : chains R Γ) :
    ofSupportFinite _ (chainMap R f c).2.1 = mapSum R f (ofSupportFinite _ c.2.1) := by
  classical
  ext k
  refine Eq.trans ?_ (finsum_mul_count c.2.1 f k)
  change ∑ᶠ e, _ = _
  congr! 3

/-- A chain is determined by its sum. -/
theorem chains_ext {c d : chains R Γ} (h : ofSupportFinite _ c.2.1 = ofSupportFinite _ d.2.1) :
    c = d :=
  Subtype.ext (congrArg (fun x : L →₀ R => (x : L → R)) h)

/-- The image of the chain of an edge path is the chain of the image of the path. -/
theorem chainMap_pathChain (f : GraphMap Γ Δ) (p : List L) :
    chainMap R f (pathChain R Γ p) = pathChain R Δ (f.mapPath p) := by
  refine chains_ext ?_
  rw [ofSupportFinite_chainMap, ofSupportFinite_pathChain, ofSupportFinite_pathChain, map_sub,
    mapSum_pathSum, mapSum_pathSum, GraphMap.mapPath_inverse]

/-- The boundary of the image of a chain is the image of its boundary. -/
theorem boundary_chainMap (f : GraphMap Γ Δ) (c : chains R Γ) (y : W) :
    boundary R Δ (chainMap R f c) y = ∑ᶠ (x) (_ : f.onVertex x = y), boundary R Γ c x := by
  have h : ∀ x, boundary R Γ c x = mapDomain Γ.target (ofSupportFinite _ c.2.1) x :=
    finsum_fiber c.2.1 Γ.target
  have h1 : (boundary R Γ c).support.Finite := by
    rw [funext h]
    exact (mapDomain Γ.target (ofSupportFinite _ c.2.1)).hasFiniteSupport
  rw [finsum_fiber h1]
  refine (finsum_fiber (chainMap R f c).2.1 Δ.target y).trans ?_
  rw [ofSupportFinite_chainMap, mapDomain_target_mapSum f c.2.2]
  exact congrArg (fun a => mapDomain f.onVertex a y) (Finsupp.ext fun x => (h x).symm)

/-- The identity map of a graph induces the identity. -/
theorem chainMap_id : chainMap R (GraphMap.id Γ) = LinearMap.id := by
  refine LinearMap.ext fun c => chains_ext ?_
  have h : mapSum R (GraphMap.id Γ) = LinearMap.id := by
    ext e : 1
    refine LinearMap.ext_ring ?_
    simp [GraphMap.id]
  rw [ofSupportFinite_chainMap, h]
  rfl

/-- A composite of maps of graphs induces the composite. -/
theorem chainMap_comp (g : GraphMap Δ Θ) (f : GraphMap Γ Δ) :
    chainMap R (g.comp f) = chainMap R g ∘ₗ chainMap R f := by
  refine LinearMap.ext fun c => chains_ext ?_
  have h : mapSum R (g.comp f) = mapSum R g ∘ₗ mapSum R f := by
    ext e : 1
    refine LinearMap.ext_ring ?_
    simp [GraphMap.comp, mapSum_pathSum]
  rw [LinearMap.comp_apply, ofSupportFinite_chainMap, ofSupportFinite_chainMap,
    ofSupportFinite_chainMap, h]
  rfl

end Published2.GraphHomology
