/-
Maps of nodal curves whose components are contracted or are spheres with two ends.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Dissection

/-!
# The vertices and covers of a map of a nodal curve

Let `f` be a map of the normalisation of a nodal curve to a set, and `P` a set of places there.
Each component is contracted to a place, or it is a sphere of which `0` and `∞` alone lie over
places, and over different ones.  This is the shape of a stable map that a torus fixes, and `P`
consists of the fixed points of the torus.  The parts over the places that components and nodes join
together are the vertices of the map, and the spheres are its covers.  At a vertex lie contracted
components and ends of covers.  If there are contracted components, then every cover that ends at
the vertex is joined to one of them by a node.  If there are none, then the vertex is a point: one
cover ends there, or two that a node joins.

## Main definitions

* `GromovWitten.NodalMap.Vertex`: the vertices.
* `GromovWitten.NodalMap.IsDissection`: the covers.

## Main results

* `GromovWitten.NodalMap.IsDissection.exists_mem_contracted`: vertices with contracted components.
* `GromovWitten.NodalMap.IsDissection.liesAt_iff`: vertices without.
-/

open Function Set Topology StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open GromovWitten.FixedMaps
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.NodalMap

variable {n : ℕ} {A : NodalCurve n} {T : Type*} (f : A.carrier → T) (P : Set T)

/-- The points on the components on which a map is constant. -/
def contracted : Set A.carrier :=
  {x | ∀ y ∈ connectedComponent x, f y = f x}

/-- The **vertices** of a map of a nodal curve, for a set `P` of places: the classes of the points
over `P` that a node joins, or that have one value and lie on one component of the normalisation. -/
def Vertex : Type :=
  Quot fun x y : {x // f x ∈ P} =>
    (ConnectedComponents.mk x.1 = ConnectedComponents.mk y.1 ∧ f x = f y) ∨
      s(x.1, y.1) ∈ A.nodePairs

/-- A point of the normalisation lies at a vertex. -/
def LiesAt (x : A.carrier) (V : Vertex f P) : Prop :=
  ∃ h : f x ∈ P, Quot.mk _ ⟨x, h⟩ = V

/-- The maps `j` of the sphere are the **covers** of the map `f`: they are holomorphic and open, and
their images are disjoint and contain all points that are not contracted.  On a cover `0` and `∞`
alone lie over places, and over different ones.  Contracted components, nodes and marked points lie
over places, and `f` has one value at a node. -/
structure IsDissection {E : Type*} (j : E → OnePoint ℂ → A.carrier) : Prop where
  mdifferentiable : ∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (j k)
  isOpenEmbedding : ∀ k, IsOpenEmbedding (j k)
  injective : Injective fun p : E × OnePoint ℂ => j p.1 p.2
  mem_iff : ∀ k z, f (j k z) ∈ P ↔ ∃ s, z = endPoint s
  injective_end : ∀ k, Injective fun s => f (j k (endPoint s))
  exists_cover : ∀ x ∉ contracted f, ∃ k z, j k z = x
  mem_of_contracted : ∀ x ∈ contracted f, f x ∈ P
  mem_of_special : ∀ x ∈ A.specialSet, f x ∈ P
  apply_node : ∀ k, f (A.node k).1 = f (A.node k).2

variable {f P} {V W : Vertex f P} {x y : A.carrier}

theorem contracted_of_mem_connectedComponent (hx : x ∈ contracted f)
    (hy : y ∈ connectedComponent x) : y ∈ contracted f := fun z hz =>
  (hx z (connectedComponent_eq hy ▸ hz)).trans (hx y hy).symm

theorem exists_liesAt (V : Vertex f P) : ∃ x, LiesAt f P x V := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep V
  exact ⟨x.1, x.2, rfl⟩

theorem LiesAt.eq (h : LiesAt f P x V) (h' : LiesAt f P x W) : V = W :=
  h.2.symm.trans h'.2

theorem LiesAt.of_mem_connectedComponent (h : LiesAt f P x V) (hy : y ∈ connectedComponent x)
    (hxy : f y = f x) : LiesAt f P y V :=
  ⟨hxy ▸ h.1, (Quot.sound (.inl ⟨ConnectedComponents.coe_eq_coe'.2 hy, hxy⟩)).trans h.2⟩

/-- What is closed under nodes and components contains all points of a vertex or none. -/
theorem LiesAt.mem_of_mem {S : Set A.carrier}
    (hS : ∀ x ∈ S, ∀ y ∈ connectedComponent x, f y = f x → y ∈ S)
    (hS' : ∀ x ∈ S, ∀ y, s(x, y) ∈ A.nodePairs → y ∈ S) (hx : LiesAt f P x V)
    (hy : LiesAt f P y V) (hxS : x ∈ S) : y ∈ S := by
  obtain ⟨hx, rfl⟩ := hx
  obtain ⟨hy, h⟩ := hy
  have h' := Quot.eqvGen_exact h
  suffices ∀ u w : {x // f x ∈ P}, Relation.EqvGen _ u w → (u.1 ∈ S ↔ w.1 ∈ S) from
    (this _ _ h').2 hxS
  intro u w huw
  induction huw with
  | rel u w huw =>
    rcases huw with ⟨huw, hf⟩ | huw
    · exact ⟨fun h => hS _ h _ (ConnectedComponents.coe_eq_coe'.1 huw.symm) hf.symm,
        fun h => hS _ h _ (ConnectedComponents.coe_eq_coe'.1 huw) hf⟩
    · exact ⟨fun h => hS' _ h _ huw, fun h => hS' _ h _ (Sym2.eq_swap ▸ huw)⟩
  | refl u => exact Iff.rfl
  | symm u w _ ih => exact ih.symm
  | trans u v w _ _ ih ih' => exact ih.trans ih'

namespace IsDissection

variable {E : Type*} {j : E → OnePoint ℂ → A.carrier}

theorem apply_eq (hD : IsDissection f P j) (h : s(x, y) ∈ A.nodePairs) : f x = f y := by
  obtain ⟨k, hk⟩ := h
  rcases Sym2.eq_iff.1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hD.apply_node k, (hD.apply_node k).symm]

theorem liesAt_of_mem_nodePairs (hD : IsDissection f P j) (h : LiesAt f P x V)
    (hxy : s(x, y) ∈ A.nodePairs) : LiesAt f P y V :=
  ⟨hD.apply_eq hxy ▸ h.1, (Quot.sound (.inr hxy)).symm.trans h.2⟩

/-- The ends of the covers lie over places. -/
theorem end_mem (hD : IsDissection f P j) (s : E × Bool) : f (j s.1 (endPoint s.2)) ∈ P :=
  (hD.mem_iff _ _).2 ⟨_, rfl⟩

theorem injective_ends (hD : IsDissection f P j) :
    Injective fun s : E × Bool => j s.1 (endPoint s.2) := fun s t h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj
    (hD.injective (a₁ := (s.1, endPoint s.2)) (a₂ := (t.1, endPoint t.2)) h)
  exact Prod.ext h₁ (endPoint_injective h₂)

/-- A cover is a component. -/
theorem range_cover (hD : IsDissection f P j) (k : E) (z : OnePoint ℂ) :
    range (j k) = connectedComponent (j k z) := by
  have h := hD.isOpenEmbedding k
  exact Subset.antisymm ((isPreconnected_range h.continuous).subset_connectedComponent
    (mem_range_self z)) (IsClopen.connectedComponent_subset
      ⟨(isCompact_range h.continuous).isClosed, h.isOpen_range⟩ (mem_range_self z))

theorem cover_notMem_contracted (hD : IsDissection f P j) (k : E) (z : OnePoint ℂ) :
    j k z ∉ contracted f := by
  intro h
  have h0 := h (j k (endPoint false)) (hD.range_cover k z ▸ mem_range_self _)
  have h1 := h (j k (endPoint true)) (hD.range_cover k z ▸ mem_range_self _)
  exact absurd (hD.injective_end k (h0.trans h1.symm)) (by decide)

/-- The points over places are contracted or ends of covers. -/
theorem exists_end (hD : IsDissection f P j) (hx : x ∉ contracted f) (h : f x ∈ P) :
    ∃ s : E × Bool, j s.1 (endPoint s.2) = x := by
  obtain ⟨k, z, rfl⟩ := hD.exists_cover x hx
  obtain ⟨s, rfl⟩ := (hD.mem_iff k z).1 h
  exact ⟨(k, s), rfl⟩

/-- On a cover one point lies over the place of an end. -/
theorem eq_end (hD : IsDissection f P j) {s : E × Bool}
    (hx : x ∈ connectedComponent (j s.1 (endPoint s.2)))
    (h : f x = f (j s.1 (endPoint s.2))) : x = j s.1 (endPoint s.2) := by
  rw [← hD.range_cover] at hx
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := (hD.mem_iff s.1 z).1 (h ▸ hD.end_mem s)
  rw [hD.injective_end s.1 h]

/-- **An end of a cover that is not joined to a contracted component** makes up its vertex, together
with the end of a cover to which it is joined if there is one. -/
theorem liesAt_iff (hD : IsDissection f P j) {s : E × Bool}
    (hs : LiesAt f P (j s.1 (endPoint s.2)) V)
    (h : ∀ x, s(j s.1 (endPoint s.2), x) ∈ A.nodePairs → x ∉ contracted f) :
    LiesAt f P x V ↔
      x = j s.1 (endPoint s.2) ∨ s(j s.1 (endPoint s.2), x) ∈ A.nodePairs := by
  refine ⟨fun hx => hs.mem_of_mem
    (S := {x | x = j s.1 (endPoint s.2) ∨ s(j s.1 (endPoint s.2), x) ∈ A.nodePairs})
    (fun x hx y hy hxy => ?_) (fun x hx y hxy => ?_) hx (.inl rfl), ?_⟩
  · obtain ⟨t, rfl⟩ : ∃ t : E × Bool, j t.1 (endPoint t.2) = x := by
      rcases hx with rfl | hx
      · exact ⟨s, rfl⟩
      · exact hD.exists_end (h x hx) (hD.apply_eq hx ▸ hD.end_mem s)
    rwa [hD.eq_end hy hxy]
  · rcases hx with rfl | hx
    · exact .inr hxy
    · exact .inl (eq_of_mem_nodePairs_of_mem hxy (Sym2.eq_swap ▸ hx))
  · rintro (rfl | hx)
    exacts [hs, hD.liesAt_of_mem_nodePairs hs hx]

/-- If a contracted component lies at a vertex, then the covers that end there are joined to such
components. -/
theorem exists_mem_contracted (hD : IsDissection f P j) {s : E × Bool}
    (hs : LiesAt f P (j s.1 (endPoint s.2)) V) (hx : LiesAt f P x V) (hxc : x ∈ contracted f) :
    ∃ y ∈ contracted f, s(j s.1 (endPoint s.2), y) ∈ A.nodePairs := by
  by_contra! h
  rcases (hD.liesAt_iff hs fun y hy hyc => h y hyc hy).1 hx with rfl | hx
  exacts [hD.cover_notMem_contracted _ _ hxc, h x hxc hx]

/-- There are finitely many covers. -/
theorem finite_cover (hD : IsDissection f P j) : Finite E := by
  have := ChartedSpace.locallyConnectedSpace ℂ A.carrier
  refine Finite.of_injective (fun k => ConnectedComponents.mk (j k ∞)) fun k l h => ?_
  obtain ⟨z, hz⟩ : j k ∞ ∈ range (j l) := by
    rw [hD.range_cover l ∞]
    exact ConnectedComponents.coe_eq_coe'.1 h
  exact congrArg Prod.fst (hD.injective (a₁ := (k, ∞)) (a₂ := (l, z)) hz.symm)

/-- There are finitely many vertices. -/
theorem finite_vertex (hD : IsDissection f P j) : Finite (Vertex f P) := by
  have := ChartedSpace.locallyConnectedSpace ℂ A.carrier
  have := hD.finite_cover
  let F : {K : ConnectedComponents A.carrier // ∃ x ∈ contracted f, ConnectedComponents.mk x = K} ⊕
      E × Bool → Vertex f P :=
    Sum.elim (fun K => Quot.mk _ ⟨K.2.choose, hD.mem_of_contracted _ K.2.choose_spec.1⟩)
      fun s => Quot.mk _ ⟨_, hD.end_mem s⟩
  refine Finite.of_surjective F ?_
  rintro ⟨x, hx⟩
  by_cases hc : x ∈ contracted f
  · let K : {K : ConnectedComponents A.carrier //
      ∃ x ∈ contracted f, ConnectedComponents.mk x = K} := ⟨_, x, hc, rfl⟩
    have hK := K.2.choose_spec.2
    exact ⟨.inl K, Quot.sound (.inl ⟨hK, hc _ (ConnectedComponents.coe_eq_coe'.1 hK)⟩)⟩
  · obtain ⟨s, rfl⟩ := hD.exists_end hc hx
    exact ⟨.inr s, rfl⟩

end IsDissection

end GromovWitten.NodalMap
