/-
The parts of a stable map that the circle fixes.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Components
import Canon.Lemmas.GromovWitten.FixedMaps.Vertices

/-!
# The parts of a fixed map

The circle fixes a stable map.  The components of the domain are contracted, or they are covers
`z ↦ z ^ d` of the sphere.  At a vertex lie contracted components and ends of covers.  If there are
contracted components, then every cover that ends at the vertex is joined to one of them by a node.
If there are none, then the vertex is a point: one cover ends there, or two that a node joins.

## Main definitions

* `GromovWitten.FixedMaps.Dissection`: the covers of a fixed map as maps of the sphere.

## Main results

* `GromovWitten.FixedMaps.nonempty_dissection`: every fixed map has them.
* `GromovWitten.FixedMaps.Dissection.exists_mem_contracted`: vertices with contracted components.
* `GromovWitten.FixedMaps.Dissection.liesAt_iff`: vertices without.
-/

open Function Set Topology StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {g n d a b e : ℕ}

namespace StableMap

variable {f : StableMap g n d} {q : OnePoint ℂ} {V W : f.Vertex q} {x y : f.curve.carrier}

variable (f) in
/-- The points on the components on which the map is constant. -/
def contracted : Set f.curve.carrier :=
  {x | ∀ y ∈ connectedComponent x, f.toFun y = f.toFun x}

/-- The map has one value at a node. -/
theorem toFun_eq_of_mem_nodePairs (h : s(x, y) ∈ f.curve.nodePairs) : f.toFun x = f.toFun y := by
  obtain ⟨k, hk⟩ := h
  rcases Sym2.eq_iff.1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [f.toFun_node k, (f.toFun_node k).symm]

theorem exists_liesAt (V : f.Vertex q) : ∃ x, f.LiesAt x V := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep V
  exact ⟨x.1, x.2, rfl⟩

theorem LiesAt.eq (h : f.LiesAt x V) (h' : f.LiesAt x W) : V = W :=
  h.2.symm.trans h'.2

theorem LiesAt.of_mem_connectedComponent (h : f.LiesAt x V) (hy : y ∈ connectedComponent x)
    (hxy : f.toFun y = f.toFun x) : f.LiesAt y V :=
  ⟨hxy.trans h.1, (Quot.sound (.inl (ConnectedComponents.coe_eq_coe'.2 hy))).trans h.2⟩

theorem LiesAt.of_mem_nodePairs (h : f.LiesAt x V) (hxy : s(x, y) ∈ f.curve.nodePairs) :
    f.LiesAt y V :=
  ⟨(toFun_eq_of_mem_nodePairs hxy).symm.trans h.1, (Quot.sound (.inr hxy)).symm.trans h.2⟩

/-- What is closed under nodes and components contains all points of a vertex or none. -/
theorem LiesAt.mem_of_mem {T : Set f.curve.carrier}
    (hT : ∀ x ∈ T, ∀ y ∈ connectedComponent x, f.toFun y = f.toFun x → y ∈ T)
    (hT' : ∀ x ∈ T, ∀ y, s(x, y) ∈ f.curve.nodePairs → y ∈ T) (hx : f.LiesAt x V)
    (hy : f.LiesAt y V) (hxT : x ∈ T) : y ∈ T := by
  obtain ⟨hx, rfl⟩ := hx
  obtain ⟨hy, h⟩ := hy
  have h' := Quot.eqvGen_exact h
  suffices ∀ u w : {x // f.toFun x = q}, Relation.EqvGen _ u w → (u.1 ∈ T ↔ w.1 ∈ T) from
    (this _ _ h').2 hxT
  intro u w huw
  induction huw with
  | rel u w huw =>
    rcases huw with huw | huw
    · exact ⟨fun h => hT _ h _ (ConnectedComponents.coe_eq_coe'.1 huw.symm) (w.2.trans u.2.symm),
        fun h => hT _ h _ (ConnectedComponents.coe_eq_coe'.1 huw) (u.2.trans w.2.symm)⟩
    · exact ⟨fun h => hT' _ h _ huw, fun h => hT' _ h _ (Sym2.eq_swap ▸ huw)⟩
  | refl u => exact Iff.rfl
  | symm u w _ ih => exact ih.symm
  | trans u v w _ _ ih ih' => exact ih.trans ih'

/-- The points over `0` and `∞` lie at the numbered vertices. -/
theorem Numbering.exists_liesAt_vertex (ν : f.Numbering a b e) {s : Bool}
    (h : f.toFun x = endPoint s) : ∃ v, v.isRight = s ∧ f.LiesAt x (ν.vertex v) := by
  cases s
  · exact ⟨.inl (ν.1.symm (Quot.mk _ ⟨x, h⟩)), rfl, h, (ν.1.apply_symm_apply _).symm⟩
  · exact ⟨.inr (ν.2.1.symm (Quot.mk _ ⟨x, h⟩)), rfl, h, (ν.2.1.apply_symm_apply _).symm⟩

/-- A point lies at one vertex. -/
theorem Numbering.eq_of_liesAt_vertex (ν : f.Numbering a b e) {v w : Fin a ⊕ Fin b}
    (hv : f.LiesAt x (ν.vertex v)) (hw : f.LiesAt x (ν.vertex w)) : v = w := by
  have h : v.isRight = w.isRight := endPoint_injective (hv.1.symm.trans hw.1)
  rcases v with v | v <;> rcases w with w | w <;> cases h
  exacts [congrArg _ (ν.1.injective (hv.eq hw)), congrArg _ (ν.2.1.injective (hv.eq hw))]

end StableMap

/-- The other branch of a node is determined. -/
theorem eq_of_mem_nodePairs_of_mem {C : NodalCurve n} {x y z : C.carrier}
    (hy : s(x, y) ∈ C.nodePairs) (hz : s(x, z) ∈ C.nodePairs) : y = z := by
  have key {k : Fin C.nodes} {u w : C.carrier} (h : s((C.node k).1, (C.node k).2) = s(u, w)) :
      ∃ b, C.branch (k, b) = u ∧ C.branch (k, !b) = w := by
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩]
  obtain ⟨k, hk⟩ := hy
  obtain ⟨l, hl⟩ := hz
  obtain ⟨b, rfl, rfl⟩ := key hk
  obtain ⟨c, hc, rfl⟩ := key hl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (C.injective_branch hc)
  rfl

/-- The branches of a node differ. -/
theorem ne_of_mem_nodePairs {C : NodalCurve n} {x y : C.carrier} (h : s(x, y) ∈ C.nodePairs) :
    x ≠ y := by
  rintro rfl
  obtain ⟨k, hk⟩ := h
  rcases Sym2.eq_iff.1 hk with h | h <;> exact C.node_fst_ne_snd k (h.1.trans h.2.symm)

variable {f : StableMap g n d}

/-- The **covers of a fixed map**, with their degrees, as maps of the sphere. -/
structure Dissection (ν : f.Numbering a b e) where
  /-- The covers. -/
  cover : Fin e → OnePoint ℂ → f.curve.carrier
  /-- The degrees of the covers. -/
  degree : Fin e → ℕ
  degree_pos : ∀ k, 0 < degree k
  cover_spec : ∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (cover k) ∧ IsOpenEmbedding (cover k) ∧
    ∀ z, f.toFun (cover k z) = OnePoint.map (· ^ degree k) z
  component : ∀ k z, ConnectedComponents.mk (cover k z) = (ν.2.2 k).1

/-- **The covers of a fixed map** are such maps of the sphere. -/
theorem nonempty_dissection (hf : f.toModuli ∈ fixedLocus g n d) (ν : f.Numbering a b e) :
    Nonempty (Dissection ν) := by
  have h (k) : ∃ m, 0 < m ∧ ∃ j : OnePoint ℂ → f.curve.carrier, (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j ∧
      IsOpenEmbedding j ∧ ∀ z, f.toFun (j z) = OnePoint.map (· ^ m) z) ∧
        ∀ z, ConnectedComponents.mk (j z) = (ν.2.2 k).1 := by
    obtain ⟨x, y, hx, hy, hxy⟩ := (ν.2.2 k).2
    obtain ⟨m, hm, j, hj, ho, hr, hjf⟩ := StableMap.exists_cover hf (x := x)
      ⟨y, ConnectedComponents.coe_eq_coe'.1 (hy.trans hx.symm), hxy.symm⟩
    exact ⟨m, hm, j, ⟨hj, ho, hjf⟩, fun z =>
      (ConnectedComponents.coe_eq_coe'.2 (hr ▸ mem_range_self z)).trans hx⟩
  choose degree hd cover hc hK using h
  exact ⟨⟨cover, degree, hd, hc, hK⟩⟩

namespace Dissection

variable {ν : f.Numbering a b e} (D : Dissection ν)

/-- The ends of the covers. -/
def pole (s : Fin e × Bool) : f.curve.carrier :=
  D.cover s.1 (endPoint s.2)

variable {D} in
theorem toFun_cover_eq_endPoint_iff {k : Fin e} {z : OnePoint ℂ} {s : Bool} :
    f.toFun (D.cover k z) = endPoint s ↔ z = endPoint s := by
  rw [(D.cover_spec k).2.2, map_pow_eq_endPoint_iff (D.degree_pos k)]

@[simp]
theorem toFun_pole (s : Fin e × Bool) : f.toFun (D.pole s) = endPoint s.2 :=
  toFun_cover_eq_endPoint_iff.2 rfl

theorem injective_cover : Injective fun p : Fin e × OnePoint ℂ => D.cover p.1 p.2 := by
  rintro ⟨k, z⟩ ⟨l, w⟩ h
  obtain rfl : k = l := ν.2.2.injective (Subtype.ext ((D.component k z).symm.trans
    ((congrArg _ h).trans (D.component l w))))
  exact congrArg _ ((D.cover_spec k).2.1.injective h)

theorem injective_pole : Injective D.pole := fun s t h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj
    (D.injective_cover (a₁ := (s.1, endPoint s.2)) (a₂ := (t.1, endPoint t.2)) h)
  exact Prod.ext h₁ (endPoint_injective h₂)

/-- A cover is a component. -/
theorem range_cover (k : Fin e) (z : OnePoint ℂ) :
    range (D.cover k) = connectedComponent (D.cover k z) := by
  have h := (D.cover_spec k).2.1
  exact Subset.antisymm ((isPreconnected_range h.continuous).subset_connectedComponent
    (mem_range_self z)) (IsClopen.connectedComponent_subset
      ⟨(isCompact_range h.continuous).isClosed, h.isOpen_range⟩ (mem_range_self z))

theorem cover_notMem_contracted (k : Fin e) (z : OnePoint ℂ) : D.cover k z ∉ f.contracted := by
  intro h
  have h0 := h (D.cover k (endPoint false)) (D.range_cover k z ▸ mem_range_self _)
  have h1 := h (D.cover k (endPoint true)) (D.range_cover k z ▸ mem_range_self _)
  have h2 := h0.trans h1.symm
  rw [toFun_cover_eq_endPoint_iff.2 rfl, toFun_cover_eq_endPoint_iff.2 rfl] at h2
  exact absurd (endPoint_injective h2) (by decide)

/-- The points that are not on a contracted component are on a cover. -/
theorem exists_cover {x : f.curve.carrier} (hx : x ∉ f.contracted) : ∃ k z, D.cover k z = x := by
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ connectedComponent x, f.toFun y ≠ f.toFun x := by
    simpa [StableMap.contracted] using hx
  obtain ⟨k, hk⟩ := ν.2.2.surjective ⟨ConnectedComponents.mk x, x, y, rfl,
    ConnectedComponents.coe_eq_coe'.2 hy, hxy.symm⟩
  have h : ConnectedComponents.mk (D.cover k ∞) = ConnectedComponents.mk x :=
    (D.component k _).trans (congrArg Subtype.val hk)
  exact ⟨k, (D.range_cover k ∞ ▸ ConnectedComponents.coe_eq_coe'.1 h.symm : x ∈ range (D.cover k))⟩

/-- The points over `0` and `∞` are contracted or ends of covers. -/
theorem exists_pole {x : f.curve.carrier} (hx : x ∉ f.contracted) {s : Bool}
    (h : f.toFun x = endPoint s) : ∃ k, D.pole (k, s) = x := by
  obtain ⟨k, z, rfl⟩ := D.exists_cover hx
  exact ⟨k, congrArg (D.cover k) (toFun_cover_eq_endPoint_iff.1 h).symm⟩

/-- On a cover one point lies over `0` and one over `∞`. -/
theorem eq_pole {s : Fin e × Bool} {x : f.curve.carrier}
    (hx : x ∈ connectedComponent (D.pole s)) (h : f.toFun x = f.toFun (D.pole s)) :
    x = D.pole s := by
  rw [pole, ← D.range_cover] at hx
  obtain ⟨z, rfl⟩ := hx
  rw [toFun_pole, toFun_cover_eq_endPoint_iff] at h
  rw [h, pole]

/-- **An end of a cover that is not joined to a contracted component** makes up its vertex, together
with the end of a cover to which it is joined if there is one. -/
theorem liesAt_iff {q : OnePoint ℂ} {V : f.Vertex q} {s : Fin e × Bool}
    (hs : f.LiesAt (D.pole s) V)
    (h : ∀ x, s(D.pole s, x) ∈ f.curve.nodePairs → x ∉ f.contracted) {x : f.curve.carrier} :
    f.LiesAt x V ↔ x = D.pole s ∨ s(D.pole s, x) ∈ f.curve.nodePairs := by
  refine ⟨fun hx => hs.mem_of_mem (T := {x | x = D.pole s ∨ s(D.pole s, x) ∈ f.curve.nodePairs})
    (fun x hx y hy hxy => ?_) (fun x hx y hxy => ?_) hx (.inl rfl), ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, D.pole (k, s.2) = x := by
      rcases hx with rfl | hx
      · exact ⟨s.1, rfl⟩
      · exact D.exists_pole (h x hx) ((StableMap.toFun_eq_of_mem_nodePairs hx).symm.trans
          (D.toFun_pole s))
    rwa [D.eq_pole hy hxy]
  · rcases hx with rfl | hx
    · exact .inr hxy
    · exact .inl (eq_of_mem_nodePairs_of_mem hxy (Sym2.eq_swap ▸ hx))
  · rintro (rfl | hx)
    exacts [hs, hs.of_mem_nodePairs hx]

/-- If a contracted component lies at a vertex, then the covers that end there are joined to such
components. -/
theorem exists_mem_contracted {q : OnePoint ℂ} {V : f.Vertex q} {s : Fin e × Bool}
    (hs : f.LiesAt (D.pole s) V) {x : f.curve.carrier} (hx : f.LiesAt x V)
    (hxc : x ∈ f.contracted) : ∃ y ∈ f.contracted, s(D.pole s, y) ∈ f.curve.nodePairs := by
  by_contra! h
  rcases (D.liesAt_iff hs fun y hy hyc => h y hyc hy).1 hx with rfl | hx
  exacts [D.cover_notMem_contracted _ _ hxc, h x hxc hx]

/-- The vertices at which a cover ends, over `0` and over `∞`. -/
def ends (k : Fin e) : Fin a × Fin b :=
  (ν.1.symm (Quot.mk _ ⟨D.pole (k, false), D.toFun_pole _⟩),
    ν.2.1.symm (Quot.mk _ ⟨D.pole (k, true), D.toFun_pole _⟩))

theorem liesAt_pole (s : Fin e × Bool) : f.LiesAt (D.pole s)
    (ν.vertex (if s.2 then .inr (D.ends s.1).2 else .inl (D.ends s.1).1)) := by
  rcases s with ⟨k, _ | _⟩
  · exact ⟨D.toFun_pole _, (ν.1.apply_symm_apply _).symm⟩
  · exact ⟨D.toFun_pole _, (ν.2.1.apply_symm_apply _).symm⟩

end Dissection

end GromovWitten.FixedMaps
