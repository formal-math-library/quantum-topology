/-
The nodes of a curve that is put together along a graph.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Assembly
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblyNodes
import Canon.Lemmas.GromovWitten.FixedMaps.PushDeformations

/-!
# The nodes of a joined curve

Let a curve with nodes be put together along a graph.  The branches of its nodes are those of the
curves at the vertices, the marked points of these curves at which edges end, and the ends of edges,
except for those at vertices where nothing else is.

## Main definitions

* `GromovWitten.CurveGraph.endMarks`: the marked points at which edges end.

## Main results

* `GromovWitten.CurveGraph.IsJoined.mem_branches_curve`
* `GromovWitten.CurveGraph.IsJoined.mem_branches_cover`
* `GromovWitten.CurveGraph.IsJoined.isPart`: the curve at a vertex is a part of the whole.
-/

open Function Set Topology Canon.Models.RiemannSphereOnePoint
open StableMappingClass.Moduli RiemannSurface
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.CurveGraph

open FixedMaps (endPoint mem_branches_iff IsPart MapsNode)

variable {V E : Type} {n : ℕ} {Γ : CurveGraph V E n} [DecidableEq V]

variable (Γ) in
open scoped Classical in
/-- The marked points of the curve at a vertex **at which edges end**. -/
def endMarks (v : V) : Finset (Fin (Γ.numPoints v)) :=
  {x | ∃ s, (Γ.slots v)[(x : ℕ)]? = some (Sum.inl s)}

theorem mem_endMarks {v : V} {x : Fin (Γ.numPoints v)} :
    x ∈ Γ.endMarks v ↔ ∃ s, (Γ.slots v)[(x : ℕ)]? = some (Sum.inl s) := by
  classical
  simp [endMarks]

variable {C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)} {D : NodalCurve n}
  {i : ∀ v, (C v).carrier → D.carrier} {j : E → OnePoint ℂ → D.carrier}

omit [DecidableEq V] in
/-- If a connected graph has another vertex than `v`, then an edge ends at `v`. -/
theorem IsConnected.exists_ends_eq_of_ne (h : Γ.IsConnected) {v w : V} (hvw : v ≠ w) :
    ∃ s : E × Bool, Γ.ends s.1 s.2 = v := by
  obtain ⟨k⟩ : Nonempty E := by
    by_contra hE
    induction h v w with
    | rel _ _ h => exact hE ⟨h.choose⟩
    | refl => exact hvw rfl
    | symm _ _ _ ih => exact ih hvw.symm
    | trans a b c _ _ ih ih' =>
      by_cases hab : a = b
      exacts [ih' (hab ▸ hvw), ih hab]
  exact h.exists_ends_eq k v

namespace IsJoined

/-- The curves of the vertices are disjoint. -/
theorem curve_injective (hD : Γ.IsJoined C D i j) {v v' : V} (hv : ¬ Γ.IsPoint v)
    (hv' : ¬ Γ.IsPoint v') {x : (C v).carrier} {x' : (C v').carrier} (h : i v x = i v' x') :
    (⟨v, x⟩ : Σ v, (C v).carrier) = ⟨v', x'⟩ := by
  have h1 := Sum.inl_injective
    (hD.bijective.1 (a₁ := .inl ⟨⟨v, hv⟩, x⟩) (a₂ := .inl ⟨⟨v', hv'⟩, x'⟩) h)
  cases h1
  rfl

/-- The spheres are disjoint. -/
theorem cover_injective (hD : Γ.IsJoined C D i j) {k k' : E} {z z' : OnePoint ℂ}
    (h : j k z = j k' z') : k = k' ∧ z = z' :=
  Prod.mk.inj (Sum.inr_injective (hD.bijective.1 (a₁ := .inr (k, z)) (a₂ := .inr (k', z')) h))

/-- The spheres are disjoint from the curves of the vertices. -/
theorem curve_ne_cover (hD : Γ.IsJoined C D i j) {v : V} (hv : ¬ Γ.IsPoint v)
    (x : (C v).carrier) (k : E) (z : OnePoint ℂ) : i v x ≠ j k z := fun h =>
  Sum.inl_ne_inr (hD.bijective.1 (a₁ := .inl ⟨⟨v, hv⟩, x⟩) (a₂ := .inr (k, z)) h)

/-- Different ends of edges are different points. -/
theorem end_injective (hD : Γ.IsJoined C D i j) {s t : E × Bool}
    (h : j s.1 (endPoint s.2) = j t.1 (endPoint t.2)) : s = t := by
  obtain ⟨h1, h2⟩ := hD.cover_injective h
  refine Prod.ext h1 ?_
  cases hs : s.2 <;> cases ht : t.2 <;> simp_all [endPoint]

/-- **The branches on the curve of a vertex** are those of its nodes, and the marked points at which
edges end. -/
theorem mem_branches_curve (hD : Γ.IsJoined C D i j) {v : V} (hv : ¬ Γ.IsPoint v)
    {x : (C v).carrier} : i v x ∈ branches D.node ↔
      x ∈ branches (C v).node ∪ (C v).mark '' Γ.endMarks v := by
  rw [mem_branches_iff]
  constructor
  · rintro ⟨w, hw, hx⟩
    obtain ⟨v', hv', w', hw', rfl⟩ | ⟨v', x', s, hv', hs, rfl⟩ | ⟨s, t, -, -, -, rfl⟩ :=
      (hD.mem_nodePairs w).1 hw
    · obtain ⟨x', hx', h⟩ := Sym2.mem_map.1 hx
      cases hD.curve_injective hv' hv h
      exact .inl ((mem_branches_iff (C := toNodalCurve (C v))).2 ⟨w', hw', hx'⟩)
    · obtain h | h := Sym2.mem_iff.1 hx
      · cases hD.curve_injective hv hv' h
        exact .inr ⟨x', mem_endMarks.2 ⟨s, hs⟩, rfl⟩
      · exact (hD.curve_ne_cover hv x _ _ h).elim
    · obtain h | h := Sym2.mem_iff.1 hx <;> exact (hD.curve_ne_cover hv x _ _ h).elim
  · rintro (hx | ⟨x, hx, rfl⟩)
    · obtain ⟨w, hw, hx⟩ := (mem_branches_iff (C := toNodalCurve (C v))).1 hx
      exact ⟨_, (hD.mem_nodePairs _).2 (.inl ⟨v, hv, w, hw, rfl⟩), Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩
    · obtain ⟨s, hs⟩ := mem_endMarks.1 hx
      exact ⟨_, (hD.mem_nodePairs _).2 (.inr (.inl ⟨v, x, s, hv, hs, rfl⟩)), Sym2.mem_mk_left ..⟩

/-- The branches on the spheres are ends. -/
theorem exists_eq_endPoint (hD : Γ.IsJoined C D i j) {k : E} {z : OnePoint ℂ}
    (hz : j k z ∈ branches D.node) : ∃ s, z = endPoint s := by
  obtain ⟨w, hw, hx⟩ := mem_branches_iff.1 hz
  obtain ⟨v', hv', w', hw', rfl⟩ | ⟨v', x', s, hv', hs, rfl⟩ | ⟨s, t, -, -, -, rfl⟩ :=
    (hD.mem_nodePairs w).1 hw
  · obtain ⟨x', -, h⟩ := Sym2.mem_map.1 hx
    exact (hD.curve_ne_cover hv' x' k z h).elim
  · obtain h | h := Sym2.mem_iff.1 hx
    · exact (hD.curve_ne_cover hv' _ _ _ h.symm).elim
    · exact ⟨s.2, (hD.cover_injective h).2⟩
  · obtain h | h := Sym2.mem_iff.1 hx
    · exact ⟨s.2, (hD.cover_injective h).2⟩
    · exact ⟨t.2, (hD.cover_injective h).2⟩

/-- An end of an edge is a branch if it lies on a curve, or meets another edge. -/
theorem mem_branches_cover (hD : Γ.IsJoined C D i j) {s : E × Bool} :
    j s.1 (endPoint s.2) ∈ branches D.node ↔
      ¬ Γ.IsPoint (Γ.ends s.1 s.2) ∨ ∃ t, s ≠ t ∧ Γ.ends s.1 s.2 = Γ.ends t.1 t.2 := by
  constructor
  · intro hz
    obtain ⟨w, hw, hx⟩ := mem_branches_iff.1 hz
    obtain ⟨v', hv', w', hw', rfl⟩ | ⟨v', x', t, hv', ht, rfl⟩ | ⟨t, t', h1, h2, -, rfl⟩ :=
      (hD.mem_nodePairs w).1 hw
    · obtain ⟨x', -, h⟩ := Sym2.mem_map.1 hx
      exact (hD.curve_ne_cover hv' x' _ _ h).elim
    · obtain h | h := Sym2.mem_iff.1 hx
      · exact (hD.curve_ne_cover hv' _ _ _ h.symm).elim
      · rw [hD.end_injective h, ← slotVertex_inl, slotVertex_of_getElem? ht]
        exact .inl hv'
    · obtain h | h := Sym2.mem_iff.1 hx
      · exact .inr ⟨t', hD.end_injective h ▸ h1, hD.end_injective h ▸ h2⟩
      · exact .inr ⟨t, hD.end_injective h ▸ h1.symm, hD.end_injective h ▸ h2.symm⟩
  · intro h
    by_cases hs : Γ.IsPoint (Γ.ends s.1 s.2)
    · obtain ⟨t, h1, h2⟩ := h.resolve_left (not_not.2 hs)
      exact mem_branches_iff.2 ⟨_, (hD.mem_nodePairs _).2 (.inr (.inr ⟨s, t, h1, h2, hs, rfl⟩)),
        Sym2.mem_mk_left ..⟩
    · obtain ⟨x, hx, hsx⟩ := exists_getElem?_slots (Γ := Γ) (.inl s)
      rw [slotVertex_inl, ← numPoints_of_not_isPoint hs] at hx
      exact mem_branches_iff.2 ⟨_, (hD.mem_nodePairs _).2
        (.inr (.inl ⟨_, ⟨x, hx⟩, s, hs, hsx, rfl⟩)), Sym2.mem_mk_right ..⟩

/-- **The special points on the curve of a vertex** are the special points of this curve. -/
theorem curve_mem_specialSet_iff (hD : Γ.IsJoined C D i j) (hΓ : Γ.IsConnected) {v : V}
    (hv : ¬ Γ.IsPoint v) {x : (C v).carrier} :
    i v x ∈ D.specialSet ↔ x ∈ (toNodalCurve (C v)).specialSet := by
  have h1 : i v x ∈ D.branchSet ↔
      x ∈ (toNodalCurve (C v)).branchSet ∨ x ∈ (C v).mark '' Γ.endMarks v := by
    rw [NodalCurve.mem_branchSet_iff_exists_pair, NodalCurve.mem_branchSet_iff_exists_pair,
      ← mem_branches_iff, ← mem_branches_iff]
    exact hD.mem_branches_curve hv
  constructor
  · rintro (h | ⟨y, hy⟩)
    · obtain h | ⟨y, -, hy⟩ := h1.1 h
      exacts [.inl h, .inr ⟨y, hy⟩]
    · by_cases hp : Γ.IsPoint (Γ.mark y)
      · obtain ⟨t, ht⟩ := hΓ.exists_ends_eq_of_ne (ne_of_mem_of_not_mem (s := {v | Γ.IsPoint v})
          hp hv)
        exact (hD.curve_ne_cover hv _ _ _
          (hy.symm.trans (hD.mark_cover y t ht.symm ((congrArg Γ.IsPoint ht).mpr hp)))).elim
      · obtain ⟨k, hk, hky⟩ := exists_getElem?_slots (Γ := Γ) (.inr y)
        rw [slotVertex_inr, ← numPoints_of_not_isPoint hp] at hk
        cases hD.curve_injective hv hp (hy.symm.trans (hD.mark_curve _ ⟨k, hk⟩ y hp hky))
        exact .inr ⟨_, rfl⟩
  · rintro (h | ⟨y, rfl⟩)
    · exact .inl (h1.2 (.inl h))
    · have hy : (y : ℕ) < (Γ.slots v).length := by rw [← numPoints_of_not_isPoint hv]; exact y.2
      rcases hs : (Γ.slots v)[(y : ℕ)] with s | z
      · exact .inl (h1.2 (.inr ⟨y, mem_endMarks.2 ⟨s, List.getElem?_eq_some_iff.2 ⟨hy, hs⟩⟩, rfl⟩))
      · exact .inr ⟨z, hD.mark_curve v y z hv (List.getElem?_eq_some_iff.2 ⟨hy, hs⟩)⟩

/-- The curve of a vertex is a part of the whole. -/
theorem isPart (hD : Γ.IsJoined C D i j) (hΓ : Γ.IsConnected) {v : V} (hv : ¬ Γ.IsPoint v) :
    IsPart (toNodalCurve (C v)) D (i v) where
  mdifferentiable := (hD.curve v hv).1
  isOpenEmbedding := (hD.curve v hv).2
  mem_specialSet_iff _ := hD.curve_mem_specialSet_iff hΓ hv
  exists_mapsNode k := by
    obtain ⟨k', hk'⟩ := (hD.mem_nodePairs _).2 (.inl ⟨v, hv, _, ⟨k, rfl⟩, rfl⟩)
    exact ⟨k', hk'.symm⟩

end IsJoined

end GromovWitten.CurveGraph
