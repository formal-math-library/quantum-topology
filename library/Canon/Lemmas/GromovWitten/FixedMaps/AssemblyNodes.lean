/-
The nodes of an assembled map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Uniqueness

/-!
# The nodes of an assembled map

The branches of the nodes of an assembled stable map are those of the curves at its vertices, the
marked points of these curves at which covers end, and the ends of covers, except for those at
vertices where nothing else is.

## Main definitions

* `GromovWitten.FixedMaps.endMarks`: the marked points at which covers end.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.mem_branches_curve`
* `GromovWitten.FixedMaps.IsAssembly.mem_branches_cover`
-/

open Function Set Topology Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli RiemannSurface
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {N : Fin a ⊕ Fin b → ℕ} {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)} {f : StableMap g (h + n) d}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier}

variable (Γ m) in
open scoped Classical in
/-- The marked points of the curve at a vertex **at which covers end**. -/
def endMarks (v : Fin a ⊕ Fin b) (N : ℕ) : Finset (Fin N) :=
  {x | ∃ s, (slots Γ m v)[(x : ℕ)]? = some (Sum.inl s)}

theorem mem_endMarks {v : Fin a ⊕ Fin b} {N : ℕ} {x : Fin N} :
    x ∈ endMarks Γ m v N ↔ ∃ s, (slots Γ m v)[(x : ℕ)]? = some (Sum.inl s) := by
  classical
  simp [endMarks]

/-- A point is a branch if it lies in a pair that is glued. -/
theorem mem_branches_iff {n : ℕ} {C : NodalCurve n} {y : C.carrier} :
    y ∈ branches C.node ↔ ∃ w ∈ C.nodePairs, y ∈ w := by
  constructor
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨_, ⟨k, rfl⟩, Sym2.mem_mk_left ..⟩
    · exact ⟨_, ⟨k, rfl⟩, Sym2.mem_mk_right ..⟩
  · rintro ⟨_, ⟨k, rfl⟩, hy⟩
    exact (Sym2.mem_iff.1 hy).imp (fun h => ⟨k, h.symm⟩) fun h => ⟨k, h.symm⟩

namespace IsAssembly

/-- The curves of the vertices are disjoint. -/
theorem curve_injective (hA : IsAssembly Γ m C f i j) {v v' : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v)
    (hv' : ¬ IsPoint Γ m v') {x : (C v).carrier} {x' : (C v').carrier} (h : i v x = i v' x') :
    (⟨v, x⟩ : Σ v, (C v).carrier) = ⟨v', x'⟩ := by
  have h1 := Sum.inl_injective
    (hA.bijective.1 (a₁ := .inl ⟨⟨v, hv⟩, x⟩) (a₂ := .inl ⟨⟨v', hv'⟩, x'⟩) h)
  cases h1
  rfl

/-- The covers are disjoint. -/
theorem cover_injective (hA : IsAssembly Γ m C f i j) {k k' : Fin e} {z z' : OnePoint ℂ}
    (h : j k z = j k' z') : k = k' ∧ z = z' :=
  Prod.mk.inj (Sum.inr_injective (hA.bijective.1 (a₁ := .inr (k, z)) (a₂ := .inr (k', z')) h))

/-- The covers are disjoint from the curves of the vertices. -/
theorem curve_ne_cover (hA : IsAssembly Γ m C f i j) {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v)
    (x : (C v).carrier) (k : Fin e) (z : OnePoint ℂ) : i v x ≠ j k z := fun h =>
  Sum.inl_ne_inr (hA.bijective.1 (a₁ := .inl ⟨⟨v, hv⟩, x⟩) (a₂ := .inr (k, z)) h)

/-- **The branches on the curve of a vertex** are those of its nodes, and the marked points at which
covers end. -/
theorem mem_branches_curve (hA : IsAssembly Γ m C f i j) {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v)
    {x : (C v).carrier} : i v x ∈ branches f.curve.node ↔
      x ∈ branches (C v).node ∪ (C v).mark '' endMarks Γ m v (N v) := by
  rw [mem_branches_iff]
  constructor
  · rintro ⟨w, hw, hx⟩
    obtain ⟨v', hv', w', hw', rfl⟩ | ⟨v', x', s, hv', hs, rfl⟩ | ⟨s, t, -, -, -, rfl⟩ :=
      (hA.mem_nodePairs w).1 hw
    · obtain ⟨x', hx', h⟩ := Sym2.mem_map.1 hx
      cases hA.curve_injective hv' hv h
      exact .inl ((mem_branches_iff (C := toNodalCurve (C v))).2 ⟨w', hw', hx'⟩)
    · obtain h | h := Sym2.mem_iff.1 hx
      · cases hA.curve_injective hv hv' h
        exact .inr ⟨x', mem_endMarks.2 ⟨s, hs⟩, rfl⟩
      · exact (hA.curve_ne_cover hv x _ _ h).elim
    · obtain h | h := Sym2.mem_iff.1 hx <;> exact (hA.curve_ne_cover hv x _ _ h).elim
  · rintro (hx | ⟨x, hx, rfl⟩)
    · obtain ⟨w, hw, hx⟩ := (mem_branches_iff (C := toNodalCurve (C v))).1 hx
      exact ⟨_, (hA.mem_nodePairs _).2 (.inl ⟨v, hv, w, hw, rfl⟩), Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩
    · obtain ⟨s, hs⟩ := mem_endMarks.1 hx
      exact ⟨_, (hA.mem_nodePairs _).2 (.inr (.inl ⟨v, x, s, hv, hs, rfl⟩)), Sym2.mem_mk_left ..⟩

/-- The branches on the covers are ends. -/
theorem exists_eq_endPoint (hA : IsAssembly Γ m C f i j) {k : Fin e} {z : OnePoint ℂ}
    (hz : j k z ∈ branches f.curve.node) : ∃ s, z = endPoint s := by
  obtain ⟨w, hw, hx⟩ := mem_branches_iff.1 hz
  obtain ⟨v', hv', w', hw', rfl⟩ | ⟨v', x', s, hv', hs, rfl⟩ | ⟨s, t, -, -, -, rfl⟩ :=
    (hA.mem_nodePairs w).1 hw
  · obtain ⟨x', -, h⟩ := Sym2.mem_map.1 hx
    exact (hA.curve_ne_cover hv' x' k z h).elim
  · obtain h | h := Sym2.mem_iff.1 hx
    · exact (hA.curve_ne_cover hv' _ _ _ h.symm).elim
    · exact ⟨s.2, (hA.cover_injective h).2⟩
  · obtain h | h := Sym2.mem_iff.1 hx
    · exact ⟨s.2, (hA.cover_injective h).2⟩
    · exact ⟨t.2, (hA.cover_injective h).2⟩

/-- An end of a cover is a branch if it lies on a curve, or meets another cover. -/
theorem mem_branches_cover (hA : IsAssembly Γ m C f i j) {s : Fin e × Bool} :
    j s.1 (endPoint s.2) ∈ branches f.curve.node ↔ ¬ IsPoint Γ m (slotVertex Γ m (.inl s)) ∨
      ∃ t, s ≠ t ∧ slotVertex Γ m (.inl s) = slotVertex Γ m (.inl t) := by
  have hend {s t : Fin e × Bool} (h : j s.1 (endPoint s.2) = j t.1 (endPoint t.2)) : s = t := by
    obtain ⟨h1, h2⟩ := hA.cover_injective h
    refine Prod.ext h1 ?_
    cases hs : s.2 <;> cases ht : t.2 <;> simp_all [endPoint]
  constructor
  · intro hz
    obtain ⟨w, hw, hx⟩ := mem_branches_iff.1 hz
    obtain ⟨v', hv', w', hw', rfl⟩ | ⟨v', x', t, hv', ht, rfl⟩ | ⟨t, t', h1, h2, -, rfl⟩ :=
      (hA.mem_nodePairs w).1 hw
    · obtain ⟨x', -, h⟩ := Sym2.mem_map.1 hx
      exact (hA.curve_ne_cover hv' x' _ _ h).elim
    · obtain h | h := Sym2.mem_iff.1 hx
      · exact (hA.curve_ne_cover hv' _ _ _ h.symm).elim
      · rw [hend h, slotVertex_of_getElem? ht]
        exact .inl hv'
    · obtain h | h := Sym2.mem_iff.1 hx
      · exact .inr ⟨t', hend h ▸ h1, hend h ▸ h2⟩
      · exact .inr ⟨t, hend h ▸ h1.symm, hend h ▸ h2.symm⟩
  · intro h
    by_cases hs : IsPoint Γ m (slotVertex Γ m (.inl s))
    · obtain ⟨t, h1, h2⟩ := h.resolve_left (not_not.2 hs)
      exact mem_branches_iff.2 ⟨_, (hA.mem_nodePairs _).2 (.inr (.inr ⟨s, t, h1, h2, hs, rfl⟩)),
        Sym2.mem_mk_left ..⟩
    · obtain ⟨x, hx, hsx⟩ := exists_getElem?_slots (Γ := Γ) (m := m) (.inl s)
      rw [hA.length_slots _ hs] at hx
      exact mem_branches_iff.2 ⟨_, (hA.mem_nodePairs _).2
        (.inr (.inl ⟨_, ⟨x, hx⟩, s, hs, hsx, rfl⟩)), Sym2.mem_mk_right ..⟩

end IsAssembly

end GromovWitten.FixedMaps
