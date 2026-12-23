/-
The sides along an edge of a foam, and the oriented sums of facets that colourings cut out.
-/
import Canon.LinkPoly.FoamEvaluation.Colouring

/-!
# Edges of a closed foam

Along an edge of a closed foam lie two opposite sides, or three sides of which one, the thick one,
runs against the two others. A weight on the triangles is a cycle when it is the same across every
regular edge and adds up along every binding, and a unit cycle when moreover its values are `-1`,
`0` and `1`. The indicator of a pigment and the difference of two such indicators are unit cycles;
they are the monochrome and bichrome surfaces with their orientations.

* `GlFoam.Foam.sidesAlong_of_binding`: the three sides along a binding.
* `GlFoam.Foam.IsCycleWeight`, `GlFoam.Foam.IsUnitCycle`.
* `GlFoam.Colouring.isUnitCycle_indicator`, `GlFoam.Colouring.isUnitCycle_sub`.
-/

namespace GlFoam

open Triangulation

variable {α : Type} [DecidableEq α]

namespace Foam

variable (F : Foam α)

/-- A side of a triangle of a foam. -/
abbrev Side : Type := Fin F.numTriangles × Fin 3

variable {F}

/-- The ends of a side differ. -/
theorem tail_ne_head (s : F.Side) : tail F.vertex s ≠ head F.vertex s := fun h => by
  have := F.vertex_injective s.1 h
  omega

/-- Sides along one edge have the same ends, in one of the two orders. -/
theorem ends_of_edge_eq {s s' : F.Side} (h : edge F.vertex s' = edge F.vertex s) :
    (tail F.vertex s' = tail F.vertex s ∧ head F.vertex s' = head F.vertex s) ∨
      (tail F.vertex s' = head F.vertex s ∧ head F.vertex s' = tail F.vertex s) :=
  Sym2.eq_iff.1 h

/-- A triangle has one side along an edge. -/
theorem eq_of_edge_eq {s s' : F.Side} (ht : s'.1 = s.1) (h : edge F.vertex s' = edge F.vertex s) :
    s' = s := by
  obtain ⟨t, k⟩ := s
  obtain ⟨t', k'⟩ := s'
  obtain rfl : t' = t := ht
  rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · obtain rfl : k' = k := F.vertex_injective t' h1
    rfl
  · have e1 := F.vertex_injective t' h1
    have e2 := F.vertex_injective t' h2
    dsimp only at e1 e2
    exfalso
    omega

/-- A side belongs to its own edge. -/
theorem mem_sidesAlong_self (s : F.Side) : s ∈ sidesAlong F.vertex s := by
  simp [sidesAlong]

/-- Membership in the sides along an edge. -/
theorem mem_sidesAlong {s s' : F.Side} :
    s' ∈ sidesAlong F.vertex s ↔ edge F.vertex s' = edge F.vertex s := by
  simp [sidesAlong]

/-- Sides along one edge see the same sides along it. -/
theorem sidesAlong_congr {s s' : F.Side} (h : edge F.vertex s' = edge F.vertex s) :
    sidesAlong F.vertex s' = sidesAlong F.vertex s := by
  simp [sidesAlong, h]

/-- In a closed foam an edge is regular or part of a binding. -/
theorem IsClosed.regular_or_binding (hF : F.IsClosed) (s : F.Side) :
    Triangulation.IsRegular F.vertex s ∨ IsBinding F.vertex s := by
  have h1 : 0 < (sidesAlong F.vertex s).card := Finset.card_pos.2 ⟨s, mem_sidesAlong_self s⟩
  have h2 := hF s
  have h3 := F.sides_le s
  unfold IsBoundary at h2
  unfold Triangulation.IsRegular IsBinding
  omega

/-- A regular edge has one further side, running backwards. -/
theorem exists_opposite {s : F.Side} (h : Triangulation.IsRegular F.vertex s) :
    ∃ s', s' ≠ s ∧ tail F.vertex s' = head F.vertex s ∧ head F.vertex s' = tail F.vertex s ∧
      sidesAlong F.vertex s = {s, s'} := by
  classical
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h
  have key : ∀ s', s' ≠ s → sidesAlong F.vertex s = {s, s'} → ∃ s'', s'' ≠ s ∧
      tail F.vertex s'' = head F.vertex s ∧ head F.vertex s'' = tail F.vertex s ∧
        sidesAlong F.vertex s = {s, s''} := by
    intro s' hne heq
    have hedge : edge F.vertex s' = edge F.vertex s :=
      mem_sidesAlong.1 (by rw [heq]; simp)
    have ht := F.regular_opposite s s' hne.symm hedge h
    refine ⟨s', hne, ht, ?_, heq⟩
    rcases ends_of_edge_eq hedge with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd (h1.symm.trans ht) (tail_ne_head s)
    · exact h2
  have hs : s ∈ ({a, b} : Finset F.Side) := he ▸ mem_sidesAlong_self s
  rcases Finset.mem_insert.1 hs with rfl | hs
  · exact key b hab.symm he
  · rw [Finset.mem_singleton] at hs
    subst hs
    exact key a hab (he.trans (Finset.pair_comm a s))

/-- The next side along a binding lies along the same edge. -/
theorem edge_prev {s : F.Side} (h : IsBinding F.vertex s) :
    edge F.vertex (F.prev s) = edge F.vertex s :=
  (F.prev_of_binding s h).1

/-- The next side along a binding is along a binding. -/
theorem isBinding_prev {s : F.Side} (h : IsBinding F.vertex s) :
    IsBinding F.vertex (F.prev s) := by
  unfold IsBinding at *
  rwa [sidesAlong_congr (edge_prev h)]

/-- The three sides along a binding. -/
theorem sidesAlong_of_binding {s : F.Side} (h : IsBinding F.vertex s) :
    F.prev s ≠ s ∧ F.prev (F.prev s) ≠ s ∧ F.prev (F.prev s) ≠ F.prev s ∧
      sidesAlong F.vertex s = {s, F.prev s, F.prev (F.prev s)} := by
  classical
  obtain ⟨he, hne, h3⟩ := F.prev_of_binding s h
  have h' := isBinding_prev h
  obtain ⟨he', hne', -⟩ := F.prev_of_binding _ h'
  have h13 : F.prev (F.prev s) ≠ s := fun e => by
    rw [e] at h3
    exact hne h3
  refine ⟨hne, h13, hne', (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_sidesAlong_self _
    · exact mem_sidesAlong.2 he
    · exact mem_sidesAlong.2 (he'.trans he)
  · unfold IsBinding at h
    rw [Finset.card_insert_of_notMem (by simp [hne.symm, h13.symm]),
      Finset.card_insert_of_notMem (by simp [hne'.symm]), Finset.card_singleton, h]

/-- The thin sides along a binding run against the thick one. -/
theorem ends_of_thick {s : F.Side} (h : IsThick F.vertex F.prev s) :
    tail F.vertex (F.prev s) = head F.vertex s ∧ head F.vertex (F.prev s) = tail F.vertex s ∧
      tail F.vertex (F.prev (F.prev s)) = head F.vertex s ∧
        head F.vertex (F.prev (F.prev s)) = tail F.vertex s := by
  obtain ⟨hb, h1, h2⟩ := h
  have e1 := edge_prev hb
  have e2 := (edge_prev (isBinding_prev hb)).trans e1
  rcases ends_of_edge_eq e1 with ⟨a1, _⟩ | ⟨a1, b1⟩
  · exact absurd a1 h1
  rcases ends_of_edge_eq e2 with ⟨a2, _⟩ | ⟨a2, b2⟩
  · exact absurd a2 h2
  exact ⟨a1, b1, a2, b2⟩

/-- The side after a thick one is thin. -/
theorem not_isThick_prev {s : F.Side} (h : IsThick F.vertex F.prev s) :
    ¬ IsThick F.vertex F.prev (F.prev s) := fun h' =>
  h'.2.1 ((ends_of_thick h).2.2.1.trans (ends_of_thick h).1.symm)

/-- The side before a thick one is thin. -/
theorem not_isThick_prev_prev {s : F.Side} (h : IsThick F.vertex F.prev s) :
    ¬ IsThick F.vertex F.prev (F.prev (F.prev s)) := fun h' => by
  refine h'.2.2 ?_
  rw [(F.prev_of_binding s h.1).2.2]
  exact (ends_of_thick h).1.trans (ends_of_thick h).2.2.1.symm

/-- Along every binding there is exactly one thick side. -/
theorem existsUnique_thick {s : F.Side} (h : IsBinding F.vertex s) :
    ∃! d, IsThick F.vertex F.prev d ∧ edge F.vertex d = edge F.vertex s := by
  obtain ⟨d, hd, he⟩ : ∃ d, IsThick F.vertex F.prev d ∧ edge F.vertex d = edge F.vertex s := by
    rcases F.exists_thick s h with hd | hd | hd
    · exact ⟨_, hd, rfl⟩
    · exact ⟨_, hd, edge_prev h⟩
    · exact ⟨_, hd, (edge_prev (isBinding_prev h)).trans (edge_prev h)⟩
  refine ⟨d, ⟨hd, he⟩, fun x hx => ?_⟩
  have hm : x ∈ sidesAlong F.vertex d := mem_sidesAlong.2 (hx.2.trans he.symm)
  rw [(sidesAlong_of_binding hd.1).2.2.2] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · rfl
  · exact absurd hx.1 (not_isThick_prev hd)
  · exact absurd hx.1 (not_isThick_prev_prev hd)

/-- The facets on the two sides of a regular edge are one. -/
theorem facet_eq_of_regular {s s' : F.Side} (h : Triangulation.IsRegular F.vertex s)
    (he : edge F.vertex s' = edge F.vertex s) : F.facet s'.1 = F.facet s.1 := by
  by_cases ht : s.1 = s'.1
  · rw [ht]
  · exact (Quot.sound (r := RegularAdj F.vertex) ⟨ht, s.2, s'.2, he.symm, h⟩).symm

variable (F)

/-- A weight on the triangles that is the same across regular edges and adds up along bindings. -/
structure IsCycleWeight (w : Fin F.numTriangles → ℤ) : Prop where
  regular : ∀ s s' : F.Side, Triangulation.IsRegular F.vertex s → edge F.vertex s' = edge F.vertex s →
    w s'.1 = w s.1
  binding : ∀ s : F.Side, IsThick F.vertex F.prev s →
    w s.1 = w (F.prev s).1 + w (F.prev (F.prev s)).1

/-- A cycle with the values `-1`, `0` and `1`: an oriented closed surface made of facets. -/
structure IsUnitCycle (w : Fin F.numTriangles → ℤ) : Prop extends IsCycleWeight F w where
  bound : ∀ t, w t = -1 ∨ w t = 0 ∨ w t = 1

end Foam

namespace Colouring

variable {N : ℕ} {F : Foam α} (c : Colouring N F)

/-- The triangle of a thick side carries the pigments of the two thin ones. -/
theorem mem_pigments_thick {s : F.Side} (h : IsThick F.vertex F.prev s) (i : Fin N) :
    i ∈ c.pigments s.1 ↔
      i ∈ c.pigments (F.prev s).1 ∨ i ∈ c.pigments (F.prev (F.prev s)).1 := by
  unfold pigments
  rw [← c.2.2 s h, Finset.mem_union]

/-- The thin facets at a binding share no pigment. -/
theorem disjoint_pigments_thin {s : F.Side} (h : IsThick F.vertex F.prev s) :
    Disjoint (c.pigments (F.prev s).1) (c.pigments (F.prev (F.prev s)).1) := by
  rw [← Finset.card_union_eq_card_add_card]
  unfold pigments
  rw [c.2.2 s h, c.2.1, c.2.1, c.2.1]
  exact F.flow s h

/-- The pigments agree across a regular edge. -/
theorem pigments_eq_of_regular {s s' : F.Side} (h : Triangulation.IsRegular F.vertex s)
    (he : edge F.vertex s' = edge F.vertex s) : c.pigments s'.1 = c.pigments s.1 := by
  unfold pigments
  rw [Foam.facet_eq_of_regular h he]

/-- The indicator of a pigment. -/
def indicator (i : Fin N) (t : Fin F.numTriangles) : ℤ :=
  if i ∈ c.pigments t then 1 else 0

/-- The indicator of a pigment is a unit cycle. -/
theorem isUnitCycle_indicator (i : Fin N) : F.IsUnitCycle (c.indicator i) where
  regular s s' h he := by
    unfold indicator
    rw [c.pigments_eq_of_regular h he]
  binding s h := by
    have h1 := c.mem_pigments_thick h i
    have h2 : i ∈ c.pigments (F.prev s).1 → i ∉ c.pigments (F.prev (F.prev s)).1 :=
      fun ha => Finset.disjoint_left.1 (c.disjoint_pigments_thin h) ha
    unfold indicator
    split_ifs <;> simp_all
  bound t := by
    unfold indicator
    split_ifs <;> simp

/-- The difference of the indicators of two pigments is a unit cycle. -/
theorem isUnitCycle_sub (i j : Fin N) :
    F.IsUnitCycle fun t => c.indicator i t - c.indicator j t where
  regular s s' h he := by
    rw [(c.isUnitCycle_indicator i).regular s s' h he, (c.isUnitCycle_indicator j).regular s s' h he]
  binding s h := by
    rw [(c.isUnitCycle_indicator i).binding s h, (c.isUnitCycle_indicator j).binding s h]
    omega
  bound t := by
    unfold indicator
    split_ifs <;> simp

end Colouring

end GlFoam
