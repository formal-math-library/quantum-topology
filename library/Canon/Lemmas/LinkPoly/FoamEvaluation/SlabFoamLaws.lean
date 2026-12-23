/-
The laws of a foam for two stacked slab foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoam

/-!
# The triangulation of two stacked slab foams

Two slab foams with a web in common are squeezed into the two halves of the slab.  Over each
segment of this web each of the two has one side in the middle plane, and these run against each
other.  Every other edge has its sides in one of the two, as for foams that lie in space.

* `GlFoam.SlabFoam.stackVertex`, `GlFoam.SlabFoam.stackNext`, `GlFoam.SlabFoam.stackLabel`: the
  data of the stack.
* `GlFoam.SlabFoam.stackSide_spec`: the sides along an edge of the stack.
* `GlFoam.SlabFoam.stackVertex_injective` and the following: the laws of a foam.
-/

namespace GlFoam

open Triangulation

namespace SlabFoam

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : SlabFoam Γ₀ Γ₁) (G : SlabFoam Γ₁ Γ₂)

/-- The triangles of two stacked slab foams: those of the lower one first. -/
noncomputable def stackVertex :
    Fin (F.numTriangles + G.numTriangles) → Fin 3 → (ℝ × ℝ) × ℝ :=
  Fin.append (fun t k => lowerHalf (F.vertex t k)) fun t k => upperHalf (G.vertex t k)

/-- The cyclic orders of two stacked slab foams: each keeps its own. -/
noncomputable def stackNext (s : Fin (F.numTriangles + G.numTriangles) × Fin 3) :
    Fin (F.numTriangles + G.numTriangles) × Fin 3 :=
  Fin.addCases
    (fun t => (Fin.castAdd G.numTriangles (F.prev (t, s.2)).1, (F.prev (t, s.2)).2))
    (fun t => (Fin.natAdd F.numTriangles (G.prev (t, s.2)).1, (G.prev (t, s.2)).2)) s.1

/-- The thickness of a triangle of two stacked slab foams. -/
noncomputable def stackLabel : Fin (F.numTriangles + G.numTriangles) → ℕ :=
  Fin.append (fun t => F.thickness (F.toFoam.facet t)) fun t => G.thickness (G.toFoam.facet t)

/-- A side of the lower foam as a side of the stack. -/
abbrev lowerSide (s : Fin F.numTriangles × Fin 3) :
    Fin (F.numTriangles + G.numTriangles) × Fin 3 :=
  (Fin.castAdd G.numTriangles s.1, s.2)

/-- A side of the upper foam as a side of the stack. -/
abbrev upperSide (s : Fin G.numTriangles × Fin 3) :
    Fin (F.numTriangles + G.numTriangles) × Fin 3 :=
  (Fin.natAdd F.numTriangles s.1, s.2)

/-- Every side of the stack comes from one of the two foams. -/
theorem stackSide_cases (s : Fin (F.numTriangles + G.numTriangles) × Fin 3) :
    (∃ u, s = F.lowerSide G u) ∨ ∃ u, s = F.upperSide G u := by
  obtain ⟨t, k⟩ := s
  induction t using Fin.addCases with
  | left t => exact Or.inl ⟨(t, k), rfl⟩
  | right t => exact Or.inr ⟨(t, k), rfl⟩

/-- The first end of a side of the lower foam in the stack. -/
theorem tail_lowerSide (u : Fin F.numTriangles × Fin 3) :
    tail (F.stackVertex G) (F.lowerSide G u) = lowerHalf (tail F.vertex u) := by
  simp [tail, stackVertex]

/-- The second end of a side of the lower foam in the stack. -/
theorem head_lowerSide (u : Fin F.numTriangles × Fin 3) :
    head (F.stackVertex G) (F.lowerSide G u) = lowerHalf (head F.vertex u) := by
  simp [head, stackVertex]

/-- The first end of a side of the upper foam in the stack. -/
theorem tail_upperSide (u : Fin G.numTriangles × Fin 3) :
    tail (F.stackVertex G) (F.upperSide G u) = upperHalf (tail G.vertex u) := by
  simp [tail, stackVertex]

/-- The second end of a side of the upper foam in the stack. -/
theorem head_upperSide (u : Fin G.numTriangles × Fin 3) :
    head (F.stackVertex G) (F.upperSide G u) = upperHalf (head G.vertex u) := by
  simp [head, stackVertex]

/-- The edge of a side of the lower foam in the stack. -/
theorem edge_lowerSide (u : Fin F.numTriangles × Fin 3) :
    edge (F.stackVertex G) (F.lowerSide G u) = (edge F.vertex u).map lowerHalf := by
  simp [edge, tail_lowerSide, head_lowerSide]

/-- The edge of a side of the upper foam in the stack. -/
theorem edge_upperSide (u : Fin G.numTriangles × Fin 3) :
    edge (F.stackVertex G) (F.upperSide G u) = (edge G.vertex u).map upperHalf := by
  simp [edge, tail_upperSide, head_upperSide]

/-- The cyclic order at a side of the lower foam. -/
theorem stackNext_lowerSide (u : Fin F.numTriangles × Fin 3) :
    F.stackNext G (F.lowerSide G u) = F.lowerSide G (F.prev u) := by
  simp [stackNext]

/-- The cyclic order at a side of the upper foam. -/
theorem stackNext_upperSide (u : Fin G.numTriangles × Fin 3) :
    F.stackNext G (F.upperSide G u) = F.upperSide G (G.prev u) := by
  simp [stackNext]

/-- A lower and an upper side along one edge of the stack lie over one segment of the middle
web. -/
theorem exists_segment_of_edge_eq {top : Fin Γ₁.numEdges → Fin F.numTriangles × Fin 3}
    {bot : Fin Γ₁.numEdges → Fin G.numTriangles × Fin 3}
    (htop : ∀ e, tail F.vertex (top e) = (Γ₁.tail e, 1) ∧ head F.vertex (top e) = (Γ₁.head e, 1) ∧
      F.thickness (F.toFoam.facet (top e).1) = Γ₁.thickness e)
    (hbot : ∀ e, tail G.vertex (bot e) = (Γ₁.head e, 0) ∧ head G.vertex (bot e) = (Γ₁.tail e, 0) ∧
      G.thickness (G.toFoam.facet (bot e).1) = Γ₁.thickness e)
    (htop' : ∀ s, (tail F.vertex s).2 = 1 → (head F.vertex s).2 = 1 → ∃ e, s = top e)
    (hbot' : ∀ s, (tail G.vertex s).2 = 0 → (head G.vertex s).2 = 0 → ∃ e, s = bot e)
    {u : Fin F.numTriangles × Fin 3} {w : Fin G.numTriangles × Fin 3}
    (h : edge (F.stackVertex G) (F.lowerSide G u) = edge (F.stackVertex G) (F.upperSide G w)) :
    ∃ e, u = top e ∧ w = bot e := by
  have mF : ∀ x, (tail F.vertex x).2 ∈ Set.Icc (0 : ℝ) 1 ∧
      (head F.vertex x).2 ∈ Set.Icc (0 : ℝ) 1 :=
    fun x => ⟨F.height_mem _ _, F.height_mem _ _⟩
  have mG : ∀ x, (tail G.vertex x).2 ∈ Set.Icc (0 : ℝ) 1 ∧
      (head G.vertex x).2 ∈ Set.Icc (0 : ℝ) 1 :=
    fun x => ⟨G.height_mem _ _, G.height_mem _ _⟩
  simp only [edge, tail_lowerSide, head_lowerSide, tail_upperSide, head_upperSide,
    Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨a1, b1, c1⟩ := FoamBetween.heights_of_lowerHalf_eq (mF u).1 (mG w).1 h1
    obtain ⟨a2, b2, c2⟩ := FoamBetween.heights_of_lowerHalf_eq (mF u).2 (mG w).2 h2
    obtain ⟨e, rfl⟩ := htop' u a1 a2
    obtain ⟨e', rfl⟩ := hbot' w b1 b2
    rw [(htop e).1, (hbot e').1] at c1
    rw [(htop e).2.1, (hbot e').2.1] at c2
    exact ⟨e, rfl, congrArg bot (Γ₁.eq_of_ends (Sym2.eq_iff.2 (Or.inr ⟨c1, c2⟩))).symm⟩
  · obtain ⟨a1, b2, c1⟩ := FoamBetween.heights_of_lowerHalf_eq (mF u).1 (mG w).2 h1
    obtain ⟨a2, b1, c2⟩ := FoamBetween.heights_of_lowerHalf_eq (mF u).2 (mG w).1 h2
    obtain ⟨e, rfl⟩ := htop' u a1 a2
    obtain ⟨e', rfl⟩ := hbot' w b1 b2
    rw [(htop e).1, (hbot e').2.1] at c1
    rw [(htop e).2.1, (hbot e').1] at c2
    exact ⟨e, rfl, congrArg bot (Γ₁.eq_of_ends (Sym2.eq_iff.2 (Or.inl ⟨c1, c2⟩))).symm⟩

/-- Off the middle plane the sides along an edge of the lower foam are those of the lower
foam. -/
theorem sidesAlong_lowerSide {u : Fin F.numTriangles × Fin 3}
    (hu : ¬((tail F.vertex u).2 = 1 ∧ (head F.vertex u).2 = 1)) :
    sidesAlong (F.stackVertex G) (F.lowerSide G u) =
      (sidesAlong F.vertex u).image (F.lowerSide G) := by
  obtain ⟨top, htop, htop', -⟩ := F.exists_topSide
  obtain ⟨bot, hbot, hbot', -⟩ := G.exists_bottomSide
  ext s
  simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    rcases F.stackSide_cases G s with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [edge_lowerSide, edge_lowerSide] at h
      exact ⟨w, Sym2.map.injective lowerHalf_injective h, rfl⟩
    · obtain ⟨e, rfl, -⟩ := F.exists_segment_of_edge_eq G htop hbot htop' hbot' h.symm
      exact absurd ⟨by rw [(htop e).1], by rw [(htop e).2.1]⟩ hu
  · rintro ⟨w, hw, rfl⟩
    rw [edge_lowerSide, edge_lowerSide, hw]

/-- Off the middle plane the sides along an edge of the upper foam are those of the upper
foam. -/
theorem sidesAlong_upperSide {u : Fin G.numTriangles × Fin 3}
    (hu : ¬((tail G.vertex u).2 = 0 ∧ (head G.vertex u).2 = 0)) :
    sidesAlong (F.stackVertex G) (F.upperSide G u) =
      (sidesAlong G.vertex u).image (F.upperSide G) := by
  obtain ⟨top, htop, htop', -⟩ := F.exists_topSide
  obtain ⟨bot, hbot, hbot', -⟩ := G.exists_bottomSide
  ext s
  simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    rcases F.stackSide_cases G s with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨e, -, rfl⟩ := F.exists_segment_of_edge_eq G htop hbot htop' hbot' h
      exact absurd ⟨by rw [(hbot e).1], by rw [(hbot e).2.1]⟩ hu
    · rw [edge_upperSide, edge_upperSide] at h
      exact ⟨w, Sym2.map.injective upperHalf_injective h, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    rw [edge_upperSide, edge_upperSide, hw]

/-- In the middle plane a segment has one side in each foam, and they run against each other. -/
theorem sidesAlong_middle {top : Fin Γ₁.numEdges → Fin F.numTriangles × Fin 3}
    {bot : Fin Γ₁.numEdges → Fin G.numTriangles × Fin 3}
    (htop : ∀ e, tail F.vertex (top e) = (Γ₁.tail e, 1) ∧ head F.vertex (top e) = (Γ₁.head e, 1) ∧
      F.thickness (F.toFoam.facet (top e).1) = Γ₁.thickness e)
    (hbot : ∀ e, tail G.vertex (bot e) = (Γ₁.head e, 0) ∧ head G.vertex (bot e) = (Γ₁.tail e, 0) ∧
      G.thickness (G.toFoam.facet (bot e).1) = Γ₁.thickness e)
    (htop' : ∀ s, (tail F.vertex s).2 = 1 → (head F.vertex s).2 = 1 → ∃ e, s = top e)
    (hbot' : ∀ s, (tail G.vertex s).2 = 0 → (head G.vertex s).2 = 0 → ∃ e, s = bot e)
    (e : Fin Γ₁.numEdges) :
    sidesAlong (F.stackVertex G) (F.lowerSide G (top e)) =
        {F.lowerSide G (top e), F.upperSide G (bot e)} ∧
      sidesAlong (F.stackVertex G) (F.upperSide G (bot e)) =
        {F.lowerSide G (top e), F.upperSide G (bot e)} ∧
      tail (F.stackVertex G) (F.upperSide G (bot e)) =
        head (F.stackVertex G) (F.lowerSide G (top e)) ∧
      head (F.stackVertex G) (F.upperSide G (bot e)) =
        tail (F.stackVertex G) (F.lowerSide G (top e)) := by
  have e1 : tail (F.stackVertex G) (F.upperSide G (bot e)) =
      head (F.stackVertex G) (F.lowerSide G (top e)) := by
    rw [tail_upperSide, head_lowerSide, (hbot e).1, (htop e).2.1]
    simp [lowerHalf, upperHalf]
  have e2 : head (F.stackVertex G) (F.upperSide G (bot e)) =
      tail (F.stackVertex G) (F.lowerSide G (top e)) := by
    rw [head_upperSide, tail_lowerSide, (hbot e).2.1, (htop e).1]
    simp [lowerHalf, upperHalf]
  have hedge : edge (F.stackVertex G) (F.upperSide G (bot e)) =
      edge (F.stackVertex G) (F.lowerSide G (top e)) := by
    simp [edge, e1, e2, Sym2.eq_swap]
  have main : sidesAlong (F.stackVertex G) (F.lowerSide G (top e)) =
      {F.lowerSide G (top e), F.upperSide G (bot e)} := by
    ext s
    simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun h => ?_, ?_⟩
    · rcases F.stackSide_cases G s with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · obtain ⟨e', hw, hb⟩ :=
          F.exists_segment_of_edge_eq G htop hbot htop' hbot' (h.trans hedge.symm)
        have he : e = e' := Γ₁.eq_of_ends (by
          have h1 := congrArg (fun x => tail G.vertex x) hb
          have h2 := congrArg (fun x => head G.vertex x) hb
          simp only [(hbot e).1, (hbot e').1, (hbot e).2.1, (hbot e').2.1, Prod.mk.injEq] at h1 h2
          rw [h1.1, h2.1])
        exact Or.inl (by rw [hw, he])
      · obtain ⟨e', ht, hw⟩ := F.exists_segment_of_edge_eq G htop hbot htop' hbot' h.symm
        have he : e = e' := Γ₁.eq_of_ends (by
          have h1 := congrArg (fun x => tail F.vertex x) ht
          have h2 := congrArg (fun x => head F.vertex x) ht
          simp only [(htop e).1, (htop e').1, (htop e).2.1, (htop e').2.1, Prod.mk.injEq] at h1 h2
          rw [h1.1, h2.1])
        exact Or.inr (by rw [hw, he])
    · rintro (rfl | rfl)
      exacts [rfl, hedge]
  refine ⟨main, ?_, e1, e2⟩
  rw [← main]
  simp [sidesAlong, hedge]

/-- The two kinds of sides of the stack: off the middle plane the sides along the edge are
those of one of the foams; in it they are two opposite sides over a segment. -/
theorem stackSide_spec (s : Fin (F.numTriangles + G.numTriangles) × Fin 3) :
    (∃ u, s = F.lowerSide G u ∧
      sidesAlong (F.stackVertex G) s = (sidesAlong F.vertex u).image (F.lowerSide G)) ∨
    (∃ u, s = F.upperSide G u ∧
      sidesAlong (F.stackVertex G) s = (sidesAlong G.vertex u).image (F.upperSide G)) ∨
    ∃ u w, (s = F.lowerSide G u ∨ s = F.upperSide G w) ∧ IsBoundary F.vertex u ∧
      IsBoundary G.vertex w ∧
      sidesAlong (F.stackVertex G) s = {F.lowerSide G u, F.upperSide G w} ∧
      tail (F.stackVertex G) (F.upperSide G w) = head (F.stackVertex G) (F.lowerSide G u) ∧
      head (F.stackVertex G) (F.upperSide G w) = tail (F.stackVertex G) (F.lowerSide G u) ∧
      ∃ e, F.thickness (F.toFoam.facet u.1) = Γ₁.thickness e ∧
        G.thickness (G.toFoam.facet w.1) = Γ₁.thickness e := by
  obtain ⟨top, htop, htop', -⟩ := F.exists_topSide
  obtain ⟨bot, hbot, hbot', -⟩ := G.exists_bottomSide
  have hbF : ∀ e, IsBoundary F.vertex (top e) := fun e => by
    unfold IsBoundary
    rw [Finset.card_eq_one]
    refine ⟨top e, Finset.eq_singleton_iff_unique_mem.2 ⟨by simp [sidesAlong], fun x hx => ?_⟩⟩
    have hx' : edge F.vertex x = edge F.vertex (top e) := by simpa [sidesAlong] using hx
    have hx'' : (tail F.vertex x).2 = 1 ∧ (head F.vertex x).2 = 1 := by
      rcases Sym2.eq_iff.1 hx' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [h1, h2, (htop e).1, (htop e).2.1]
    obtain ⟨e', rfl⟩ := htop' x hx''.1 hx''.2
    simp only [edge, (htop e).1, (htop e).2.1, (htop e').1, (htop e').2.1] at hx'
    exact congrArg top (Γ₁.eq_of_ends (Sym2.map.injective (f := fun p : ℝ × ℝ => (p, (1 : ℝ)))
      (fun _ _ h => congrArg Prod.fst h) (by simpa using hx')))
  have hbG : ∀ e, IsBoundary G.vertex (bot e) := fun e => by
    unfold IsBoundary
    rw [Finset.card_eq_one]
    refine ⟨bot e, Finset.eq_singleton_iff_unique_mem.2 ⟨by simp [sidesAlong], fun x hx => ?_⟩⟩
    have hx' : edge G.vertex x = edge G.vertex (bot e) := by simpa [sidesAlong] using hx
    have hx'' : (tail G.vertex x).2 = 0 ∧ (head G.vertex x).2 = 0 := by
      rcases Sym2.eq_iff.1 hx' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [h1, h2, (hbot e).1, (hbot e).2.1]
    obtain ⟨e', rfl⟩ := hbot' x hx''.1 hx''.2
    simp only [edge, (hbot e).1, (hbot e).2.1, (hbot e').1, (hbot e').2.1] at hx'
    exact congrArg bot (Γ₁.eq_of_ends ((Sym2.eq_swap).trans ((Sym2.map.injective
      (f := fun p : ℝ × ℝ => (p, (0 : ℝ))) (fun _ _ h => congrArg Prod.fst h)
      (by simpa using hx')).trans Sym2.eq_swap)))
  rcases F.stackSide_cases G s with ⟨u, rfl⟩ | ⟨w, rfl⟩
  · by_cases hu : (tail F.vertex u).2 = 1 ∧ (head F.vertex u).2 = 1
    · obtain ⟨e, rfl⟩ := htop' u hu.1 hu.2
      obtain ⟨h1, -, h3, h4⟩ := F.sidesAlong_middle G htop hbot htop' hbot' e
      exact Or.inr (Or.inr ⟨top e, bot e, Or.inl rfl, hbF e, hbG e, h1, h3, h4,
        e, (htop e).2.2, (hbot e).2.2⟩)
    · exact Or.inl ⟨u, rfl, F.sidesAlong_lowerSide G hu⟩
  · by_cases hw : (tail G.vertex w).2 = 0 ∧ (head G.vertex w).2 = 0
    · obtain ⟨e, rfl⟩ := hbot' w hw.1 hw.2
      obtain ⟨-, h2, h3, h4⟩ := F.sidesAlong_middle G htop hbot htop' hbot' e
      exact Or.inr (Or.inr ⟨top e, bot e, Or.inr rfl, hbF e, hbG e, h2, h3, h4,
        e, (htop e).2.2, (hbot e).2.2⟩)
    · exact Or.inr (Or.inl ⟨w, rfl, F.sidesAlong_upperSide G hw⟩)

/-- Sides of the lower foam stay different. -/
theorem lowerSide_injective : Function.Injective (F.lowerSide G) := fun u v h => by
  simp only [lowerSide, Prod.mk.injEq] at h
  exact Prod.ext (Fin.castAdd_injective _ _ h.1) h.2

/-- Sides of the upper foam stay different. -/
theorem upperSide_injective : Function.Injective (F.upperSide G) := fun u v h => by
  simp only [upperSide, Prod.mk.injEq] at h
  exact Prod.ext (Fin.natAdd_injective _ _ h.1) h.2

/-- A side of the lower foam is no side of the upper foam. -/
theorem lowerSide_ne_upperSide (u : Fin F.numTriangles × Fin 3)
    (w : Fin G.numTriangles × Fin 3) : F.lowerSide G u ≠ F.upperSide G w := fun h => by
  have := congrArg (fun x : Fin (F.numTriangles + G.numTriangles) × Fin 3 => (x.1 : ℕ)) h
  simp at this
  omega

/-- The sides along an edge of the lower foam are along one edge of the stack: as many of them as
in the foam, or two. -/
theorem card_sidesAlong_lowerSide (u : Fin F.numTriangles × Fin 3) :
    (sidesAlong (F.stackVertex G) (F.lowerSide G u)).card = (sidesAlong F.vertex u).card ∨
      (IsBoundary F.vertex u ∧ Triangulation.IsRegular (F.stackVertex G) (F.lowerSide G u)) := by
  rcases F.stackSide_spec G (F.lowerSide G u) with ⟨v, hv, h⟩ | ⟨v, hv, -⟩ |
    ⟨v, w, hv, hb, -, h, -⟩
  · obtain rfl := F.lowerSide_injective G hv
    exact Or.inl (by rw [h, Finset.card_image_of_injective _ (F.lowerSide_injective G)])
  · exact absurd hv (F.lowerSide_ne_upperSide G u v)
  · obtain rfl := F.lowerSide_injective G (hv.resolve_right (F.lowerSide_ne_upperSide G u w))
    exact Or.inr
      ⟨hb, by rw [Triangulation.IsRegular, h, Finset.card_pair (F.lowerSide_ne_upperSide G _ _)]⟩

/-- The sides along an edge of the upper foam are along one edge of the stack: as many of them as
in the foam, or two. -/
theorem card_sidesAlong_upperSide (w : Fin G.numTriangles × Fin 3) :
    (sidesAlong (F.stackVertex G) (F.upperSide G w)).card = (sidesAlong G.vertex w).card ∨
      (IsBoundary G.vertex w ∧ Triangulation.IsRegular (F.stackVertex G) (F.upperSide G w)) := by
  rcases F.stackSide_spec G (F.upperSide G w) with ⟨v, hv, -⟩ | ⟨v, hv, h⟩ |
    ⟨u, v, hv, -, hb, h, -⟩
  · exact absurd hv.symm (F.lowerSide_ne_upperSide G v w)
  · obtain rfl := F.upperSide_injective G hv
    exact Or.inl (by rw [h, Finset.card_image_of_injective _ (F.upperSide_injective G)])
  · obtain rfl := F.upperSide_injective G
      (hv.resolve_left fun h => F.lowerSide_ne_upperSide G u w h.symm)
    exact Or.inr
      ⟨hb, by rw [Triangulation.IsRegular, h, Finset.card_pair (F.lowerSide_ne_upperSide G _ _)]⟩

/-- A binding of the lower foam is one of the stack, and there are no others there. -/
theorem isBinding_lowerSide (u : Fin F.numTriangles × Fin 3) :
    IsBinding (F.stackVertex G) (F.lowerSide G u) ↔ IsBinding F.vertex u := by
  unfold IsBinding
  rcases F.card_sidesAlong_lowerSide G u with h | ⟨h1, h2⟩
  · rw [h]
  · unfold Triangulation.IsRegular at h2
    unfold IsBoundary at h1
    omega

/-- A binding of the upper foam is one of the stack, and there are no others there. -/
theorem isBinding_upperSide (w : Fin G.numTriangles × Fin 3) :
    IsBinding (F.stackVertex G) (F.upperSide G w) ↔ IsBinding G.vertex w := by
  unfold IsBinding
  rcases F.card_sidesAlong_upperSide G w with h | ⟨h1, h2⟩
  · rw [h]
  · unfold Triangulation.IsRegular at h2
    unfold IsBoundary at h1
    omega

/-- The thick sides of the lower foam stay the thick ones. -/
theorem isThick_lowerSide (u : Fin F.numTriangles × Fin 3) :
    IsThick (F.stackVertex G) (F.stackNext G) (F.lowerSide G u) ↔
      IsThick F.vertex F.prev u := by
  simp only [IsThick, isBinding_lowerSide, stackNext_lowerSide, tail_lowerSide,
    lowerHalf_injective.ne_iff]

/-- The thick sides of the upper foam stay the thick ones. -/
theorem isThick_upperSide (w : Fin G.numTriangles × Fin 3) :
    IsThick (F.stackVertex G) (F.stackNext G) (F.upperSide G w) ↔
      IsThick G.vertex G.prev w := by
  simp only [IsThick, isBinding_upperSide, stackNext_upperSide, tail_upperSide,
    upperHalf_injective.ne_iff]

/-- The thickness of a triangle of the lower foam in the stack. -/
theorem stackLabel_lowerSide (u : Fin F.numTriangles × Fin 3) :
    F.stackLabel G (F.lowerSide G u).1 = F.thickness (F.toFoam.facet u.1) := by
  simp [stackLabel]

/-- The thickness of a triangle of the upper foam in the stack. -/
theorem stackLabel_upperSide (w : Fin G.numTriangles × Fin 3) :
    F.stackLabel G (F.upperSide G w).1 = G.thickness (G.toFoam.facet w.1) := by
  simp [stackLabel]

/-- The three vertices of a triangle of the stack differ. -/
theorem stackVertex_injective (t : Fin (F.numTriangles + G.numTriangles)) :
    Function.Injective (F.stackVertex G t) := by
  induction t using Fin.addCases with
  | left t =>
    simp only [stackVertex, Fin.append_left]
    exact lowerHalf_injective.comp (F.vertex_injective t)
  | right t =>
    simp only [stackVertex, Fin.append_right]
    exact upperHalf_injective.comp (G.vertex_injective t)

/-- Two triangles of the stack do not have the same vertices. -/
theorem stack_triangle_injective :
    Function.Injective fun t => Finset.univ.image (F.stackVertex G t) := by
  have cross : ∀ t u, Finset.univ.image (fun k => lowerHalf (F.vertex t k)) ≠
      Finset.univ.image fun k => upperHalf (G.vertex u k) := by
    intro t u h
    obtain ⟨-, -, -, hflat⟩ := F.exists_topSide
    obtain ⟨k, hk⟩ := hflat t
    have hm : lowerHalf (F.vertex t k) ∈ Finset.univ.image fun k => upperHalf (G.vertex u k) :=
      h ▸ Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hm
    exact hk (FoamBetween.heights_of_lowerHalf_eq (F.height_mem t k) (G.height_mem u l) hl.symm).1
  intro t u h
  induction t using Fin.addCases with
  | left t =>
    induction u using Fin.addCases with
    | left u =>
      simp only [stackVertex, Fin.append_left] at h
      rw [← Function.comp_def lowerHalf, ← Function.comp_def lowerHalf, ← Finset.image_image,
        ← Finset.image_image] at h
      exact congrArg _ (F.triangle_injective (Finset.image_injective lowerHalf_injective h))
    | right u =>
      simp only [stackVertex, Fin.append_left, Fin.append_right] at h
      exact absurd h (cross t u)
  | right t =>
    induction u using Fin.addCases with
    | left u =>
      simp only [stackVertex, Fin.append_left, Fin.append_right] at h
      exact absurd h.symm (cross u t)
    | right u =>
      simp only [stackVertex, Fin.append_right] at h
      rw [← Function.comp_def upperHalf, ← Function.comp_def upperHalf, ← Finset.image_image,
        ← Finset.image_image] at h
      exact congrArg _ (G.triangle_injective (Finset.image_injective upperHalf_injective h))

/-- At most three triangles of the stack meet along an edge. -/
theorem stack_sides_le (s : Fin (F.numTriangles + G.numTriangles) × Fin 3) :
    (sidesAlong (F.stackVertex G) s).card ≤ 3 := by
  rcases F.stackSide_spec G s with ⟨u, -, h⟩ | ⟨u, -, h⟩ | ⟨u, w, -, -, -, h, -⟩ <;> rw [h]
  · exact Finset.card_image_le.trans (F.sides_le u)
  · exact Finset.card_image_le.trans (G.sides_le u)
  · exact Finset.card_le_two.trans (by norm_num)

/-- The two sides along a regular edge of the stack are directed oppositely. -/
theorem stack_regular_opposite (s s' : Fin (F.numTriangles + G.numTriangles) × Fin 3)
    (hne : s ≠ s') (he : edge (F.stackVertex G) s' = edge (F.stackVertex G) s)
    (hr : Triangulation.IsRegular (F.stackVertex G) s) :
    tail (F.stackVertex G) s' = head (F.stackVertex G) s := by
  have hm : s' ∈ sidesAlong (F.stackVertex G) s := by simp [sidesAlong, he]
  rcases F.stackSide_spec G s with ⟨u, rfl, h⟩ | ⟨u, rfl, h⟩ | ⟨u, w, hs, -, -, h, h1, h2, -⟩ <;>
    rw [h] at hm
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hm
    unfold Triangulation.IsRegular at hr
    rw [h, Finset.card_image_of_injective _ (F.lowerSide_injective G)] at hr
    rw [tail_lowerSide, head_lowerSide, F.regular_opposite u v
      (fun e => hne (congrArg _ e)) (by simpa [sidesAlong] using hv) hr]
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hm
    unfold Triangulation.IsRegular at hr
    rw [h, Finset.card_image_of_injective _ (F.upperSide_injective G)] at hr
    rw [tail_upperSide, head_upperSide, G.regular_opposite u v
      (fun e => hne (congrArg _ e)) (by simpa [sidesAlong] using hv) hr]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hs with rfl | rfl <;> rcases hm with rfl | rfl
    · exact absurd rfl hne
    · exact h1
    · exact h2.symm
    · exact absurd rfl hne

/-- Away from the bindings the cyclic order of the stack is trivial. -/
theorem stack_prev_of_not_binding (s : Fin (F.numTriangles + G.numTriangles) × Fin 3)
    (h : ¬ IsBinding (F.stackVertex G) s) : F.stackNext G s = s := by
  rcases F.stackSide_cases G s with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [stackNext_lowerSide, F.prev_of_not_binding u (by rwa [← isBinding_lowerSide F G])]
  · rw [stackNext_upperSide, G.prev_of_not_binding u (by rwa [← isBinding_upperSide F G])]

/-- Along a binding of the stack the cyclic order runs through the three sides. -/
theorem stack_prev_of_binding (s : Fin (F.numTriangles + G.numTriangles) × Fin 3)
    (h : IsBinding (F.stackVertex G) s) :
    edge (F.stackVertex G) (F.stackNext G s) = edge (F.stackVertex G) s ∧ F.stackNext G s ≠ s ∧
      F.stackNext G (F.stackNext G (F.stackNext G s)) = s := by
  rcases F.stackSide_cases G s with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := F.prev_of_binding u ((isBinding_lowerSide F G u).1 h)
    simp only [stackNext_lowerSide, edge_lowerSide, h1, h3, ne_eq, true_and, and_true]
    exact fun e => h2 (F.lowerSide_injective G e)
  · obtain ⟨h1, h2, h3⟩ := G.prev_of_binding u ((isBinding_upperSide F G u).1 h)
    simp only [stackNext_upperSide, edge_upperSide, h1, h3, ne_eq, true_and, and_true]
    exact fun e => h2 (F.upperSide_injective G e)

/-- Along a binding of the stack one side is directed against the other two. -/
theorem stack_exists_thick (s : Fin (F.numTriangles + G.numTriangles) × Fin 3)
    (h : IsBinding (F.stackVertex G) s) :
    IsThick (F.stackVertex G) (F.stackNext G) s ∨
      IsThick (F.stackVertex G) (F.stackNext G) (F.stackNext G s) ∨
      IsThick (F.stackVertex G) (F.stackNext G) (F.stackNext G (F.stackNext G s)) := by
  rcases F.stackSide_cases G s with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · simpa only [stackNext_lowerSide, isThick_lowerSide] using
      F.exists_thick u ((isBinding_lowerSide F G u).1 h)
  · simpa only [stackNext_upperSide, isThick_upperSide] using
      G.exists_thick u ((isBinding_upperSide F G u).1 h)

/-- The thickness of the stack is constant across regular edges. -/
theorem stackLabel_eq_of_regularAdj (t t' : Fin (F.numTriangles + G.numTriangles))
    (h : RegularAdj (F.stackVertex G) t t') : F.stackLabel G t = F.stackLabel G t' := by
  obtain ⟨hne, k, k', he, hr⟩ := h
  show F.stackLabel G (t, k).1 = F.stackLabel G (t', k').1
  generalize hs : (t, k) = s at he hr ⊢
  generalize hs' : (t', k') = s' at he ⊢
  have hne' : s.1 ≠ s'.1 := by rw [← hs, ← hs']; exact hne
  have hm : s' ∈ sidesAlong (F.stackVertex G) s := by simp [sidesAlong, he]
  unfold Triangulation.IsRegular at hr
  rcases F.stackSide_spec G s with ⟨u, rfl, h⟩ | ⟨u, rfl, h⟩ |
    ⟨u, w, hw, -, -, h, -, -, e, h1, h2⟩ <;> rw [h] at hm hr
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hm
    rw [Finset.card_image_of_injective _ (F.lowerSide_injective G)] at hr
    rw [stackLabel_lowerSide, stackLabel_lowerSide]
    refine congrArg F.thickness
      (Quot.sound ⟨fun e => hne' (congrArg (Fin.castAdd G.numTriangles) e), u.2, v.2, ?_, hr⟩)
    simpa [sidesAlong] using (Finset.mem_filter.1 hv).2.symm
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hm
    rw [Finset.card_image_of_injective _ (F.upperSide_injective G)] at hr
    rw [stackLabel_upperSide, stackLabel_upperSide]
    refine congrArg G.thickness
      (Quot.sound ⟨fun e => hne' (congrArg (Fin.natAdd F.numTriangles) e), u.2, v.2, ?_, hr⟩)
    simpa [sidesAlong] using (Finset.mem_filter.1 hv).2.symm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hw with rfl | rfl <;> rcases hm with rfl | rfl
    all_goals simp [stackLabel, h1, h2]

/-- Thicknesses of the stack are positive. -/
theorem stackLabel_pos (t : Fin (F.numTriangles + G.numTriangles)) : 0 < F.stackLabel G t := by
  induction t using Fin.addCases with
  | left t =>
    simp only [stackLabel, Fin.append_left]
    exact F.thickness_pos _
  | right t =>
    simp only [stackLabel, Fin.append_right]
    exact G.thickness_pos _

/-- The thick triangle at a binding of the stack is as thick as the two thin ones together. -/
theorem stack_flow (s : Fin (F.numTriangles + G.numTriangles) × Fin 3)
    (h : IsThick (F.stackVertex G) (F.stackNext G) s) :
    F.stackLabel G s.1 = F.stackLabel G (F.stackNext G s).1 +
      F.stackLabel G (F.stackNext G (F.stackNext G s)).1 := by
  rcases F.stackSide_cases G s with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [stackNext_lowerSide, stackNext_lowerSide, stackLabel_lowerSide, stackLabel_lowerSide,
      stackLabel_lowerSide]
    exact F.flow u ((isThick_lowerSide F G u).1 h)
  · rw [stackNext_upperSide, stackNext_upperSide, stackLabel_upperSide, stackLabel_upperSide,
      stackLabel_upperSide]
    exact G.flow u ((isThick_upperSide F G u).1 h)

/-- Triangles adjacent across a regular edge of the lower foam are so in the stack. -/
theorem regularAdj_castAdd {t t' : Fin F.numTriangles} (h : RegularAdj F.vertex t t') :
    RegularAdj (F.stackVertex G) (Fin.castAdd G.numTriangles t)
      (Fin.castAdd G.numTriangles t') := by
  obtain ⟨hne, k, k', he, hr⟩ := h
  refine ⟨fun e => hne (Fin.castAdd_injective _ _ e), k, k', ?_, ?_⟩
  · show edge (F.stackVertex G) (F.lowerSide G (t, k)) =
      edge (F.stackVertex G) (F.lowerSide G (t', k'))
    rw [edge_lowerSide, edge_lowerSide, he]
  · show Triangulation.IsRegular (F.stackVertex G) (F.lowerSide G (t, k))
    rcases F.card_sidesAlong_lowerSide G (t, k) with h' | ⟨h', -⟩
    · unfold Triangulation.IsRegular at hr ⊢
      rw [h', hr]
    · unfold Triangulation.IsRegular IsBoundary at *
      omega

/-- Triangles adjacent across a regular edge of the upper foam are so in the stack. -/
theorem regularAdj_natAdd {t t' : Fin G.numTriangles} (h : RegularAdj G.vertex t t') :
    RegularAdj (F.stackVertex G) (Fin.natAdd F.numTriangles t)
      (Fin.natAdd F.numTriangles t') := by
  obtain ⟨hne, k, k', he, hr⟩ := h
  refine ⟨fun e => hne (Fin.natAdd_injective _ _ e), k, k', ?_, ?_⟩
  · show edge (F.stackVertex G) (F.upperSide G (t, k)) =
      edge (F.stackVertex G) (F.upperSide G (t', k'))
    rw [edge_upperSide, edge_upperSide, he]
  · show Triangulation.IsRegular (F.stackVertex G) (F.upperSide G (t, k))
    rcases F.card_sidesAlong_upperSide G (t, k) with h' | ⟨h', -⟩
    · unfold Triangulation.IsRegular at hr ⊢
      rw [h', hr]
    · unfold Triangulation.IsRegular IsBoundary at *
      omega

end SlabFoam

end GlFoam
