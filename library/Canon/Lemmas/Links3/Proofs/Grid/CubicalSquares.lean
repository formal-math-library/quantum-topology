import Canon.Lemmas.Grid.CubicalTiles.RegionExactness
import Canon.Published3.Topology.ElementaryCube
import Mathlib.Algebra.Order.Floor.Ring

/-!
# The squares of the cubical lattice

The proofs on grid diagrams give a square of the lattice `ℤ³` by its lowest vertex and its
coordinate plane, and describe the star of a point as a box. The squares are the official elementary
cubes of dimension two, and the stars are the official ones.
-/

open Grid.Cubical

namespace Published3.Links.CubicalSquares

/-- The coordinates of a point of space. -/
def coords (p : ℝ × ℝ × ℝ) : Fin 3 → ℝ := ![p.1, p.2.1, p.2.2]

/-- The two directions of a coordinate plane. -/
def directions : Plane → Finset (Fin 3)
  | .xy => {0, 1}
  | .xz => {0, 2}
  | .yz => {1, 2}

/-- A square as an elementary cube. -/
def toCube (s : Square) : ElementaryCube 3 :=
  ⟨![s.base.x, s.base.y, s.base.z], directions s.plane⟩

/-- A square and its elementary cube have the same points. -/
theorem mem_carrier_iff (s : Square) (p : ℝ × ℝ × ℝ) :
    p ∈ s.carrier ↔ coords p ∈ (toCube s).toSet := by
  obtain ⟨⟨x, y, z⟩, _ | _ | _⟩ := s <;>
    simp [Square.carrier, Square.top, toCube, ElementaryCube.toSet, coords, directions,
      Fin.forall_fin_succ, Set.mem_prod, -Set.mem_Icc, -Set.Icc_prod_Icc]

/-- The coordinate planes are the pairs of directions. -/
theorem bijective_directions :
    Function.Bijective fun P : Plane => (⟨directions P, by cases P <;> rfl⟩ :
      {t : Finset (Fin 3) // t.card = 2}) := by
  refine ⟨fun P P' h => ?_, fun ⟨t, ht⟩ => ?_⟩
  · have h' := congrArg Subtype.val h
    revert h'
    cases P <;> cases P' <;> decide
  · have h : t = {0, 1} ∨ t = {0, 2} ∨ t = {1, 2} := by decide +revert
    obtain rfl | rfl | rfl := h
    exacts [⟨.xy, rfl⟩, ⟨.xz, rfl⟩, ⟨.yz, rfl⟩]

/-- **The squares of the lattice** are the elementary cubes of dimension two, with the same points.
The coordinate planes are the pairs of directions, and the elementary cube of a square has the
directions of its plane. -/
theorem exists_squareEquiv :
    ∃ (f : Square ≃ {Q : ElementaryCube 3 // Q.dim = 2})
      (g : Plane ≃ {t : Finset (Fin 3) // t.card = 2}),
      (∀ s p, p ∈ s.carrier ↔ coords p ∈ (f s : ElementaryCube 3).toSet) ∧
        ∀ s, (f s : ElementaryCube 3).directions = g s.plane := by
  let g := Equiv.ofBijective _ bijective_directions
  have hg : ∀ s, (toCube s).directions = g s.plane := fun _ => rfl
  refine ⟨Equiv.ofBijective (fun s => ⟨toCube s, ?_⟩) ⟨fun s s' h => ?_, fun ⟨Q, hQ⟩ => ?_⟩, g,
    mem_carrier_iff, hg⟩
  · rw [ElementaryCube.dim, hg]
    exact (g s.plane).2
  · have h' : toCube s = toCube s' := congrArg Subtype.val h
    have hb := congrArg ElementaryCube.corner h'
    have hp := congrArg ElementaryCube.directions h'
    rw [hg, hg] at hp
    exact Square.ext (Vertex.ext (congrFun hb 0) (congrFun hb 1) (congrFun hb 2))
      (g.injective (Subtype.ext hp))
  · refine ⟨⟨⟨Q.corner 0, Q.corner 1, Q.corner 2⟩, g.symm ⟨Q.directions, hQ⟩⟩, Subtype.ext ?_⟩
    refine ElementaryCube.ext (funext fun i => ?_) ?_
    · fin_cases i <;> rfl
    · rw [hg, Equiv.apply_symm_apply]

/-- One coordinate of the star: `t` lies strictly between the neighbouring integers of `s` when `s`
lies in an interval `[l, l + 1]` and `t` in its interior, or when both are the same integer. -/
theorem mem_Ioo_iff (s t : ℝ) : t ∈ Set.Ioo ((⌈s⌉ : ℝ) - 1) (⌊s⌋ + 1) ↔ ∃ l : ℤ,
    (s ∈ Set.Icc (l : ℝ) (l + 1) ∧ t ∈ Set.Ioo (l : ℝ) (l + 1)) ∨ (s = l ∧ t = l) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ⌊t⌋ ≤ ⌊s⌋ := Int.lt_add_one_iff.1 (Int.floor_lt.2 (by push_cast; exact h2))
    rcases (Int.floor_le t).eq_or_lt with h | h
    · have h4 : ⌈s⌉ - 1 < ⌊t⌋ := by exact_mod_cast h.symm ▸ h1
      exact ⟨⌊t⌋, .inr ⟨le_antisymm (Int.ceil_le.1 (by omega)) (Int.le_floor.1 h3), h.symm⟩⟩
    · have h4 : ⌈s⌉ - 1 ≤ ⌊t⌋ := Int.le_floor.2 (by push_cast; exact h1.le)
      have h5 : s ≤ (⌊t⌋ + 1 : ℤ) := Int.ceil_le.1 (by omega)
      exact ⟨⌊t⌋, .inl ⟨⟨Int.le_floor.1 h3, by exact_mod_cast h5⟩, h, Int.lt_floor_add_one t⟩⟩
  · rintro ⟨l, ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨rfl, rfl⟩⟩
    · have h5 : (⌈s⌉ : ℝ) ≤ l + 1 := by exact_mod_cast Int.ceil_le.2 (by exact_mod_cast h2)
      have h6 : (l : ℝ) ≤ ⌊s⌋ := by exact_mod_cast Int.le_floor.2 h1
      exact ⟨by linarith, by linarith⟩
    · simp

/-- **The star of a point** is the official one. -/
theorem mem_starAt_iff (p q : ℝ × ℝ × ℝ) :
    q ∈ starAt p ↔ coords q ∈ cubicalStar (coords p) := by
  have h : q ∈ starAt p ↔ ∀ i, coords q i ∈
      Set.Ioo ((⌈coords p i⌉ : ℝ) - 1) (⌊coords p i⌋ + 1) := by
    simp [starAt, coords, Fin.forall_fin_succ, Set.mem_prod]
  simp only [h, mem_Ioo_iff, cubicalStar, Set.mem_iUnion, exists_prop, ElementaryCube.toSet,
    ElementaryCube.cell, Set.mem_univ_pi]
  constructor
  · intro h
    choose l hl using h
    classical
    refine ⟨⟨l, Finset.univ.filter fun i => coords q i ≠ l i⟩, fun i => ?_, fun i => ?_⟩
    all_goals
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hi
      · have := (hl i).resolve_right fun h => hi h.2
        tauto
      · have := (hl i).resolve_left fun h => h.2.1.ne' (not_not.1 hi)
        tauto
  · rintro ⟨Q, hp, hq⟩ i
    have hpi := hp i
    have hqi := hq i
    refine ⟨Q.corner i, ?_⟩
    split_ifs at hpi hqi
    exacts [.inl ⟨hpi, hqi⟩, .inr ⟨hpi, hqi⟩]

end Published3.Links.CubicalSquares
