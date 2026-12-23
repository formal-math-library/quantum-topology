/-
Lemmas only: exactness on the cubes of a box makes the bordered determinant of lattice squares
non-zero.
-/
import Canon.Lemmas.Grid.CubicalTiles.Cube
import Canon.Lemmas.Grid.CubicalTiles.RowDiagonals
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# Exactness on the cubes

The cubes of a box are the vertices of the dual complex; a square between two of them is a dual
edge, and a square of a sheet is only seen from the cube on its negative side.  Suppose a function
on the squares that is a coboundary round every odd vertex is one globally, and that round every
odd vertex of the sheets each cube reaches the negative side of a sheet without crossing one.
Then every closed cochain on the row diagonals vanishing on the negative copies is exact, so the
bordered determinant is not zero (`Grid.Cubical.det_bordered_ne_zero_of_cubes`).
-/

open Finset

namespace Grid.Cubical

variable (lo hi : Vertex)

/-- The lattice vertices of a box. -/
def box : Finset Vertex :=
  (Icc lo.x hi.x ×ˢ (Icc lo.y hi.y ×ˢ Icc lo.z hi.z)).image fun p => ⟨p.1, p.2.1, p.2.2⟩

/-- A cube lies in the box. -/
def IsBoxCube (c : Vertex) : Prop :=
  lo.x ≤ c.x ∧ c.x < hi.x ∧ lo.y ≤ c.y ∧ c.y < hi.y ∧ lo.z ≤ c.z ∧ c.z < hi.z

/-- Membership in a box, by coordinates. -/
theorem mem_box {v : Vertex} : v ∈ box lo hi ↔
    lo.x ≤ v.x ∧ v.x ≤ hi.x ∧ lo.y ≤ v.y ∧ v.y ≤ hi.y ∧ lo.z ≤ v.z ∧ v.z ≤ hi.z := by
  simp only [box, mem_image, mem_product, mem_Icc]
  constructor
  · rintro ⟨p, hp, rfl⟩
    dsimp only
    omega
  · exact fun h => ⟨(v.x, v.y, v.z), by dsimp only; omega, rfl⟩

/-- The vertex `v` is a corner of the cube `c`. -/
def HasCorner (c v : Vertex) : Prop :=
  (c.x = v.x ∨ c.x + 1 = v.x) ∧ (c.y = v.y ∨ c.y + 1 = v.y) ∧ (c.z = v.z ∨ c.z + 1 = v.z)

/-- The square has the odd vertex `v`. -/
def Square.IsRowEnd (s : Square) (v : Vertex) : Prop := s.rowStart = v ∨ s.rowStop = v

/-- The cubes on both sides of the square lie in the box. -/
def Square.IsInner (s : Square) : Prop := ∀ up, IsBoxCube lo hi (s.cubeOn up)

/-- Two cubes at `v` are joined by a square of the box outside the sheets. -/
def Joined (sheets : Set Square) (v c c' : Vertex) : Prop :=
  ∃ s : Square, s ∉ sheets ∧ s.IsInner lo hi ∧ s.IsRowEnd v ∧
    ∃ up, c = s.cubeOn up ∧ c' = s.cubeOn (!up)

/-- A function `A` on the squares is the coboundary of `u` on the squares satisfying `p`, a square
of a sheet being seen from its side `neg`. -/
def IsCubeCoboundary (sheets : Set Square) (neg : Square → Bool) (A : Square → ℚ)
    (u : Vertex → ℚ) (p : Square → Prop) : Prop :=
  ∀ s : Square, s.IsInner lo hi → p s →
    (s ∉ sheets → A s = u (s.cubeOn true) - u (s.cubeOn false)) ∧
      (s ∈ sheets → A s = u (s.cubeOn (neg s)))

variable {lo hi}

/-- The side sign of a square is a sign. -/
theorem Square.sideSign_eq (s : Square) : s.sideSign = 1 ∨ s.sideSign = -1 := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  rcases Int.emod_two_eq z with hz | hz <;> rcases Int.emod_two_eq (x + y + z) with hp | hp <;>
    cases p <;>
    simp only [sideSign, colStart, colStop, rowStart, start, stop, first, second, Wraps, top,
      middle₁, middle₂, Vertex.level, hz, hp, ne_eq, reduceCtorEq, not_true_eq_false,
      not_false_eq_true, and_false, and_true, ↓reduceIte, Int.reduceEq] <;>
    simp

/-- Exactly one side of a square is the corrected one. -/
theorem Square.corrected_not (s : Square) (up : Bool) : s.corrected (!up) = !(s.corrected up) := by
  rcases s.sideSign_eq with h | h <;> cases up <;> simp [corrected, dirSign, h]

/-- The odd corners of a cube are different. -/
theorem oddCorner_injective (c : Vertex) : Function.Injective (oddCorner c) := by
  intro i j h
  unfold oddCorner at h
  split_ifs at h <;> fin_cases i <;> fin_cases j <;>
    simp [cubeCorner, Vertex.ext_iff] at h ⊢

/-- The odd corners are corners. -/
theorem hasCorner_oddCorner (c : Vertex) (i : Fin 4) : HasCorner c (oddCorner c i) := by
  unfold oddCorner
  split_ifs <;> fin_cases i <;> simp [HasCorner, cubeCorner]

/-- An odd corner is one of the four. -/
theorem exists_oddCorner_eq {c v : Vertex} (h : HasCorner c v) (hv : v.level % 2 = 1) :
    ∃ i, oddCorner c i = v := by
  obtain ⟨x, y, z⟩ := c
  obtain ⟨a, b, e⟩ := v
  obtain ⟨ha, hb, he⟩ := h
  simp only [Vertex.level] at hv
  dsimp only at ha hb he
  unfold oddCorner
  split_ifs with hc <;> simp only [Vertex.level] at hc <;> rcases ha with rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases he with rfl | rfl <;>
    first
      | omega
      | (refine ⟨0, ?_⟩; simp [cubeCorner]; done)
      | (refine ⟨1, ?_⟩; simp [cubeCorner]; done)
      | (refine ⟨2, ?_⟩; simp [cubeCorner]; done)
      | (refine ⟨3, ?_⟩; simp [cubeCorner])

/-- The faces of a box cube lie in the box. -/
theorem inRegion_cubeFace {c : Vertex} (hc : IsBoxCube lo hi c) (f : Fin 6) :
    (cubeFace c f).1.InRegion (box lo hi) := by
  have hin : ∀ v, HasCorner c v → v ∈ box lo hi := fun v hv => by
    rw [mem_box]
    unfold HasCorner at hv
    unfold IsBoxCube at hc
    omega
  have h₁ : HasCorner c (cubeFace c f).1.base := by
    fin_cases f <;> simp [cubeFace, HasCorner]
  have h₂ : HasCorner c (cubeFace c f).1.top := by
    fin_cases f <;> simp [cubeFace, HasCorner, Square.top]
  have h₃ : HasCorner c (cubeFace c f).1.middle₁ := by
    fin_cases f <;> simp [cubeFace, HasCorner, Square.middle₁]
  have h₄ : HasCorner c (cubeFace c f).1.middle₂ := by
    fin_cases f <;> simp [cubeFace, HasCorner, Square.middle₂]
  unfold Square.InRegion Square.start Square.stop Square.first Square.second
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> exact hin _ (by assumption)

/-- The row ends of a face are corners of its cube. -/
theorem Square.hasCorner_cubeOn (s : Square) (up : Bool) {v : Vertex} (h : s.IsRowEnd v) :
    HasCorner (s.cubeOn up) v := by
  obtain ⟨f, hf⟩ := exists_cubeFace_eq s up
  obtain ⟨i, j, -, hi', hj'⟩ := cubeFace_rows (s.cubeOn up) f
  rw [hf] at hi' hj'
  rcases h with rfl | rfl
  exacts [hi' ▸ hasCorner_oddCorner _ i, hj' ▸ hasCorner_oddCorner _ j]

/-- A square of a proper box has an adjacent cube in it. -/
theorem exists_isBoxCube_cubeOn (hlt : lo.x < hi.x ∧ lo.y < hi.y ∧ lo.z < hi.z) {s : Square}
    (hs : s.InRegion (box lo hi)) : ∃ up, IsBoxCube lo hi (s.cubeOn up) := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  simp only [Square.InRegion, mem_box, Square.start, Square.stop, Square.first,
    Square.second] at hs
  cases p
  · exact ⟨decide (z < hi.z), by
      by_cases h : z < hi.z <;> simp [h, IsBoxCube, Square.cubeOn, Plane.normal] <;>
        simp [Square.top, Square.middle₁, Square.middle₂] at hs <;> split_ifs at hs <;>
        simp at hs <;> omega⟩
  · exact ⟨decide (y < hi.y), by
      by_cases h : y < hi.y <;> simp [h, IsBoxCube, Square.cubeOn, Plane.normal] <;>
        simp [Square.top, Square.middle₁, Square.middle₂] at hs <;> split_ifs at hs <;>
        simp at hs <;> omega⟩
  · exact ⟨decide (x < hi.x), by
      by_cases h : x < hi.x <;> simp [h, IsBoxCube, Square.cubeOn, Plane.normal] <;>
        simp [Square.top, Square.middle₁, Square.middle₂] at hs <;> split_ifs at hs <;>
        simp at hs <;> omega⟩

/-- A vertex of a proper box is a corner of a cube in it. -/
theorem exists_isBoxCube_corner (hlt : lo.x < hi.x ∧ lo.y < hi.y ∧ lo.z < hi.z) {v : Vertex}
    (hv : v ∈ box lo hi) : ∃ c, IsBoxCube lo hi c ∧ HasCorner c v := by
  rw [mem_box] at hv
  refine ⟨⟨if v.x < hi.x then v.x else v.x - 1, if v.y < hi.y then v.y else v.y - 1,
    if v.z < hi.z then v.z else v.z - 1⟩, ?_, ?_⟩
  · simp only [IsBoxCube]
    omega
  · simp only [HasCorner]
    omega

/-- An odd vertex of a square is one of its row ends. -/
theorem Square.isRowEnd_of_vertex (s : Square) {v : Vertex} (hv : v.level % 2 = 1)
    (h : v = s.base ∨ v = s.top ∨ v = s.middle₁ ∨ v = s.middle₂) : s.IsRowEnd v := by
  have e := s.level_start_stop
  obtain ⟨f₁, f₂⟩ := s.level_first_second
  have ht := s.level_top
  have hm : s.middle₁.level = s.base.level + 1 ∧ s.middle₂.level = s.base.level + 1 := by
    simp only [Square.first, Square.second] at f₁ f₂
    split_ifs at f₁ f₂ <;> exact ⟨by assumption, by assumption⟩
  unfold Square.IsRowEnd Square.rowStart Square.rowStop
  rcases h with rfl | rfl | rfl | rfl <;> split_ifs <;> simp only [Square.start, Square.stop, Square.first, Square.second] <;>
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega

/-- A common corner of the two cubes at a square is a vertex of it. -/
theorem Square.vertex_of_hasCorner (s : Square) {v : Vertex}
    (h : HasCorner (s.cubeOn true) v) (h' : HasCorner (s.cubeOn false) v) :
    v = s.base ∨ v = s.top ∨ v = s.middle₁ ∨ v = s.middle₂ := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  obtain ⟨a, b, e⟩ := v
  cases p <;>
    simp [HasCorner, Square.cubeOn, Plane.normal, Square.top, Square.middle₁, Square.middle₂,
      Vertex.ext_iff] at h h' ⊢ <;>
    omega

/-- Cubes at a vertex off the sheets are joined there. -/
theorem reflTransGen_joined {sheets : Set Square} {v c c' : Vertex} (hv : v.level % 2 = 1)
    (hfree : ∀ s ∈ sheets, ¬ s.IsRowEnd v) (hc : IsBoxCube lo hi c) (hc' : IsBoxCube lo hi c')
    (h : HasCorner c v) (h' : HasCorner c' v) :
    Relation.ReflTransGen (Joined lo hi sheets v) c c' := by
  have step : ∀ c₁ c₂ : Vertex, ∀ s : Square, ∀ up, c₁ = s.cubeOn up → c₂ = s.cubeOn (!up) →
      IsBoxCube lo hi c₁ → IsBoxCube lo hi c₂ →
      HasCorner c₁ v → HasCorner c₂ v → Joined lo hi sheets v c₁ c₂ := by
    intro c₁ c₂ s up e₁ e₂ h₁ h₂ hv₁ hv₂
    have hend : s.IsRowEnd v := s.isRowEnd_of_vertex hv (by
      cases up
      exacts [s.vertex_of_hasCorner (e₂ ▸ hv₂) (e₁ ▸ hv₁),
        s.vertex_of_hasCorner (e₁ ▸ hv₁) (e₂ ▸ hv₂)])
    refine ⟨s, fun hs => hfree s hs hend, fun u => ?_, hend, up, e₁, e₂⟩
    rcases Bool.eq_or_eq_not u up with rfl | rfl
    exacts [e₁ ▸ h₁, e₂ ▸ h₂]
  obtain ⟨x, y, z⟩ := c
  obtain ⟨x', y', z'⟩ := c'
  obtain ⟨a, b, e⟩ := v
  simp only [HasCorner] at h h'
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := hc
  obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆⟩ := hc'
  dsimp only at k₁ k₂ k₃ k₄ k₅ k₆ l₁ l₂ l₃ l₄ l₅ l₆
  have hx : Relation.ReflTransGen (Joined lo hi sheets ⟨a, b, e⟩) ⟨x, y, z⟩ ⟨x', y, z⟩ := by
    rcases eq_or_ne x x' with rfl | hne
    · exact .refl
    refine .single (step _ _ ⟨⟨max x x', y, z⟩, .yz⟩ (decide (x' < x)) ?_ ?_
      ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ ⟨l₁, l₂, k₃, k₄, k₅, k₆⟩
      ⟨h.1, h.2.1, h.2.2⟩ ⟨h'.1, h.2.1, h.2.2⟩)
    · by_cases hlt : x' < x <;> simp [hlt, Square.cubeOn, Plane.normal] <;> omega
    · by_cases hlt : x' < x <;> simp [hlt, Square.cubeOn, Plane.normal] <;> omega
  have hy : Relation.ReflTransGen (Joined lo hi sheets ⟨a, b, e⟩) ⟨x', y, z⟩ ⟨x', y', z⟩ := by
    rcases eq_or_ne y y' with rfl | hne
    · exact .refl
    refine .single (step _ _ ⟨⟨x', max y y', z⟩, .xz⟩ (decide (y' < y)) ?_ ?_
      ⟨l₁, l₂, k₃, k₄, k₅, k₆⟩ ⟨l₁, l₂, l₃, l₄, k₅, k₆⟩
      ⟨h'.1, h.2.1, h.2.2⟩ ⟨h'.1, h'.2.1, h.2.2⟩)
    · by_cases hlt : y' < y <;> simp [hlt, Square.cubeOn, Plane.normal] <;> omega
    · by_cases hlt : y' < y <;> simp [hlt, Square.cubeOn, Plane.normal] <;> omega
  have hz : Relation.ReflTransGen (Joined lo hi sheets ⟨a, b, e⟩) ⟨x', y', z⟩ ⟨x', y', z'⟩ := by
    rcases eq_or_ne z z' with rfl | hne
    · exact .refl
    refine .single (step _ _ ⟨⟨x', y', max z z'⟩, .xy⟩ (decide (z' < z)) ?_ ?_
      ⟨l₁, l₂, l₃, l₄, k₅, k₆⟩ ⟨l₁, l₂, l₃, l₄, l₅, l₆⟩
      ⟨h'.1, h'.2.1, h.2.2⟩ ⟨h'.1, h'.2.1, h'.2.2⟩)
    · by_cases hlt : z' < z <;> simp [hlt, Square.cubeOn, Plane.normal] <;> omega
    · by_cases hlt : z' < z <;> simp [hlt, Square.cubeOn, Plane.normal] <;> omega
  exact (hx.trans hy).trans hz

/-- The row diagonals of a proper box join all its odd vertices. -/
theorem eq_of_forall_rowStop_eq {F : Vertex → ℚ}
    (hlt : lo.x < hi.x ∧ lo.y < hi.y ∧ lo.z < hi.z)
    (hF : ∀ s : Square, s.InRegion (box lo hi) → F s.rowStop = F s.rowStart) {v w : Vertex}
    (hv : v ∈ box lo hi) (hw : w ∈ box lo hi) (hv' : v.level % 2 = 1) (hw' : w.level % 2 = 1) :
    F v = F w := by
  have hface : ∀ c, IsBoxCube lo hi c → ∀ v w, HasCorner c v → HasCorner c w →
      v.level % 2 = 1 → w.level % 2 = 1 → F v = F w := by
    intro c hc v w hv hw hv' hw'
    obtain ⟨i, rfl⟩ := exists_oddCorner_eq hv hv'
    obtain ⟨j, rfl⟩ := exists_oddCorner_eq hw hw'
    rcases eq_or_ne i j with rfl | hij
    · rfl
    obtain ⟨f, hf⟩ := exists_cubeFace c hij
    have h := (hf f).2 rfl
    have heq := hF _ (inRegion_cubeFace hc f)
    have h₁ : oddCorner c i ∈ ({(cubeFace c f).1.rowStart, (cubeFace c f).1.rowStop} : Finset _) :=
      h ▸ mem_insert_self _ _
    have h₂ : oddCorner c j ∈ ({(cubeFace c f).1.rowStart, (cubeFace c f).1.rowStop} : Finset _) :=
      h ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at h₁ h₂
    rcases h₁ with e | e <;> rcases h₂ with e' | e' <;> rw [e, e'] <;> simp [heq]
  -- one value for each cube, equal on neighbouring cubes
  let ev : Vertex → ℚ := fun c => F (oddCorner c 0)
  have hval : ∀ c v, IsBoxCube lo hi c → HasCorner c v → v.level % 2 = 1 → F v = ev c :=
    fun c v hc hv hv' => hface c hc _ _ hv (hasCorner_oddCorner c 0) hv' (by
      unfold oddCorner
      split_ifs with h <;> simp [cubeCorner, Vertex.level] at h ⊢ <;> omega)
  have hnb : ∀ c c', IsBoxCube lo hi c → IsBoxCube lo hi c' →
      (∃ v, HasCorner c v ∧ HasCorner c' v ∧ v.level % 2 = 1) → ev c = ev c' := by
    rintro c c' hc hc' ⟨v, h, h', hv⟩
    rw [← hval c v hc h hv, ← hval c' v hc' h' hv]
  have hcubes : ∀ m : ℕ, ∀ c c', IsBoxCube lo hi c → IsBoxCube lo hi c' →
      (c.x - c'.x).natAbs + (c.y - c'.y).natAbs + (c.z - c'.z).natAbs ≤ m → ev c = ev c' := by
    intro m
    induction m with
    | zero =>
      intro c c' _ _ h
      rw [show c = c' by ext <;> omega]
    | succ m ih =>
      rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ hc hc' h
      simp only [IsBoxCube] at hc hc'
      dsimp only at h
      by_cases hxx : x = x'
      · by_cases hyy : y = y'
        · by_cases hzz : z = z'
          · subst hxx hyy hzz; rfl
          · obtain ⟨w, hw₀⟩ : ∃ w, (z < z' ∧ w = z + 1) ∨ (z' < z ∧ w = z - 1) := by
              rcases lt_or_gt_of_ne (by assumption : ¬ z = z') with h' | h'
              exacts [⟨_, Or.inl ⟨h', rfl⟩⟩, ⟨_, Or.inr ⟨h', rfl⟩⟩]
            refine (hnb ⟨x, y, z⟩ ⟨x, y, w⟩ (by simp only [IsBoxCube]; omega)
              (by simp only [IsBoxCube]; omega)
              ⟨⟨if (x + y + max z w) % 2 = 1 then x else x + 1, y, max z w⟩, ?_, ?_, ?_⟩).trans
              (ih _ ⟨x', y', z'⟩ (by simp only [IsBoxCube]; omega) (by simp only [IsBoxCube]; omega)
                (by dsimp only; omega)) <;>
              simp only [HasCorner, Vertex.level, true_or, true_and] <;> omega
        · obtain ⟨w, hw₀⟩ : ∃ w, (y < y' ∧ w = y + 1) ∨ (y' < y ∧ w = y - 1) := by
            rcases lt_or_gt_of_ne (by assumption : ¬ y = y') with h' | h'
            exacts [⟨_, Or.inl ⟨h', rfl⟩⟩, ⟨_, Or.inr ⟨h', rfl⟩⟩]
          refine (hnb ⟨x, y, z⟩ ⟨x, w, z⟩ (by simp only [IsBoxCube]; omega)
            (by simp only [IsBoxCube]; omega)
            ⟨⟨if (x + max y w + z) % 2 = 1 then x else x + 1, max y w, z⟩, ?_, ?_, ?_⟩).trans
            (ih _ ⟨x', y', z'⟩ (by simp only [IsBoxCube]; omega) (by simp only [IsBoxCube]; omega)
              (by dsimp only; omega)) <;>
            simp only [HasCorner, Vertex.level, true_or, and_true] <;> omega
      · obtain ⟨w, hw₀⟩ : ∃ w, (x < x' ∧ w = x + 1) ∨ (x' < x ∧ w = x - 1) := by
          rcases lt_or_gt_of_ne (by assumption : ¬ x = x') with h' | h'
          exacts [⟨_, Or.inl ⟨h', rfl⟩⟩, ⟨_, Or.inr ⟨h', rfl⟩⟩]
        refine (hnb ⟨x, y, z⟩ ⟨w, y, z⟩ (by simp only [IsBoxCube]; omega)
          (by simp only [IsBoxCube]; omega)
          ⟨⟨max x w, if (max x w + y + z) % 2 = 1 then y else y + 1, z⟩, ?_, ?_, ?_⟩).trans
          (ih _ ⟨x', y', z'⟩ (by simp only [IsBoxCube]; omega) (by simp only [IsBoxCube]; omega)
            (by dsimp only; omega)) <;>
          simp only [HasCorner, Vertex.level, true_or, and_true] <;> omega
  obtain ⟨c, hc, hcv⟩ := exists_isBoxCube_corner hlt hv
  obtain ⟨c', hc', hcw⟩ := exists_isBoxCube_corner hlt hw
  rw [hval c v hc hcv hv', hval c' w hc' hcw hw', hcubes _ c c' hc hc' le_rfl]

/-- An antisymmetric function on the pairs of four points that is closed on every triangle is a
coboundary. -/
theorem sub_eq_of_closed {w : Fin 4 → Fin 4 → ℚ} (hanti : ∀ i j, w j i = -w i j)
    (hclosed : ∀ k : Fin 4, ∃ q : Fin 3 → Fin 4, (∀ m, m ≠ k ↔ ∃ r, q r = m) ∧
      w (q 0) (q 1) + w (q 1) (q 2) + w (q 2) (q 0) = 0) (i j : Fin 4) :
    w 0 j - w 0 i = w i j := by
  have h0 : ∀ m, w m m = 0 := fun m => by linarith [hanti m m]
  rcases eq_or_ne i j with rfl | hij
  · rw [h0, sub_self]
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [h0, sub_zero]
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [h0, hanti i 0]
    ring
  obtain ⟨k, hki, hkj, hk0⟩ : ∃ k : Fin 4, k ≠ i ∧ k ≠ j ∧ k ≠ 0 := by
    revert i j
    decide
  obtain ⟨q, hq, hsum⟩ := hclosed k
  obtain ⟨ri, hri⟩ := (hq i).1 hki.symm
  obtain ⟨rj, hrj⟩ := (hq j).1 hkj.symm
  obtain ⟨r0, hr0⟩ := (hq 0).1 hk0.symm
  have e₁ : ri ≠ rj := fun e => hij (by rw [← hri, ← hrj, e])
  have e₂ : ri ≠ r0 := fun e => hi0 (by rw [← hri, ← hr0, e])
  have e₃ : rj ≠ r0 := fun e => hj0 (by rw [← hrj, ← hr0, e])
  have a₁ := hanti i j
  have a₂ := hanti 0 i
  have a₃ := hanti 0 j
  fin_cases ri <;> fin_cases rj <;> fin_cases r0 <;>
    first | exact absurd rfl e₁ | exact absurd rfl e₂ | exact absurd rfl e₃ |
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hri hrj hr0
       rw [hri, hrj, hr0] at hsum
       linarith)

variable {n : ℕ} {cols rows : Fin n → Vertex} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → RectB n} {sq : ι → Square}

open Classical in
/-- **Exactness on the cubes makes the bordered determinant non-zero.**  Apply it to the positive
tiles and to their complement for the two sides of the sheets. -/
theorem det_bordered_ne_zero_of_cubes (h : IsStraightened cols rows) (hp : IsBipartite cols rows)
    (hT : ∀ t, (sq t).IsTileOf cols rows (T t)) (hsq : Function.Injective sq) (P : Finset ι)
    (hlt : lo.x < hi.x ∧ lo.y < hi.y ∧ lo.z < hi.z)
    (hinner : ∀ t, (sq t).IsInner lo hi) (hcols : ∀ i, cols i ∈ box lo hi)
    (hrows : ∀ i, rows i ∈ box lo hi) (hused : ∀ j, ∃ t, (sq t).IsRowEnd (rows j))
    (neg : Square → Bool) (hneg : ∀ t, (sq t).corrected (neg (sq t)) = decide (t ∉ P))
    (hsector : ∀ t v c, (sq t).IsRowEnd v → IsBoxCube lo hi c → HasCorner c v →
      ∃ t', (sq t').IsRowEnd v ∧ Relation.ReflTransGen (Joined lo hi (Set.range sq) v) c
        ((sq t').cubeOn (neg (sq t'))))
    (hexact : ∀ A : Square → ℚ,
      (∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
        IsCubeCoboundary lo hi (Set.range sq) neg A u fun s => s.IsRowEnd b) →
      ∃ G : Vertex → ℚ, IsCubeCoboundary lo hi (Set.range sq) neg A G fun _ => True) :
    (TileDet.bordered (fun t => tileU (T t)) (fun t => tileV (T t)) (TileCrosses T) univ P).det
      ≠ 0 := by
  refine det_bordered_ne_zero_of_rowDiagonals h hp hT hsq P (box lo hi) hcols hrows
    (fun F hF i j => eq_of_forall_rowStop_eq hlt hF (hrows i) (hrows j) (hp.rows_level i)
      (hp.rows_level j)) fun g hsym htri hg0 => ?_
  have hsheet : ∀ s ∈ Set.range sq, g s (s.corrected (neg s)) = 0 := by
    rintro _ ⟨t, rfl⟩
    rw [hneg]
    exact hg0 t
  -- the oriented values on the pairs of odd corners of a cube
  have hw : ∀ c, IsBoxCube lo hi c → ∃ u : Fin 4 → ℚ, ∀ (f : Fin 6) (i j : Fin 4),
      (cubeFace c f).1.rowStart = oddCorner c i → (cubeFace c f).1.rowStop = oddCorner c j →
      g (cubeFace c f).1 ((cubeFace c f).1.corrected (cubeFace c f).2) = u j - u i := by
    intro c hc
    let val : Fin 6 → ℚ := fun f => g (cubeFace c f).1 ((cubeFace c f).1.corrected (cubeFace c f).2)
    have hne : ∀ f i j, (cubeFace c f).1.rowStart = oddCorner c i →
        (cubeFace c f).1.rowStop = oddCorner c j → i ≠ j := by
      intro f i j e e' hij
      obtain ⟨i', j', hij', h₁, h₂⟩ := cubeFace_rows c f
      exact hij' (oddCorner_injective c (by rw [← h₁, e, hij, ← e', h₂]))
    let w : Fin 4 → Fin 4 → ℚ := fun i j => ∑ f, ((if (cubeFace c f).1.rowStart = oddCorner c i ∧
        (cubeFace c f).1.rowStop = oddCorner c j then val f else 0) -
      if (cubeFace c f).1.rowStart = oddCorner c j ∧
        (cubeFace c f).1.rowStop = oddCorner c i then val f else 0)
    have hwf : ∀ f i j, (cubeFace c f).1.rowStart = oddCorner c i →
        (cubeFace c f).1.rowStop = oddCorner c j → w i j = val f := by
      intro f i j e e'
      have hij := hne f i j e e'
      obtain ⟨f₀, hf₀⟩ := exists_cubeFace c hij
      have hf : f = f₀ := (hf₀ f).1 (by rw [e, e'])
      refine (Fintype.sum_eq_single f fun f' hf' => ?_).trans ?_
      · rw [if_neg, if_neg, sub_zero]
        · rintro ⟨a, b⟩
          exact hf' (((hf₀ f').1 (by rw [a, b, pair_comm])).trans hf.symm)
        · rintro ⟨a, b⟩
          exact hf' (((hf₀ f').1 (by rw [a, b])).trans hf.symm)
      · rw [if_pos ⟨e, e'⟩, if_neg, sub_zero]
        rintro ⟨a, -⟩
        exact hij (oddCorner_injective c (e.symm.trans a))
    have hanti : ∀ i j, w j i = -w i j := fun i j => by
      simp only [w, ← sum_neg_distrib, neg_sub]
    refine ⟨w 0, fun f i j e e' => ?_⟩
    rw [sub_eq_of_closed hanti ?_ i j, hwf f i j e e']
    intro k
    obtain ⟨a, ha, o, hfaces, q, hq, hqk⟩ := exists_octant c k
    choose fm hfm hside using hfaces
    have hreg : ∀ m, (octantSquare a o m).InRegion (box lo hi) := fun m =>
      hfm m ▸ inRegion_cubeFace hc (fm m)
    have hterm : ∀ m, (octantSign a o m : ℚ) * g (octantSquare a o m) (octantSide a o m) =
        w (q m) (q (m + 1)) := by
      intro m
      have hv : g (octantSquare a o m) (octantSide a o m) = val (fm m) := by
        rw [hside m, hfm m]; simp only [val, hfm m]
      rcases (octantSquare_ends ha o m).2 with ⟨hs, h₁, h₂⟩ | ⟨hs, h₁, h₂⟩ <;>
        rw [hq, ← hfm m] at h₁ h₂ <;> rw [hs, hv]
      · rw [hwf _ _ _ h₁ h₂, Int.cast_one, one_mul]
      · rw [hanti (q (m + 1)) (q m), hwf _ _ _ h₂ h₁, Int.cast_neg, Int.cast_one, neg_one_mul]
    have := htri a ha o hreg
    rw [Fin.sum_univ_three, hterm 0, hterm 1, hterm 2] at this
    exact ⟨q, hqk, this⟩
  let pot : Vertex → Vertex → ℚ := fun c v =>
    if hc : IsBoxCube lo hi c then ∑ i, if oddCorner c i = v then (hw c hc).choose i else 0 else 0
  have hpot : ∀ (s : Square) (up : Bool), IsBoxCube lo hi (s.cubeOn up) →
      g s (s.corrected up) = pot (s.cubeOn up) s.rowStop - pot (s.cubeOn up) s.rowStart := by
    intro s up hc
    obtain ⟨f, hf⟩ := exists_cubeFace_eq s up
    obtain ⟨i, j, -, e, e'⟩ := cubeFace_rows (s.cubeOn up) f
    have := (hw _ hc).choose_spec f i j e e'
    rw [hf] at this e e'
    simp only [pot, dif_pos hc, e, e', (oddCorner_injective _).eq_iff, sum_ite_eq', mem_univ,
      if_true]
    exact this
  have hregion : ∀ s : Square, s.IsInner lo hi → s.InRegion (box lo hi) := fun s hs => by
    obtain ⟨f, hf⟩ := exists_cubeFace_eq s true
    have := inRegion_cubeFace (hs true) f
    rwa [hf] at this
  have hsame : ∀ (s : Square) (b : Vertex), s.IsInner lo hi → s.IsRowEnd b →
      (s ∉ Set.range sq → pot (s.cubeOn true) b - pot (s.cubeOn false) b =
        pot (s.cubeOn true) s.rowStart - pot (s.cubeOn false) s.rowStart) ∧
      (s ∈ Set.range sq → pot (s.cubeOn (neg s)) b = pot (s.cubeOn (neg s)) s.rowStart) := by
    intro s b hs hb
    refine ⟨fun hns => ?_, fun hs' => ?_⟩
    · have h₁ := hpot s true (hs true)
      have h₂ := hpot s false (hs false)
      have : g s (s.corrected true) = g s (s.corrected false) := by
        have h' := hsym s (hregion s hs) hns
        rw [show s.corrected false = !(s.corrected true) from s.corrected_not true]
        cases s.corrected true <;> simp [h']
      rcases hb with rfl | rfl
      · rfl
      · linarith
    · have h₁ := hpot s (neg s) (hs _)
      rw [hsheet s hs'] at h₁
      rcases hb with rfl | rfl
      · rfl
      · linarith
  let A : Square → ℚ := fun s => if s ∈ Set.range sq then pot (s.cubeOn (neg s)) s.rowStart
    else pot (s.cubeOn true) s.rowStart - pot (s.cubeOn false) s.rowStart
  obtain ⟨G, hG⟩ := hexact A fun b _ => ⟨fun c => pot c b, fun s hs hb =>
    ⟨fun hns => by simp only [A, if_neg hns, (hsame s b hs hb).1 hns],
      fun hs' => by simp only [A, if_pos hs', (hsame s b hs hb).2 hs']⟩⟩
  let Φ : Vertex → Vertex → ℚ := fun c v => pot c v - G c
  have hjoin : ∀ v c c', Joined lo hi (Set.range sq) v c c' → Φ c v = Φ c' v := by
    rintro v c c' ⟨s, hns, hs, hv, up, rfl, rfl⟩
    have h₁ := (hsame s v hs hv).1 hns
    have h₂ := (hG s hs trivial).1 hns
    simp only [A, if_neg hns] at h₂
    cases up <;> simp only [Φ, Bool.not_true, Bool.not_false] <;> linarith
  have hchain : ∀ v c c', Relation.ReflTransGen (Joined lo hi (Set.range sq) v) c c' →
      Φ c v = Φ c' v := fun v c c' hr => by
    induction hr with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (hjoin v _ _ hstep)
  have hzero : ∀ t v c, (sq t).IsRowEnd v → IsBoxCube lo hi c → HasCorner c v → Φ c v = 0 := by
    intro t v c hv hc hcv
    obtain ⟨t', hv', hr⟩ := hsector t v c hv hc hcv
    have h₁ := (hG _ (hinner t') trivial).2 ⟨t', rfl⟩
    simp only [A, if_pos (Set.mem_range_self (f := sq) t')] at h₁
    rw [hchain v c _ hr]
    simp only [Φ, (hsame _ v (hinner t') hv').2 ⟨t', rfl⟩, h₁, sub_self]
  let F : Vertex → ℚ := fun v =>
    if hv : ∃ c, IsBoxCube lo hi c ∧ HasCorner c v then Φ hv.choose v else 0
  have hF : ∀ c v, v.level % 2 = 1 → IsBoxCube lo hi c → HasCorner c v → F v = Φ c v := by
    intro c v hv hc hcv
    have hex : ∃ c, IsBoxCube lo hi c ∧ HasCorner c v := ⟨c, hc, hcv⟩
    simp only [F, dif_pos hex]
    obtain ⟨hc', hcv'⟩ := hex.choose_spec
    by_cases hs : ∃ t, (sq t).IsRowEnd v
    · obtain ⟨t, ht⟩ := hs
      rw [hzero t v c ht hc hcv, hzero t v _ ht hc' hcv']
    · exact hchain v _ _ (reflTransGen_joined hv
        (by rintro _ ⟨t, rfl⟩ ht; exact hs ⟨t, ht⟩) hc' hc hcv' hcv)
  refine ⟨F, fun s hs b => ?_, fun j => ?_⟩
  · have key : ∀ up, IsBoxCube lo hi (s.cubeOn up) →
        g s (s.corrected up) = F s.rowStop - F s.rowStart := by
      intro up hc
      obtain ⟨-, -, l₁, l₂⟩ := s.level_ends
      rw [hF _ _ l₂ hc (s.hasCorner_cubeOn up (Or.inr rfl)),
        hF _ _ l₁ hc (s.hasCorner_cubeOn up (Or.inl rfl)), hpot s up hc]
      simp only [Φ]
      ring
    by_cases hs' : s ∈ Set.range sq
    · obtain ⟨t, rfl⟩ := hs'
      obtain ⟨up, hup⟩ : ∃ up, (sq t).corrected up = b := by
        rcases Bool.eq_or_eq_not ((sq t).corrected true) b with e | e
        · exact ⟨true, e⟩
        · exact ⟨false, by rw [show (sq t).corrected false = !((sq t).corrected true) from
            (sq t).corrected_not true, e, Bool.not_not]⟩
      rw [← hup]
      exact key up (hinner t up)
    · obtain ⟨up, hc⟩ := exists_isBoxCube_cubeOn hlt hs
      rw [← key up hc]
      have := hsym s hs hs'
      cases b <;> cases s.corrected up <;> simp [this]
  · obtain ⟨t, ht⟩ := hused j
    obtain ⟨c, hc, hcv⟩ := exists_isBoxCube_corner hlt (hrows j)
    rw [hF c _ (hp.rows_level j) hc hcv, hzero t _ c ht hc hcv]

end Grid.Cubical
