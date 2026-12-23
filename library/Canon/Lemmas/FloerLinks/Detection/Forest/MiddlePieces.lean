/-
Lemmas only: where the points of the pieces of a square refined nine times lie.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.DoorChart
import Canon.Lemmas.FloerLinks.Detection.Forest.SharePairing

/-!
# Points of refined squares and edges

The points of a subdivided square are inner, inside one of its sides or corners, and these three
kinds tell the square, the edge and the vertex apart.  On a square refined nine times the sides
are numbered round from the bottom, and the place `m` of a side has its inner neighbour at
`FloerLinks.Detection.inwardPoint`.
-/

open Grid.Cubical

namespace FloerLinks.Detection

open FloerLinks.Lattice (OnCoarse)

/-- The sides of a square counted round from the bottom. -/
def roundSide : Fin 4 → CellSide
  | 0 => .bottom
  | 1 => .right
  | 2 => .top
  | 3 => .left

/-- Every side is one of the four. -/
theorem exists_roundSide (e : CellSide) : ∃ i, roundSide i = e := by
  cases e
  exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨1, rfl⟩]

/-- The place of the point `m` of a side when the sides run round. -/
def roundPlace (i : Fin 4) (m : ℕ) : Fin 4 :=
  ⟨((if i.1 < 2 then m else 9 - m) - 3) % 4, Nat.mod_lt _ (by omega)⟩

/-- The inner neighbour of the point `m` of a side, for `m` from `3` to `6`. -/
def inwardPoint (i : Fin 4) (m : ℕ) : ℕ × ℕ :=
  sideInward i (3 + roundPlace i m)

/-- A place in the middle and its inner neighbour are corners of one cell, one step apart. -/
theorem inwardPoint_spec : ∀ i : Fin 4, ∀ m < 7, 3 ≤ m →
    IsInnerPoint 9 (inwardPoint i m) ∧
      IsCellCorner (borderCell 9 (roundSide i) m) (inwardPoint i m) ∧
      IsCellCorner (borderCell 9 (roundSide i) m) (borderPoint 9 (roundSide i) m) ∧
      (borderCell 9 (roundSide i) m).1 < 9 ∧ (borderCell 9 (roundSide i) m).2 < 9 ∧
      IsGridStep (borderPoint 9 (roundSide i) m) (inwardPoint i m) := by
  intro i m hm hm'
  interval_cases m <;> fin_cases i <;>
    simp [inwardPoint, sideInward, roundPlace, roundSide, borderCell, borderPoint, IsInnerPoint,
      IsCellCorner, IsGridStep]

/-- Different single points are at different places. -/
theorem sideInward_inj : ∀ i i' v v' : Fin 4,
    sideInward i (3 + v) = sideInward i' (3 + v') → i = i' ∧ v = v' := by
  decide

/-- Different places in the middle have different inner neighbours. -/
theorem inwardPoint_inj {i i' : Fin 4} {m m' : ℕ} (hm : 3 ≤ m ∧ m ≤ 6) (hm' : 3 ≤ m' ∧ m' ≤ 6)
    (h : inwardPoint i m = inwardPoint i' m') : i = i' ∧ m = m' := by
  obtain ⟨rfl, hv⟩ := sideInward_inj _ _ _ _ h
  refine ⟨rfl, ?_⟩
  simp only [roundPlace, Fin.ext_iff] at hv
  split_ifs at hv <;> omega

/-- The single points listed. -/
theorem mem_singlePoints {d : Fin 4 → Option (Fin 4)} {p : ℕ × ℕ} :
    p ∈ singlePoints d ↔ ∃ i v, d i = some v ∧ p = sideInward i (3 + v) := by
  simp only [singlePoints, List.mem_flatMap, List.mem_finRange, true_and, Option.mem_toList,
    Option.map_eq_some_iff]
  refine exists_congr fun i => ?_
  rcases d i with - | v <;> simp [eq_comm]

/-- Evenly many wanted sides give evenly many single points. -/
theorem length_singlePoints (d : Fin 4 → Option (Fin 4)) :
    ((singlePoints d).length : ZMod 2) = ∑ i, if (d i).isSome then 1 else 0 := by
  simp only [singlePoints, List.length_flatMap, Fin.sum_univ_four]
  rcases h₀ : d 0 <;> rcases h₁ : d 1 <;> rcases h₂ : d 2 <;> rcases h₃ : d 3 <;>
    simp [List.finRange, List.ofFn_succ, h₀, h₁, h₂, h₃] <;> decide

variable {ι : Type*} {k : ℕ} {sq : ι → Square}

/-- A point of a subdivided square is inner or on one of its sides. -/
theorem inner_or_exists_borderPoint {p : ℕ × ℕ} (h₁ : p.1 ≤ k) (h₂ : p.2 ≤ k) :
    IsInnerPoint k p ∨ ∃ e m, m ≤ k ∧ p = borderPoint k e m := by
  by_cases h : IsInnerPoint k p
  · exact .inl h
  refine .inr ?_
  simp only [IsInnerPoint, not_and_or, not_lt] at h
  rcases h with h | h | h | h
  exacts [⟨.left, p.2, h₂, Prod.ext (by simp [borderPoint]; omega) rfl⟩,
    ⟨.right, p.2, h₂, Prod.ext (by simp [borderPoint]; omega) rfl⟩,
    ⟨.bottom, p.1, h₁, Prod.ext rfl (by simp [borderPoint]; omega)⟩,
    ⟨.top, p.1, h₁, Prod.ext rfl (by simp [borderPoint]; omega)⟩]

/-- A vertex of a refined square is a point of the subdivided square. -/
theorem exists_subdivisionPoint_of_mem {y : ι × Fin k × Fin k} {v : Vertex}
    (hv : v ∈ squareVertices (refinedSquare k sq y)) :
    ∃ p : ℕ × ℕ, p.1 ≤ k ∧ p.2 ≤ k ∧ v = subdivisionPoint k (sq y.1) p := by
  obtain ⟨t, i, j⟩ := y
  obtain ⟨e₀, e₁, e₂, e₃⟩ := Square.shift_vertices ⟨scaled k (sq t).base, (sq t).plane⟩ i.1 j.1
  simp only [refinedSquare, mem_squareVertices, e₀, e₁, e₂, e₃] at hv
  rcases hv with rfl | rfl | rfl | rfl
  exacts [⟨(i, j), i.2.le, j.2.le, rfl⟩, ⟨(i + 1, j + 1), i.2, j.2, rfl⟩,
    ⟨(i + 1, j), i.2, j.2.le, rfl⟩, ⟨(i, j + 1), i.2.le, j.2, rfl⟩]

/-- An inner point tells its square. -/
theorem eq_of_subdivisionPoint_eq (hsq : Function.Injective sq) {r r' : ι} {p p' : ℕ × ℕ}
    (hp : IsInnerPoint k p) (hp' : IsInnerPoint k p')
    (e : subdivisionPoint k (sq r) p = subdivisionPoint k (sq r') p') : r = r' ∧ p = p' := by
  have hplane := (onCoarse_subdivisionPoint_iff hp (sq r').plane).1
    (e ▸ (onCoarse_subdivisionPoint_iff hp' _).2 rfl)
  have hbase := congrArg (Lattice.coarseCube k) e
  rw [coarseCube_subdivisionPoint hp, coarseCube_subdivisionPoint hp'] at hbase
  have hs : sq r = sq r' := by
    revert hplane hbase
    generalize sq r = s
    generalize sq r' = s'
    intro hpl hb
    cases s
    cases s'
    simp_all
  obtain rfl := hsq hs
  exact ⟨rfl, subdivisionPoint_injective k _ e⟩

/-- A point inside a side or a corner is not inner. -/
theorem subdivisionPoint_ne_edgePoint {r : ι} {p : ℕ × ℕ} (hp : IsInnerPoint k p) {a b : Vertex}
    (hab : Adjacent a b) {m : ℕ} (hm : m ≤ k) :
    subdivisionPoint k (sq r) p ≠ edgePoint k a b m := by
  intro e
  have hon : ∀ q, OnCoarse k (edgePoint k a b m) q → q = (sq r).plane := fun q hq =>
    (onCoarse_subdivisionPoint_iff hp q).1 (e ▸ hq)
  have hk : 0 < k := hp.1.trans hp.2.1
  obtain ⟨v, hv⟩ : ∃ q q', q ≠ q' ∧ OnCoarse k (edgePoint k a b m) q ∧
      OnCoarse k (edgePoint k a b m) q' := by
    rcases Nat.eq_zero_or_pos m with rfl | hm₀
    · rw [edgePoint_zero]
      exact ⟨.xy, .xz, by decide, (scaled_spec hk a).1 _, (scaled_spec hk a).1 _⟩
    rcases hm.eq_or_lt with rfl | hlt
    · rw [edgePoint_self]
      exact ⟨.xy, .xz, by decide, (scaled_spec hk b).1 _, (scaled_spec hk b).1 _⟩
    obtain ⟨P, c, n, hn, hnk, e', -⟩ := exists_axis_point hab hm₀ hlt
    rw [← e']
    exact ⟨_, _, (sidePlane_ne P true).2, (edgePoint_axis_spec P hn hnk).2.1 true,
      (edgePoint_axis_spec P hn hnk).2.1 _⟩
  obtain ⟨q', hne, h₁, h₂⟩ := hv
  exact hne ((hon _ h₁).trans (hon _ h₂).symm)

/-- The ends of an edge of the refined curve. -/
theorem edgePoint_mem_refinedCurve {S : Finset Vertex} {next : Equiv.Perm Vertex}
    (hS : IsCurve S next) {a b : Vertex} (hc : curveChain S next a b ≠ 0) (hk : 0 < k) {m : ℕ}
    (hm : m ≤ k) : edgePoint k a b m ∈ refinedCurve k S next := by
  by_cases h : a ∈ S ∧ next a = b
  · obtain ⟨haS, rfl⟩ := h
    exact edgePoint_mem hS haS hk hm
  · obtain ⟨hbS, rfl⟩ : b ∈ S ∧ next b = a := by
      by_contra h'
      simp [curveChain, h, h'] at hc
    rw [edgePoint_swap hm]
    exact edgePoint_mem hS hbS hk (Nat.sub_le k m)

end FloerLinks.Detection
