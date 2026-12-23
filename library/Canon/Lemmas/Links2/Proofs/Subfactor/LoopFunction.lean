import Canon.Lemmas.Links2.AnnularTangle.GraphAction
import Canon.Lemmas.Subfactor.ADE.CupInsertion
import Mathlib.Algebra.BigOperators.Field

/-!
# Functions on the closed walks of a graph and its planar algebra

The proofs write the elements of the planar algebra of a finite graph without multiple edges as
functions on the closed walks, which are indexed by the integers modulo the length. Divided by a
product of weights of the vertices, such a function is an official element, a function on the loops
of the graph. On functions of this kind the insertions of cups and the products of a cap and a cup
of the proofs are the actions of the official annular tangles.

## Main definitions

* `Published2.Links.LoopFunction.loopFun`: the element of the planar algebra for a function on
  closed walks

## Main results

* `Published2.Links.LoopFunction.act_cup_loopFun`: cups
* `Published2.Links.LoopFunction.act_capCup_loopFun`: a cap, followed by a cup at the same place
-/

open ShadedPlanar BipartiteMultigraph Subfactor

namespace Published2.Links.LoopFunction

universe u

variable {V : Type u} {G : BipartiteMultigraph V} {μ : V → ℝ}

/-- The vertices of a row, read around a circle of length `n`. -/
def vertices (n : ℕ) (r : G.Row) (j : ZMod n) : V :=
  vertexAt r j.val

variable (μ) in
/-- The weight of a row: the weight of its first vertex times the square roots of the weights of the
vertices at which its edges start. -/
noncomputable def weight (r : G.Row) : ℝ :=
  μ r.1 * (r.2.map fun d => √(μ d.src)).prod

/-- Weights are positive. -/
theorem weight_pos (hμ : IsSpinVector μ) (r : G.Row) : 0 < weight μ r := by
  refine mul_pos (hμ _) (List.prod_pos ?_)
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact fun d _ => Real.sqrt_pos.2 (hμ _)

variable (μ) in
/-- A function on the closed walks as an element of the planar algebra of the graph. -/
noncomputable def loopFun {n : ℕ} (g : (ZMod n → V) → ℂ) {c : Colour} (l : G.Loop c) : ℂ :=
  g (vertices n l.1) / weight μ l.1

/-! ### The vertices of a row -/

/-- The first vertices of a row. -/
theorem vertexAt_append_left (v : V) {α : List G.Dart} (β : List G.Dart) {p : ℕ}
    (hp : p ≤ α.length) : vertexAt (v, α ++ β) p = vertexAt (v, α) p := by
  simp [vertexAt, List.take_append_of_le_length hp]

/-- The last vertices of a row. -/
theorem vertexAt_append_right (v : V) (α β : List G.Dart) (q : ℕ) :
    vertexAt (v, α ++ β) (α.length + q) = vertexAt (vertexAt (v, α) α.length, β) q := by
  simp only [vertexAt, List.take_length_add_append, List.take_length, List.getLast?_append]
  cases (β.take q).getLast? <;> rfl

/-- A path can be cut at every vertex. -/
theorem isPath_append_iff {v w : V} {α β : List G.Dart} :
    IsPath v (α ++ β) w ↔
      IsPath v α (vertexAt (v, α) α.length) ∧ IsPath (vertexAt (v, α) α.length) β w := by
  constructor
  · intro h
    induction α generalizing v with
    | nil => exact ⟨rfl, h⟩
    | cons d α ih =>
      have h1 := vertexAt_append_right v [d] α α.length
      rw [List.length_singleton, Nat.add_comm] at h1
      exact ⟨⟨h.1, h1 ▸ (ih h.2).1⟩, h1 ▸ (ih h.2).2⟩
  · exact fun h => h.1.append h.2

/-- The numbers of the vertices of a loop may be taken modulo its length. -/
theorem vertices_natCast {s : Bool} {m : ℕ} {r : G.Row} (h : G.IsLoop (s, m) r) {k : ℕ}
    (hk : k ≤ 2 * m) : vertices (2 * m) r k = vertexAt r k := by
  rcases hk.eq_or_lt with rfl | hk
  · rw [vertices, ZMod.natCast_self, ZMod.val_zero, ← h.2.1]
    exact (Checks.HalfTop.vertexAt_length_of_isPath h.2.2).symm
  · rw [vertices, ZMod.val_natCast_of_lt hk]

/-- An edge of a loop starts at the vertex with its number. -/
theorem vertices_length {s : Bool} {m : ℕ} {v : V} {α β : List G.Dart} {d : G.Dart}
    (h : G.IsLoop (s, m) (v, α ++ d :: β)) :
    vertices (2 * m) (v, α ++ d :: β) α.length = d.src :=
  (vertices_natCast h (by have := h.2.1; simp at this; omega)).trans
    (Checks.HalfTop.vertexAt_of_isPath h.2.2)

/-- An edge of a loop ends at the vertex after the one with its number. -/
theorem vertices_length_add_one {s : Bool} {m : ℕ} {v : V} {α β : List G.Dart} {d : G.Dart}
    (h : G.IsLoop (s, m) (v, α ++ d :: β)) :
    vertices (2 * m) (v, α ++ d :: β) (α.length + 1) = d.dst := by
  have := vertices_natCast h (k := α.length + 1) (by have := h.2.1; simp at this; omega)
  rw [Nat.cast_add, Nat.cast_one] at this
  exact this.trans (Checks.HalfTop.vertexAt_append_cons v α d β)

/-- The three vertices of two edges of a loop. -/
theorem vertices_two_edges {s : Bool} {m : ℕ} {v : V} {α β : List G.Dart} {d e : G.Dart}
    (h : G.IsLoop (s, m + 1) (v, α ++ d :: e :: β)) :
    vertices (2 * m + 2) (v, α ++ d :: e :: β) α.length = d.src ∧
      vertices (2 * m + 2) (v, α ++ d :: e :: β) (α.length + 1) = d.dst ∧
      vertices (2 * m + 2) (v, α ++ d :: e :: β) (α.length + 1 + 1) = e.dst := by
  refine ⟨vertices_length h, vertices_length_add_one h, ?_⟩
  have h' : G.IsLoop (s, m + 1) (v, (α ++ [d]) ++ e :: β) := by simpa using h
  have := vertices_length_add_one h'
  rw [List.append_assoc, List.length_append, List.length_singleton, Nat.cast_add,
    Nat.cast_one] at this
  exact this

/-- The vertices of a loop are a closed walk. -/
theorem isClosedWalk_vertices {s : Bool} {m : ℕ} [NeZero (2 * m)] {r : G.Row}
    (h : G.IsLoop (s, m) r) :
    CupInsertion.IsClosedWalk (fun v w => G.adj v w ≠ 0) (vertices (2 * m) r) := by
  intro j
  have hj := ZMod.val_lt j
  have h1 := vertices_natCast h hj.le
  have h2 := vertices_natCast h (k := j.val + 1) hj
  rw [ZMod.natCast_zmod_val] at h1
  rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at h2
  rw [h1, h2]
  obtain ⟨v, L⟩ := r
  have hL : j.val < L.length := hj.trans_eq h.2.1.symm
  have hp := h.2.2
  have h3 := List.take_append_drop j.val L
  rw [List.drop_eq_getElem_cons hL] at h3
  rw [← h3] at hp ⊢
  have h4 := Checks.HalfTop.vertexAt_of_isPath hp
  have h5 := Checks.HalfTop.vertexAt_append_cons v (L.take j.val) L[j.val] (L.drop (j.val + 1))
  rw [List.length_take_of_le hL.le] at h4 h5
  rw [h4, h5]
  exact (L[j.val].index.pos).ne'

/-- A loop with a backtrack. -/
theorem isLoop_backtrack_iff {s : Bool} {m : ℕ} {v : V} {α β : List G.Dart} {d : G.Dart} :
    G.IsLoop (s, m + 1) (v, α ++ d :: d.rev :: β) ↔
      G.IsLoop (s, m) (v, α ++ β) ∧ d.src = vertexAt (v, α) α.length := by
  simp only [IsLoop, isPath_append_iff, List.length_append, List.length_cons]
  constructor
  · rintro ⟨h1, h2, h3, h4, -, h5⟩
    exact ⟨⟨h1, by omega, h3, h4 ▸ h5⟩, h4⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    exact ⟨h1, by omega, h3, h5, rfl, (show d.rev.dst = _ from h5).symm ▸ h4⟩

/-- The vertices after a backtrack. -/
theorem vertexAt_backtrack {v : V} {α : List G.Dart} (β : List G.Dart) {d : G.Dart}
    (hd : d.src = vertexAt (v, α) α.length) (q : ℕ) :
    vertexAt (v, α ++ d :: d.rev :: β) (α.length + (2 + q)) =
      vertexAt (v, α ++ β) (α.length + q) := by
  rw [vertexAt_append_right, vertexAt_append_right, ← hd]
  exact vertexAt_append_right _ [d, d.rev] β q

/-- In a loop, an edge starts at the end of the path before it. -/
theorem src_eq_vertexAt {s : Bool} {m : ℕ} {v : V} {α β : List G.Dart} {d : G.Dart}
    (h : G.IsLoop (s, m) (v, α ++ d :: β)) : d.src = vertexAt (v, α) α.length :=
  (isPath_append_iff.1 h.2.2).2.1

/-- Leaving out a backtrack. -/
theorem vertices_backtrack {s : Bool} {m : ℕ} [NeZero (2 * m)] {v : V} {α β : List G.Dart}
    {d : G.Dart} (h : G.IsLoop (s, m) (v, α ++ β))
    (h' : G.IsLoop (s, m + 1) (v, α ++ d :: d.rev :: β))
    (x : ZMod (2 * m)) :
    vertices (2 * m + 2) (v, α ++ d :: d.rev :: β) (α.length + 1 + 1 + (x.val : ZMod (2 * m + 2))) =
      vertices (2 * m) (v, α ++ β) (x + α.length) := by
  have hx := ZMod.val_lt x
  have hl : α.length + β.length = 2 * m := by simpa using h.2.1
  rcases Nat.lt_or_ge (α.length + x.val) (2 * m) with hlt | hge
  · have e1 : (α.length + 1 + 1 + (x.val : ZMod (2 * m + 2)) : ZMod (2 * m + 2)) =
        ((α.length + (2 + x.val) : ℕ) : ZMod (2 * m + 2)) := by push_cast; ring
    have e2 : x + α.length = ((α.length + x.val : ℕ) : ZMod (2 * m)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, add_comm]
    rw [e1, e2, vertices_natCast h hlt.le, ← vertexAt_backtrack β (src_eq_vertexAt h')]
    exact vertices_natCast h' (by omega)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
    have e1 : (α.length + 1 + 1 + (x.val : ZMod (2 * m + 2)) : ZMod (2 * m + 2)) = (k : ℕ) := by
      have := congrArg (Nat.cast : ℕ → ZMod (2 * m + 2)) hk
      have h0 := ZMod.natCast_self (2 * m + 2)
      push_cast at this h0
      linear_combination this + h0
    have e2 : x + α.length = ((k : ℕ) : ZMod (2 * m)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (2 * m)) hk
      rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val] at this
      rw [← this, add_comm]
    have hkα : k ≤ α.length := by omega
    rw [e1, e2, vertices_natCast h (by omega), vertexAt_append_left v β hkα,
      ← vertexAt_append_left v (d :: d.rev :: β) hkα]
    exact vertices_natCast h' (by omega)

/-- The vertices of a row with a vertex inserted after the one with the number `i`, which is
repeated. -/
def insertVertex (n : ℕ) (r : G.Row) (i : ℕ) (b : V) (j : ZMod n) : V :=
  if j.val ≤ i then vertexAt r j.val else if j.val = i + 1 then b else vertexAt r (j.val - 2)

/-- The vertices of a row with a backtrack. -/
theorem vertices_eq_insertVertex {n : ℕ} {v : V} {α β : List G.Dart} {d : G.Dart}
    (hd : d.src = vertexAt (v, α) α.length) :
    vertices n (v, α ++ d :: d.rev :: β) = insertVertex n (v, α ++ β) α.length d.dst := by
  funext j
  rw [vertices, insertVertex]
  split_ifs with h1 h2
  · rw [vertexAt_append_left v _ h1, vertexAt_append_left v _ h1]
  · rw [h2]
    exact Checks.HalfTop.vertexAt_append_cons v α d _
  · obtain ⟨q, hq⟩ : ∃ q, j.val = α.length + (2 + q) := ⟨j.val - (α.length + 2), by omega⟩
    rw [hq, vertexAt_backtrack β hd]
    congr 1
    omega

/-- Another inserted vertex. -/
theorem update_insertVertex {n : ℕ} {r : G.Row} {i : ℕ} (hi : i + 1 < n) (b c : V) :
    Function.update (insertVertex n r i b) (i + 1) c = insertVertex n r i c := by
  have h : ((i : ZMod n) + 1).val = i + 1 := by
    rw [show (i : ZMod n) + 1 = ((i + 1 : ℕ) : ZMod n) by push_cast; rfl,
      ZMod.val_natCast_of_lt hi]
  funext j
  by_cases hj : j = i + 1
  · rw [hj, Function.update_self, insertVertex, h, if_neg (by omega), if_pos rfl]
  · rw [Function.update_of_ne hj, insertVertex, insertVertex]
    have : NeZero n := ⟨by omega⟩
    have h' : j.val ≠ i + 1 := fun h' => hj (by
      rw [← ZMod.natCast_zmod_val j, h', Nat.cast_add, Nat.cast_one])
    rw [if_neg h', if_neg h']

/-- The vertex before the inserted one. -/
theorem insertVertex_natCast {n : ℕ} {r : G.Row} {i : ℕ} (hi : i < n) (b : V) :
    insertVertex n r i b i = vertexAt r i := by
  rw [insertVertex, ZMod.val_natCast_of_lt hi, if_pos le_rfl]

/-- The inserted vertex. -/
theorem insertVertex_add_one {n : ℕ} {r : G.Row} {i : ℕ} (hi : i + 1 < n) (b : V) :
    insertVertex n r i b (i + 1) = b :=
  (congrFun (update_insertVertex hi b b) _).symm.trans (Function.update_self ..)

/-- A list of edges that is long enough has two edges after a given number of edges. -/
theorem exists_eq_append_cons_cons {L : List G.Dart} {i : ℕ} (hi : i + 2 ≤ L.length) :
    ∃ α d e β, L = α ++ d :: e :: β ∧ α.length = i := by
  refine ⟨L.take i, L[i], L[i + 1], L.drop (i + 2), ?_, List.length_take_of_le (by omega)⟩
  rw [← List.drop_eq_getElem_cons, ← List.drop_eq_getElem_cons, List.take_append_drop]

/-- The weight of a row with a backtrack. -/
theorem weight_backtrack (v : V) (α β : List G.Dart) (d : G.Dart) :
    weight μ (v, α ++ d :: d.rev :: β) = √(μ d.src) * √(μ d.dst) * weight μ (v, α ++ β) := by
  simp only [weight, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [show d.rev.src = d.dst from rfl]
  ring

/-- In a graph without multiple edges an edge from the end of an edge to its start is that edge, run
through backwards. -/
theorem eq_rev_iff (hG : ∀ v w, G.adj v w ≤ 1) {d e : G.Dart} (h : e.src = d.dst) :
    e = d.rev ↔ d.src = e.dst := by
  refine ⟨fun he => he ▸ rfl, fun he => ?_⟩
  obtain ⟨a, b, i⟩ := d
  obtain ⟨c, c', j⟩ := e
  obtain rfl : c = b := h
  obtain rfl : a = c' := he
  have := Fin.subsingleton_iff_le_one.2 (hG c a)
  exact congrArg (Dart.mk c a) (Subsingleton.elim _ _)

/-- The factor of a cup, with the weight of a loop with a backtrack. -/
theorem sqrt_div_mul_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℂ) (w : ℝ) :
    (√(b / a) : ℂ) * (x / w) = b * x / ((√a * √b * w : ℝ) : ℂ) := by
  have h : (b : ℂ) = (√b : ℂ) * √b := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hb.le]
  have ha' : (√a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 ha).ne'
  have hb' : (√b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hb).ne'
  rw [Real.sqrt_div hb.le, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul]
  conv_rhs => rw [h]
  field_simp

/-- The factor of a cap, with the weight of a loop with a backtrack. -/
theorem sqrt_div_mul_div' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℂ) (w : ℝ) :
    (√(b / a) : ℂ) * (x / ((√a * √b * w : ℝ) : ℂ)) = x / ((a * w : ℝ) : ℂ) := by
  have h : (a : ℂ) = (√a : ℂ) * √a := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha.le]
  have ha' : (√a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 ha).ne'
  have hb' : (√b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hb).ne'
  rw [Real.sqrt_div hb.le, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_mul, h]
  field_simp

variable [Fintype V] [DecidableEq V] (hμ : IsSpinVector μ) (hG : ∀ v w, G.adj v w ≤ 1)

include hG in
/-- **Cups.** For every function `g` on closed walks of positive even length, the insertion of a cup
after the vertex `i` in the proofs is the official action of the annular tangle with a cup between
the boundary points `i` and `i + 1`. The first reads the rest of a walk from the vertex `i`, the
second from the base point, so `g` is turned. -/
theorem act_cup_loopFun {s : Bool} {m : ℕ} [NeZero (2 * m)] (g : (ZMod (2 * m) → V) → ℂ) {i : ℕ}
    (hi : i < 2 * m + 1) :
    (G.planarAlgebra μ hμ).act (AnnularTangle.cup s m ⟨i, hi⟩)
        (fun _ => loopFun μ fun M : ZMod (2 * m) → V => g fun j => M (j + i)) =
      loopFun μ (CupInsertion.ins (fun v w => G.adj v w ≠ 0) μ g (i + 1)) := by
  classical
  funext ⟨(v, L), h⟩
  obtain ⟨α, d, e, β, rfl, rfl⟩ := exists_eq_append_cons_cons (L := L) (i := i)
    (by have := h.2.1; dsimp only at this; omega)
  have he : e.src = d.dst := (isPath_append_iff.1 h.2.2).2.2.1
  obtain ⟨hM0, hM1, hM2⟩ := vertices_two_edges h
  rw [AnnularTangle.act_cup _ _ hi]
  change _ = CupInsertion.ins _ μ g _ (vertices (2 * m + 2) (v, α ++ d :: e :: β)) / _
  rw [CupInsertion.ins, add_sub_cancel_right, hM0, hM1, hM2]
  by_cases hd : e = d.rev
  · subst hd
    have h0 : G.IsLoop (s, m) (v, α ++ β) :=
      ⟨h.1, AnnularTangle.length_of_isLoop h, isPath_append_iff.2
        ⟨(isPath_append_iff.1 h.2.2).1, (isPath_append_iff.1 h.2.2).2.1 ▸
          (isPath_append_iff.1 h.2.2).2.2.2⟩⟩
    rw [if_pos rfl, if_pos ⟨isClosedWalk_vertices (m := m + 1) h, rfl⟩,
      Checks.HalfTop.extend_of_isLoop _ h0, weight_backtrack]
    have hg : CupInsertion.del ((α.length : ZMod (2 * m + 2)) + 1)
        (vertices (2 * m + 2) (v, α ++ d :: d.rev :: β)) =
        fun j => vertices (2 * m) (v, α ++ β) (j + α.length) :=
      funext fun x => vertices_backtrack h0 h x
    rw [hg]
    exact sqrt_div_mul_div (hμ d.src) (hμ d.dst) _ _
  · rw [if_neg hd, if_neg fun h' => hd ((eq_rev_iff hG he).2 h'.2), zero_div]

omit [DecidableEq V] in
include hμ hG in
/-- The sum over the backtracks at a vertex of a loop. -/
theorem sum_backtrack {s : Bool} {m : ℕ} {v u : V} {α β : List G.Dart}
    (h : G.IsLoop (s, m) (v, α ++ β)) (hu : u = vertexAt (v, α) α.length)
    {F : (ZMod (2 * m + 2) → V) → ℂ}
    (hF : ∀ M, F M ≠ 0 → CupInsertion.IsClosedWalk (fun v w => G.adj v w ≠ 0) M) :
    ∑ e : Σ w, Fin (G.adj u w), (√(μ e.1 / μ u) : ℂ) * extend (c := (s, m + 1)) (loopFun μ F)
        (v, α ++ ⟨u, e.1, e.2⟩ :: Dart.rev ⟨u, e.1, e.2⟩ :: β) =
      (∑ b, F (insertVertex (2 * m + 2) (v, α ++ β) α.length b)) /
        ((μ u * weight μ (v, α ++ β) : ℝ) : ℂ) := by
  rw [Fintype.sum_sigma, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hl : α.length + β.length = 2 * m := by simpa using h.2.1
  rcases (Nat.le_one_iff_eq_zero_or_eq_one.1 (hG u b)) with hb | hb
  · have : IsEmpty (Fin (G.adj u b)) := by rw [hb]; infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty, eq_comm, div_eq_zero_iff]
    refine Or.inl (by_contra fun hne => ?_)
    have h1 := hF _ hne α.length
    rw [insertVertex_natCast (by omega), insertVertex_add_one (by omega),
      vertexAt_append_left v β le_rfl, ← hu] at h1
    exact h1 hb
  · have : Unique (Fin (G.adj u b)) := by rw [hb]; infer_instance
    rw [Fintype.sum_unique, Checks.HalfTop.extend_of_isLoop _ (isLoop_backtrack_iff.2 ⟨h, hu⟩)]
    change _ * (F (vertices (2 * m + 2) _) / _) = _
    rw [vertices_eq_insertVertex hu, weight_backtrack]
    exact sqrt_div_mul_div' (hμ u) (hμ b) _ _

include hG in
/-- **A cap and a cup.** For every function that vanishes off the closed walks of the graph, the
operator of the proofs at the vertex `i + 1` is the official action of the annular tangle with a cap
and a cup between the boundary points `i` and `i + 1`. -/
theorem act_capCup_loopFun {s : Bool} {m : ℕ} {F : (ZMod (2 * m + 2) → V) → ℂ}
    (hF : ∀ M, F M ≠ 0 → CupInsertion.IsClosedWalk (fun v w => G.adj v w ≠ 0) M) {i : ℕ}
    (hi : i < 2 * m + 1) :
    (G.planarAlgebra μ hμ).act (AnnularTangle.capCup s m ⟨i, hi⟩) (fun _ => loopFun μ F) =
      loopFun μ (CupInsertion.cupCap (fun v w => G.adj v w ≠ 0) μ (i + 1) F) := by
  classical
  funext ⟨(v, L), h⟩
  obtain ⟨α, d, e, β, rfl, rfl⟩ := exists_eq_append_cons_cons (L := L) (i := i)
    (by have := h.2.1; dsimp only at this; omega)
  have he : e.src = d.dst := (isPath_append_iff.1 h.2.2).2.2.1
  obtain ⟨hM0, hM1, hM2⟩ := vertices_two_edges h
  rw [AnnularTangle.act_capCup _ _ hi rfl]
  change _ = CupInsertion.cupCap _ μ _ _ (vertices (2 * m + 2) (v, α ++ d :: e :: β)) / _
  rw [CupInsertion.cupCap, add_sub_cancel_right, hM0, hM1, hM2]
  by_cases hd : e = d.rev
  · subst hd
    obtain ⟨h0, hu⟩ := isLoop_backtrack_iff.1 h
    rw [if_pos rfl, if_pos ⟨isClosedWalk_vertices (m := m + 1) h, rfl⟩,
      sum_backtrack hμ hG h0 hu hF, weight_backtrack, vertices_eq_insertVertex hu]
    have hi' : α.length + 1 < 2 * m + 2 := by omega
    simp only [update_insertVertex hi']
    have key := sqrt_div_mul_div (hμ d.src) (hμ d.dst)
      (∑ b, F (insertVertex (2 * m + 2) (v, α ++ β) α.length b)) (weight μ (v, α ++ β))
    rw [Complex.ofReal_div, div_mul_eq_mul_div, div_right_comm, ← key, Complex.ofReal_mul,
      mul_comm (μ d.src : ℂ), ← div_div, mul_div_assoc]
  · rw [if_neg hd, if_neg fun h' => hd ((eq_rev_iff hG he).2 h'.2), zero_div]

end Published2.Links.LoopFunction
