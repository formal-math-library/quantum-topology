import Canon.CombinatorialMap.Homology
import Canon.Lemmas.Links2.SameCycle
import Canon.Lemmas.Topology.TriangleGluing.Loop
import Mathlib.Data.Sym.Sym2

/-!
# The boundary of chains of edges in a closed gluing of triangles

For a closed gluing of triangles the proofs use the boundary map `ClosedTriangleGluing.boundaryOne`
of chains of edges with coefficients modulo 2.  It is the boundary map `CombinatorialMapB.boundary`
of a combinatorial map with the same vertices and edges.  If the gluing is oriented, the triangles
are the faces of this combinatorial map.

## Main definitions and results

* `Published2.Links.TriangleGluing.combinatorialMap`: the combinatorial map of an oriented gluing.
* `Published2.Links.TriangleGluing.boundaryOne_eq_boundary_combinatorialMap`: its boundary map.
* `Published2.Links.TriangleGluing.boundaryOne_eq_boundary`: the boundary map of any combinatorial
  map with the same vertices and edges.
* `Published2.Links.TriangleGluing.exists_hasGraph`: every gluing of finitely many triangles,
  oriented or not, has such a combinatorial map.
-/

open Finset Equiv

namespace Published2.Links.TriangleGluing

variable {α : Type} {L : ClosedTriangleGluing α} {σ : α → ℤˣ}

/-- Glued sides have the same two ends, as unordered pairs. -/
theorem ends_partner (L : ClosedTriangleGluing α) (s : α × Fin 3) :
    s(L.vertexAt ((L.partner s).1, (L.partner s).2 + 1),
      L.vertexAt ((L.partner s).1, (L.partner s).2 + 2)) =
      s(L.vertexAt (s.1, s.2 + 1), L.vertexAt (s.1, s.2 + 2)) := by
  obtain ⟨t, a⟩ := s
  have n1 : a ≠ a + 1 := by revert a; decide
  have n2 : a ≠ a + 2 := by revert a; decide
  rw [← L.vertexAt_map (t := t) n1, ← L.vertexAt_map (t := t) n2]
  have key : ∀ (π : Perm (Fin 3)) (a b : Fin 3), π a = b →
      (π (a + 1) = b + 1 ∧ π (a + 2) = b + 2) ∨ (π (a + 1) = b + 2 ∧ π (a + 2) = b + 1) := by
    decide
  rcases key _ _ _ (L.map_self (t, a)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Sym2.eq_swap]

/-- Sides that make one edge have the same two ends. -/
theorem ends_eq (L : ClosedTriangleGluing α) {s s' : α × Fin 3} (h : L.edgeOf s = L.edgeOf s') :
    s(L.vertexAt (s'.1, s'.2 + 1), L.vertexAt (s'.1, s'.2 + 2)) =
      s(L.vertexAt (s.1, s.2 + 1), L.vertexAt (s.1, s.2 + 2)) := by
  rcases L.edgeOf_eq_iff.1 h with rfl | rfl
  exacts [rfl, ends_partner L s]

/-- A combinatorial map with the vertices and edges of a closed gluing of triangles has the graph of
the gluing when each edge has the same two ends: the edge of the side `s` joins the corners
`s.2 + 1` and `s.2 + 2` of the triangle `s.1`. -/
def HasGraph {D F : Type*} [Finite D] (L : ClosedTriangleGluing α)
    (M : CombinatorialMapB D L.Vertex L.Edge F) : Prop :=
  ∀ d s, M.edge d = L.edgeOf s → s(M.vert d, M.vert (M.flip d)) =
    s(L.vertexAt (s.1, s.2 + 1), L.vertexAt (s.1, s.2 + 2))

/-- Let `M` be a combinatorial map with the vertices and edges of a closed gluing `L` of triangles,
in which every edge has the same ends as in `L`.  Then the boundary maps of chains of edges modulo 2
agree. -/
theorem boundaryOne_eq_boundary {D F : Type*} [Fintype D] [DecidableEq L.Vertex] [Fintype L.Edge]
    [DecidableEq L.Edge] {M : CombinatorialMapB D L.Vertex L.Edge F} (hM : HasGraph L M) :
    L.boundaryOne = M.boundary := by
  classical
  refine LinearMap.ext fun z => funext fun v => ?_
  simp only [ClosedTriangleGluing.boundaryOne, Fintype.linearCombination_apply,
    CombinatorialMapB.boundary, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_comm]
  congr 1
  obtain ⟨d, rfl⟩ := M.edge_surjective e
  have hfil : (univ.filter fun d' => M.vert d' = v ∧ M.edge d' = M.edge d) =
      ({d, M.flip d} : Finset D).filter fun d' => M.vert d' = v := by
    ext d'
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rw [and_comm, eq_comm (a := M.edge d'), M.edge_eq_iff]
  obtain ⟨s, hs⟩ := Quotient.exists_rep (M.edge d)
  have hends : L.edgeEnds (M.edge d) =
      Pi.single (M.vert d) 1 + Pi.single (M.vert (M.flip d)) 1 := by
    rw [← hs]
    change L.sideEnds s = _
    rcases Sym2.eq_iff.1 (hM d s hs.symm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, ClosedTriangleGluing.sideEnds]
    · rw [h1, h2, ClosedTriangleGluing.sideEnds, add_comm]
  rw [CombinatorialMapB.star, hfil, hends, card_filter, sum_pair (M.flip_ne d).symm]
  simp [Pi.single_apply, eq_comm]

/-- An orientation of a closed gluing of triangles: an orientation `σ t` of every triangle `t`,
where `1` stands for the cyclic order `0, 1, 2` of its corners, such that the orientations of any
two triangles agree across a common side.  This means that the bijection of the corners by which the
side is glued is odd when both triangles have the same sign, and even otherwise. -/
def IsOrientation (L : ClosedTriangleGluing α) (σ : α → ℤˣ) : Prop :=
  ∀ s, Perm.sign (L.map s) = -(σ s.1 * σ (L.partner s).1)

/-- One step round a triangle in the sense of an orientation. -/
def step (u : ℤˣ) : Fin 3 := if u = 1 then 1 else 2

/-- A side runs from the corner one step ahead of the opposite corner to the one a step behind.
Across an oriented gluing the end of a side is the start of its partner. -/
theorem map_end (h : IsOrientation L σ) (s : α × Fin 3) :
    L.map s (s.2 - step (σ s.1)) = (L.partner s).2 + step (σ (L.partner s).1) ∧
      L.map s (s.2 + step (σ s.1)) = (L.partner s).2 - step (σ (L.partner s).1) := by
  have key : ∀ (π : Perm (Fin 3)) (a b : Fin 3) (u v : ℤˣ), π a = b → Perm.sign π = -(u * v) →
      π (a - step u) = b + step v ∧ π (a + step u) = b - step v := by decide
  exact key _ _ _ _ _ (L.map_self s) (h s)

/-- The gluing of the sides as a permutation. -/
def partnerPerm (L : ClosedTriangleGluing α) : Perm (α × Fin 3) :=
  Function.Involutive.toPerm L.partner L.partner_partner

/-- The next side round a triangle. -/
def nextSide (σ : α → ℤˣ) : Perm (α × Fin 3) where
  toFun s := (s.1, s.2 + step (σ s.1))
  invFun s := (s.1, s.2 - step (σ s.1))
  left_inv s := by simp
  right_inv s := by simp

/-- The rotation of the sides about the vertex at which they start. -/
def rotation (L : ClosedTriangleGluing α) (σ : α → ℤˣ) : Perm (α × Fin 3) :=
  partnerPerm L * (nextSide σ)⁻¹

/-- The vertex at which a side starts. -/
def start (L : ClosedTriangleGluing α) (σ : α → ℤˣ) (s : α × Fin 3) : L.Vertex :=
  L.vertexAt (s.1, s.2 + step (σ s.1))

/-- Two steps back are one step ahead. -/
theorem sub_step (a : Fin 3) (u : ℤˣ) : a - step u - step u = a + step u := by
  revert a u; decide

/-- The partner of a side starts where the side ends. -/
theorem start_partner (h : IsOrientation L σ) (s : α × Fin 3) :
    start L σ (L.partner s) = L.vertexAt (s.1, s.2 - step (σ s.1)) := by
  have hne : s.2 ≠ s.2 - step (σ s.1) := by
    generalize s.2 = a
    generalize σ s.1 = u
    revert a u; decide
  rw [← L.vertexAt_map hne, start, ← (map_end h s).1]

/-- The rotation keeps the vertex at which a side starts. -/
theorem start_rotation (h : IsOrientation L σ) (s : α × Fin 3) :
    start L σ (rotation L σ s) = start L σ s := by
  refine (start_partner h (s.1, s.2 - step (σ s.1))).trans ?_
  rw [sub_step]
  rfl

/-- The sides that start at one vertex are those of one cycle of the rotation. -/
theorem start_eq_iff (h : IsOrientation L σ) (s s' : α × Fin 3) :
    start L σ s = start L σ s' ↔ (rotation L σ).SameCycle s s' := by
  refine ⟨fun e => ?_, apply_eq_of_sameCycle (start_rotation h)⟩
  have key : ∀ c d : α × Fin 3, Relation.EqvGen L.CornerGlued c d →
      (rotation L σ).SameCycle ((nextSide σ)⁻¹ c) ((nextSide σ)⁻¹ d) := by
    intro c d hcd
    induction hcd with
    | rel c d hcd =>
      obtain ⟨t, b⟩ := c
      obtain ⟨a, ha, rfl⟩ := hcd
      have hb : b = a + step (σ t) ∨ b = a - step (σ t) :=
        (by decide : ∀ (a b : Fin 3) (u : ℤˣ), a ≠ b → b = a + step u ∨ b = a - step u) a b _ ha
      have hinv : ∀ c : α × Fin 3, (nextSide σ)⁻¹ c = (c.1, c.2 - step (σ c.1)) := fun _ => rfl
      rcases hb with rfl | rfl
      · have h1 : (nextSide σ)⁻¹ (t, a + step (σ t)) = (t, a) :=
          (nextSide σ).symm_apply_apply (t, a)
        have h2 : (nextSide σ)⁻¹ ((L.partner (t, a)).1, L.map (t, a) (a + step (σ t))) =
            (rotation L σ)⁻¹ (t, a) := by
          rw [(map_end h (t, a)).2, hinv, sub_step]
          rfl
        rw [h1, h2]
        exact ⟨-1, by rw [zpow_neg_one]⟩
      · have h1 : (nextSide σ)⁻¹ ((L.partner (t, a)).1, L.map (t, a) (a - step (σ t))) =
            rotation L σ ((nextSide σ)⁻¹ (t, a - step (σ t))) := by
          rw [(map_end h (t, a)).1]
          refine ((nextSide σ).symm_apply_apply (L.partner (t, a))).trans ?_
          refine congrArg L.partner (Prod.ext rfl ?_)
          exact (by decide : ∀ (a : Fin 3) (u : ℤˣ), a = a - step u - step u - step u) a _
        rw [h1]
        exact Perm.sameCycle_apply_right.2 (.refl _ _)
    | refl c => exact .refl _ _
    | symm c d _ ih => exact ih.symm
    | trans c d e _ _ h1 h2 => exact h1.trans h2
  have := key _ _ (Quot.eqvGen_exact e)
  have hs : ∀ s : α × Fin 3, (nextSide σ)⁻¹ (s.1, s.2 + step (σ s.1)) = s :=
    fun s => (nextSide σ).symm_apply_apply s
  rwa [hs, hs] at this

/-- The combinatorial map of a closed oriented gluing `L` of finitely many triangles: its vertices
and edges are those of `L`, its faces the triangles, and its darts the sides of the triangles, each
run through in the sense of the orientation. -/
def combinatorialMap [Finite α] (h : IsOrientation L σ) :
    CombinatorialMapB (α × Fin 3) L.Vertex L.Edge α where
  rot := rotation L σ
  flip := partnerPerm L
  vert := start L σ
  edge := L.edgeOf
  face s := s.1
  flip_flip := L.partner_partner
  flip_ne := L.partner_ne
  vert_surjective v := by
    obtain ⟨c, rfl⟩ := L.exists_vertexAt v
    exact ⟨(nextSide σ)⁻¹ c, congrArg L.vertexAt ((nextSide σ).apply_symm_apply c)⟩
  edge_surjective := Quotient.exists_rep
  face_surjective t := ⟨(t, 0), rfl⟩
  vert_eq_iff := start_eq_iff h
  edge_eq_iff _ _ := L.edgeOf_eq_iff
  face_eq_iff s s' := by
    have hn : (rotation L σ)⁻¹ * partnerPerm L = nextSide σ := by
      rw [rotation, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    rw [hn]
    refine ⟨fun e => ?_, apply_eq_of_sameCycle (g := fun s : α × Fin 3 => s.1) fun _ => rfl⟩
    obtain ⟨t, a⟩ := s
    obtain ⟨t', b⟩ := s'
    obtain rfl : t = t' := e
    obtain h | h | h := (by decide : ∀ (a b : Fin 3) (u : ℤˣ),
      a = b ∨ a + step u = b ∨ a + step u + step u = b) a b (σ t)
    · exact ⟨0, Prod.ext rfl h⟩
    · exact ⟨1, Prod.ext rfl h⟩
    · exact ⟨2, Prod.ext rfl h⟩

/-- The combinatorial map of a closed oriented gluing has the graph of the gluing. -/
theorem hasGraph_combinatorialMap [Finite α] (h : IsOrientation L σ) :
    HasGraph L (combinatorialMap h) := by
  intro s s' hs
  refine Eq.trans ?_ (ends_eq L hs).symm
  change s(start L σ s, start L σ (L.partner s)) = _
  rw [start_partner h, start]
  rcases Int.units_eq_one_or (σ s.1) with hσ | hσ
  · rw [hσ, show s.2 - step 1 = s.2 + 2 by generalize s.2 = a; revert a; decide]
    rfl
  · rw [hσ, show s.2 - step (-1) = s.2 + 1 by generalize s.2 = a; revert a; decide, Sym2.eq_swap]
    rfl

/-- In a closed oriented gluing `L` of finitely many triangles the boundary map
`ClosedTriangleGluing.boundaryOne` of chains of edges is that of the combinatorial map of `L`. -/
theorem boundaryOne_eq_boundary_combinatorialMap [Fintype α] [DecidableEq L.Vertex]
    [Fintype L.Edge] [DecidableEq L.Edge] (h : IsOrientation L σ) :
    L.boundaryOne = (combinatorialMap h).boundary :=
  boundaryOne_eq_boundary (hasGraph_combinatorialMap h)

/-- Every closed gluing of finitely many triangles, oriented or not, has a combinatorial map on its
vertices and edges with the same graph. -/
theorem exists_hasGraph [Finite α] (L : ClosedTriangleGluing α) :
    ∃ (F : Type) (M : CombinatorialMapB (L.Edge × Bool) L.Vertex L.Edge F), HasGraph L M := by
  let vert : L.Edge × Bool → L.Vertex := fun d =>
    L.vertexAt (d.1.out.1, d.1.out.2 + if d.2 then 2 else 1)
  let flip : Perm (L.Edge × Bool) := Equiv.prodCongr (Equiv.refl _)
    (Function.Involutive.toPerm not Bool.not_not)
  obtain ⟨rot, hrot⟩ := exists_forall_eq_iff_sameCycle vert
  have hout : ∀ e : L.Edge, L.edgeOf e.out = e := Quotient.out_eq
  let M : CombinatorialMapB (L.Edge × Bool) L.Vertex L.Edge
      (Quotient (Perm.SameCycle.setoid (rot⁻¹ * flip))) :=
    { rot := rot
      flip := flip
      vert := vert
      edge := Prod.fst
      face := Quotient.mk _
      flip_flip := fun d => Prod.ext rfl (Bool.not_not d.2)
      flip_ne := fun d h => Bool.not_ne_self d.2 (congrArg Prod.snd h)
      vert_surjective := by
        intro v
        obtain ⟨⟨t, b⟩, rfl⟩ := L.exists_vertexAt v
        have hb : L.vertexAt (t, b) = L.vertexAt (t, b + 1 + 2) := by
          rw [show b + 1 + 2 = b by revert b; decide]
        have h := ends_eq L (hout (L.edgeOf (t, b + 1)))
        have hmem : L.vertexAt (t, b) ∈
            s(L.vertexAt (t, b + 1 + 1), L.vertexAt (t, b + 1 + 2)) := by simp [hb]
        rw [h, Sym2.mem_iff] at hmem
        rcases hmem with h | h
        · exact ⟨(L.edgeOf (t, b + 1), false), h.symm⟩
        · exact ⟨(L.edgeOf (t, b + 1), true), h.symm⟩
      edge_surjective := fun e => ⟨(e, false), rfl⟩
      face_surjective := Quotient.exists_rep
      vert_eq_iff := hrot
      edge_eq_iff := by
        rintro ⟨e, b⟩ ⟨e', b'⟩
        refine ⟨?_, fun h => h.elim (fun h => (congrArg Prod.fst h).symm) fun h =>
          (congrArg Prod.fst h).symm⟩
        rintro rfl
        cases b <;> cases b'
        exacts [.inl rfl, .inr rfl, .inr rfl, .inl rfl]
      face_eq_iff := fun d d' => Quotient.eq }
  refine ⟨_, M, ?_⟩
  rintro ⟨e, b⟩ s hs
  refine Eq.trans ?_ (ends_eq L ((hout e).trans hs)).symm
  cases b
  · rfl
  · exact Sym2.eq_swap

end Published2.Links.TriangleGluing
