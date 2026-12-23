import Canon.Geometry.Hyperbolic.FigureEight
import Canon.Topology.ThreeManifold.TuraevViro.Coloring

/-!
# The edges of the figure-eight gluing

The twelve edges of the two tetrahedra of `FigureEightKnot.gluing` fall into two classes of six
under the face pairings. The class of the edge `01` of the tetrahedron `0` holds the edges
`01`, `23`, `12` of the tetrahedron `0` and `03`, `12`, `13` of the tetrahedron `1`; the class of
the edge `02` holds the edges `02`, `13`, `03` of the tetrahedron `0` and `01`, `23`, `02` of the
tetrahedron `1`.
-/

namespace FigureEightKnot

open TuraevViro

/-- The class, `0` or `1`, of an edge of one of the two tetrahedra. -/
private def edgeClassIndex : Fin 2 → Sym2 (Fin 4) → Fin 2
  | 0, p => if p = s(0, 1) ∨ p = s(2, 3) ∨ p = s(1, 2) then 0 else 1
  | 1, p => if p = s(0, 3) ∨ p = s(1, 2) ∨ p = s(1, 3) then 0 else 1

/-- A face pairing of the figure-eight gluing sends an edge of the glued face to an edge of the same
class. -/
private lemma edgeClassIndex_map : ∀ (t : Fin 2) (a b c : Fin 4), c ≠ a → c ≠ b →
    edgeClassIndex (gluing.partner (t, c)).1 (Sym2.map (gluing.vertexMap (t, c)) s(a, b)) =
      edgeClassIndex t s(a, b) := by
  decide

/-- Edges of the two tetrahedra that are glued have the same class. -/
private lemma edgeClassIndex_glued (x y : Fin 2 × TetrahedronEdge) (h : gluing.EdgeGlued x y) :
    edgeClassIndex x.1 x.2.1 = edgeClassIndex y.1 y.2.1 := by
  obtain ⟨t, ⟨p, hp⟩⟩ := x
  obtain ⟨t', ⟨p', hp'⟩⟩ := y
  obtain ⟨c, hc, rfl, rfl⟩ := h
  induction p using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff, not_or] at hc
    exact (edgeClassIndex_map t a b c hc.1 hc.2).symm

/-- One face pairing on edges: the edge `ab` of the tetrahedron `0` is glued, along the face
opposite a third vertex `c`, to the edge `σ(a)σ(b)` of the tetrahedron `1`. -/
private lemma edge_step (c : Fin 4) {a b a' b' : Fin 4} (hab : a ≠ b := by decide)
    (hab' : a' ≠ b' := by decide) (hc : c ≠ a ∧ c ≠ b := by decide)
    (ha : gluing.vertexMap (0, c) a = a' := by decide)
    (hb : gluing.vertexMap (0, c) b = b' := by decide) :
    gluing.edge 0 a b hab = gluing.edge 1 a' b' hab' := by
  subst ha hb
  exact Quot.sound ⟨c, by simp [tetrahedronEdge, hc.1, hc.2], by decide +revert, rfl⟩

/-- The two ends of an edge may be named in either order. -/
private lemma edge_comm (t : Fin 2) (a b : Fin 4) (h : a ≠ b) :
    gluing.edge t a b h = gluing.edge t b a h.symm :=
  congrArg (fun e : TetrahedronEdge => (Quot.mk gluing.EdgeGlued (t, e) : gluing.Edge))
    (Subtype.ext Sym2.eq_swap)

/-- Every edge of the two tetrahedra is glued to the edge `01` or to the edge `02` of the
tetrahedron `0`, according to its class. -/
private lemma edge_eq_rep : ∀ (t : Fin 2) (a b : Fin 4) (h : a ≠ b),
    gluing.edge t a b h =
      if edgeClassIndex t s(a, b) = 0 then gluing.edge 0 0 1 else gluing.edge 0 0 2 := by
  have a112 : gluing.edge 1 1 2 = gluing.edge 0 0 1 := (edge_step 2).symm
  have a012 : gluing.edge 0 1 2 = gluing.edge 0 0 1 :=
    (edge_step 0 : gluing.edge 0 1 2 = gluing.edge 1 2 1).trans ((edge_comm 1 2 1 _).trans a112)
  have a103 : gluing.edge 1 0 3 = gluing.edge 0 0 1 :=
    (edge_comm 1 0 3 _).trans ((edge_step 3 : gluing.edge 0 1 2 = gluing.edge 1 3 0).symm.trans
      a012)
  have a023 : gluing.edge 0 2 3 = gluing.edge 0 0 1 :=
    (edge_step 1 : gluing.edge 0 2 3 = gluing.edge 1 0 3).trans a103
  have a113 : gluing.edge 1 1 3 = gluing.edge 0 0 1 := (edge_step 3).symm
  have b102 : gluing.edge 1 0 2 = gluing.edge 0 0 2 :=
    (edge_comm 1 0 2 _).trans (edge_step 1 : gluing.edge 0 0 2 = gluing.edge 1 2 0).symm
  have b013 : gluing.edge 0 1 3 = gluing.edge 0 0 2 :=
    (edge_step 2 : gluing.edge 0 1 3 = gluing.edge 1 2 0).trans ((edge_comm 1 2 0 _).trans b102)
  have b123 : gluing.edge 1 2 3 = gluing.edge 0 0 2 :=
    (edge_step 0 : gluing.edge 0 1 3 = gluing.edge 1 2 3).symm.trans b013
  have b003 : gluing.edge 0 0 3 = gluing.edge 0 0 2 :=
    (edge_step 1 : gluing.edge 0 0 3 = gluing.edge 1 2 3).trans b123
  have b101 : gluing.edge 1 0 1 = gluing.edge 0 0 2 :=
    (edge_comm 1 0 1 _).trans (edge_step 3 : gluing.edge 0 0 2 = gluing.edge 1 1 0).symm
  intro t a b h
  fin_cases t <;> fin_cases a <;> fin_cases b <;>
    first
    | exact absurd rfl h
    | rfl
    | exact a012
    | exact a023
    | exact a103
    | exact a112
    | exact a113
    | exact b003
    | exact b013
    | exact b101
    | exact b102
    | exact b123
    | exact (edge_comm _ _ _ _).trans rfl
    | exact (edge_comm _ _ _ _).trans a012
    | exact (edge_comm _ _ _ _).trans a023
    | exact (edge_comm _ _ _ _).trans a103
    | exact (edge_comm _ _ _ _).trans a112
    | exact (edge_comm _ _ _ _).trans a113
    | exact (edge_comm _ _ _ _).trans b003
    | exact (edge_comm _ _ _ _).trans b013
    | exact (edge_comm _ _ _ _).trans b101
    | exact (edge_comm _ _ _ _).trans b102
    | exact (edge_comm _ _ _ _).trans b123

/-- The edges of the two tetrahedra make at most two classes under the face pairings: every edge of
the glued complex is the class of the edge `01` or of the edge `02` of the tetrahedron `0`. -/
theorem edge_eq_or (e : gluing.Edge) : e = gluing.edge 0 0 1 ∨ e = gluing.edge 0 0 2 := by
  induction e using Quot.ind with
  | mk x =>
    obtain ⟨t, ⟨p, hp⟩⟩ := x
    induction p using Sym2.ind with
    | _ a b =>
      have h := edge_eq_rep t a b (Sym2.mk_isDiag_iff.not.1 hp)
      split_ifs at h
      exacts [Or.inl h, Or.inr h]

/-- An edge of one of the two tetrahedra lies in the class of the edge `01` of the tetrahedron `0`
exactly when it is one of the edges `01`, `23`, `12` of the tetrahedron `0` or `03`, `12`, `13` of
the tetrahedron `1`. -/
theorem mk_eq_edge_zero_one_iff (x : Fin 2 × TetrahedronEdge) :
    (Quot.mk gluing.EdgeGlued x : gluing.Edge) = gluing.edge 0 0 1 ↔
      x ∈ ({(0, tetrahedronEdge 0 1), (0, tetrahedronEdge 2 3), (0, tetrahedronEdge 1 2),
        (1, tetrahedronEdge 0 3), (1, tetrahedronEdge 1 2), (1, tetrahedronEdge 1 3)} :
          Finset (Fin 2 × TetrahedronEdge)) := by
  have key : ∀ x : Fin 2 × TetrahedronEdge, edgeClassIndex x.1 x.2.1 = 0 ↔
      x ∈ ({(0, tetrahedronEdge 0 1), (0, tetrahedronEdge 2 3), (0, tetrahedronEdge 1 2),
        (1, tetrahedronEdge 0 3), (1, tetrahedronEdge 1 2), (1, tetrahedronEdge 1 3)} :
          Finset (Fin 2 × TetrahedronEdge)) := by
    decide
  rw [← key]
  constructor
  · intro h
    exact congrArg (Quot.lift (fun y : Fin 2 × TetrahedronEdge => edgeClassIndex y.1 y.2.1)
      edgeClassIndex_glued) h
  · obtain ⟨t, ⟨p, hp⟩⟩ := x
    induction p using Sym2.ind with
    | _ a b =>
      intro h
      have h' := edge_eq_rep t a b (Sym2.mk_isDiag_iff.not.1 hp)
      rw [if_pos h] at h'
      exact h'

/-- An edge of one of the two tetrahedra lies in the class of the edge `02` of the tetrahedron `0`
exactly when it is one of the edges `02`, `13`, `03` of the tetrahedron `0` or `01`, `23`, `02` of
the tetrahedron `1`. -/
theorem mk_eq_edge_zero_two_iff (x : Fin 2 × TetrahedronEdge) :
    (Quot.mk gluing.EdgeGlued x : gluing.Edge) = gluing.edge 0 0 2 ↔
      x ∈ ({(0, tetrahedronEdge 0 2), (0, tetrahedronEdge 1 3), (0, tetrahedronEdge 0 3),
        (1, tetrahedronEdge 0 1), (1, tetrahedronEdge 2 3), (1, tetrahedronEdge 0 2)} :
          Finset (Fin 2 × TetrahedronEdge)) := by
  have key : ∀ x : Fin 2 × TetrahedronEdge, edgeClassIndex x.1 x.2.1 = 1 ↔
      x ∈ ({(0, tetrahedronEdge 0 2), (0, tetrahedronEdge 1 3), (0, tetrahedronEdge 0 3),
        (1, tetrahedronEdge 0 1), (1, tetrahedronEdge 2 3), (1, tetrahedronEdge 0 2)} :
          Finset (Fin 2 × TetrahedronEdge)) := by
    decide
  rw [← key]
  constructor
  · intro h
    exact congrArg (Quot.lift (fun y : Fin 2 × TetrahedronEdge => edgeClassIndex y.1 y.2.1)
      edgeClassIndex_glued) h
  · obtain ⟨t, ⟨p, hp⟩⟩ := x
    induction p using Sym2.ind with
    | _ a b =>
      intro h
      have h' := edge_eq_rep t a b (Sym2.mk_isDiag_iff.not.1 hp)
      rw [if_neg (by rw [show edgeClassIndex t s(a, b) = 1 from h]; decide)] at h'
      exact h'

/-- The two classes are different: the glued complex has exactly two edges. -/
theorem edge_zero_one_ne_edge_zero_two : gluing.edge 0 0 1 ≠ gluing.edge 0 0 2 := fun h =>
  absurd ((mk_eq_edge_zero_two_iff (0, tetrahedronEdge 0 1)).1 h) (by decide)

/-- A product over the class of the edge `01` of the tetrahedron `0` is a product of six factors,
one for each edge of the two tetrahedra in the class. -/
theorem prod_edge_zero_one {M : Type*} [CommMonoid M] (f : Fin 2 × TetrahedronEdge → M)
    [DecidablePred fun x : Fin 2 × TetrahedronEdge =>
      (Quot.mk gluing.EdgeGlued x : gluing.Edge) = gluing.edge 0 0 1] :
    ∏ x ∈ Finset.univ.filter fun x : Fin 2 × TetrahedronEdge =>
        (Quot.mk gluing.EdgeGlued x : gluing.Edge) = gluing.edge 0 0 1, f x =
      f (0, tetrahedronEdge 0 1) * f (0, tetrahedronEdge 2 3) * f (0, tetrahedronEdge 1 2) *
        f (1, tetrahedronEdge 0 3) * f (1, tetrahedronEdge 1 2) * f (1, tetrahedronEdge 1 3) := by
  refine (Finset.prod_congr (s₂ := {(0, tetrahedronEdge 0 1), (0, tetrahedronEdge 2 3),
      (0, tetrahedronEdge 1 2), (1, tetrahedronEdge 0 3), (1, tetrahedronEdge 1 2),
      (1, tetrahedronEdge 1 3)}) (Finset.ext fun x => ?_) fun _ _ => rfl).trans ?_
  · rw [Finset.mem_filter, mk_eq_edge_zero_one_iff]
    simp
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [mul_assoc]

/-- A product over the class of the edge `02` of the tetrahedron `0` is a product of six factors,
one for each edge of the two tetrahedra in the class. -/
theorem prod_edge_zero_two {M : Type*} [CommMonoid M] (f : Fin 2 × TetrahedronEdge → M)
    [DecidablePred fun x : Fin 2 × TetrahedronEdge =>
      (Quot.mk gluing.EdgeGlued x : gluing.Edge) = gluing.edge 0 0 2] :
    ∏ x ∈ Finset.univ.filter fun x : Fin 2 × TetrahedronEdge =>
        (Quot.mk gluing.EdgeGlued x : gluing.Edge) = gluing.edge 0 0 2, f x =
      f (0, tetrahedronEdge 0 2) * f (0, tetrahedronEdge 1 3) * f (0, tetrahedronEdge 0 3) *
        f (1, tetrahedronEdge 0 1) * f (1, tetrahedronEdge 2 3) * f (1, tetrahedronEdge 0 2) := by
  refine (Finset.prod_congr (s₂ := {(0, tetrahedronEdge 0 2), (0, tetrahedronEdge 1 3),
      (0, tetrahedronEdge 0 3), (1, tetrahedronEdge 0 1), (1, tetrahedronEdge 2 3),
      (1, tetrahedronEdge 0 2)}) (Finset.ext fun x => ?_) fun _ _ => rfl).trans ?_
  · rw [Finset.mem_filter, mk_eq_edge_zero_two_iff]
    simp
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [mul_assoc]

end FigureEightKnot
