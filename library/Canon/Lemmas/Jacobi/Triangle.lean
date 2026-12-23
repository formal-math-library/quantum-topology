import Canon.Lemmas.Jacobi.EpsilonWeight

/-!
# The triangle with three legs and the tetrahedron

The triangle, three trivalent vertices joined in a cycle and carrying one leg each, is connected,
and a permutation of its legs multiplies its class by the sign of the permutation. Inserting the
triangle at a vertex of the theta graph gives the tetrahedron, whose class does not vanish in
characteristic zero. An element of a space of diagrams that changes sign under every
transposition of the legs is multiplied by the sign under every permutation of the legs.
-/

noncomputable section

namespace Jacobi

open Equiv

namespace Space

variable {R : Type*} [CommRing R] {L : Type*} [DecidableEq L]

/-- Renaming the legs along the identity does nothing. -/
theorem relabelLegs_refl (x : Space R L) : Space.relabelLegs R (Equiv.refl L) x = x := by
  have h : Space.relabelLegs R (Equiv.refl L) = LinearMap.id :=
    Space.hom_ext fun n D => by
      rw [Space.relabelLegs_of, LinearMap.id_apply, Diagram.relabelLegs, Diagram.legEquiv,
        Equiv.sumCongr_refl, Diagram.map_refl]
  rw [h, LinearMap.id_apply]

/-- An element that changes sign under every transposition of the legs is multiplied by the
sign of the permutation under every permutation of the legs. -/
theorem relabelLegs_eq_sign_smul [Fintype L] {x : Space R L}
    (h : ∀ i j : L, i ≠ j → Space.relabelLegs R (swap i j) x = -x) (σ : Perm L) :
    Space.relabelLegs R σ x = Perm.sign σ • x := by
  induction σ using Perm.swap_induction_on with
  | one =>
    rw [Perm.sign_one, one_smul]
    exact relabelLegs_refl x
  | swap_mul f i j hij ih =>
    have e : Space.relabelLegs R (swap i j * f) x =
        Space.relabelLegs R (swap i j) (Space.relabelLegs R f x) :=
      (relabelLegs_relabelLegs f (swap i j) x).symm
    rw [e, ih, map_zsmul_unit, h i j hij, Perm.sign_mul, Perm.sign_swap hij, mul_smul,
      Units.neg_smul, one_smul, smul_neg]

end Space

namespace Diagram

/-- The pairing of the triangle. -/
def triangleFun : HalfEdge (Fin 3) (Fin 3) → HalfEdge (Fin 3) (Fin 3)
  | Sum.inl (w, 0) => Sum.inr w
  | Sum.inl (w, 1) => Sum.inl (w + 1, 2)
  | Sum.inl (w, 2) => Sum.inl (w - 1, 1)
  | Sum.inr l => Sum.inl (l, 0)

/-- The pairing of the triangle is an involution. -/
theorem triangleFun_involutive : Function.Involutive triangleFun := by
  intro x; revert x; decide

/-- The triangle: three trivalent vertices joined in a cycle, the vertex `w` carrying the leg
`w`; at the vertex `w` the cyclic order is the leg, the edge to the vertex `w + 1`, the edge to
the vertex `w - 1`. -/
def triangle : Diagram (Fin 3) (Fin 3) where
  pair := triangleFun_involutive.toPerm
  pair_pair := triangleFun_involutive
  pair_ne := by decide

/-- Every leg of the triangle is on a trivalent vertex. -/
theorem triangle_legsOnVertices : triangle.LegsOnVertices :=
  fun l => ⟨(l, 0), rfl⟩

/-- The triangle is connected. -/
theorem triangle_connected : triangle.Connected := by
  have h1 : ∀ w : Fin 3, triangle.Linked (Sum.inl w) (Sum.inl (w + 1)) := fun w =>
    Relation.ReflTransGen.single ⟨Sum.inl (w, 1), rfl, rfl⟩
  have h2 : ∀ l : Fin 3, triangle.Linked (Sum.inl l) (Sum.inr l) := fun l =>
    Relation.ReflTransGen.single ⟨Sum.inl (l, 0), rfl, rfl⟩
  have key : ∀ a : Fin 3 ⊕ Fin 3, triangle.Linked (Sum.inl 0) a := by
    have hv : ∀ w : Fin 3, triangle.Linked (Sum.inl 0) (Sum.inl w) := by
      intro w
      fin_cases w
      · exact Linked.refl _ _
      · exact h1 0
      · exact (h1 0).trans (h1 1)
    rintro (w | l)
    · exact hv w
    · exact (hv l).trans (h2 l)
  exact ⟨⟨Sum.inl 0⟩, fun a b => (key a).symm.trans (key b)⟩

/-- The triangle with two legs exchanged is, after the same exchange of its vertices, the
triangle with the two edges exchanged at each of its three vertices. -/
theorem triangle_relabelLegs_swap {i j : Fin 3} (hij : i ≠ j) :
    (triangle.relabelLegs (swap i j)).relabel (swap i j) =
      ((triangle.conj (swap (Sum.inl (0, 1)) (Sum.inl (0, 2)))).conj
        (swap (Sum.inl (1, 1)) (Sum.inl (1, 2)))).conj
          (swap (Sum.inl (2, 1)) (Sum.inl (2, 2))) := by
  have key : ∀ i j : Fin 3, i ≠ j → ∀ x : HalfEdge (Fin 3) (Fin 3),
      ((triangle.relabelLegs (swap i j)).relabel (swap i j)).pair x =
        (((triangle.conj (swap (Sum.inl (0, 1)) (Sum.inl (0, 2)))).conj
          (swap (Sum.inl (1, 1)) (Sum.inl (1, 2)))).conj
            (swap (Sum.inl (2, 1)) (Sum.inl (2, 2)))).pair x := by
    decide
  exact Diagram.ext (key i j hij)

variable (R : Type*) [CommRing R]

/-- Exchanging two legs changes the sign of the class of the triangle. -/
theorem relabelLegs_swap_triangle_cls {i j : Fin 3} (hij : i ≠ j) :
    Space.relabelLegs R (swap i j) (triangle.cls R) = - triangle.cls R := by
  rw [← cls_relabelLegs, ← cls_relabel _ (swap i j), triangle_relabelLegs_swap hij,
    cls_swap_slots _ _ (by decide), cls_swap_slots _ _ (by decide),
    cls_swap_slots _ _ (by decide), neg_neg]

/-- A permutation of the legs multiplies the class of the triangle by its sign. -/
theorem relabelLegs_triangle_cls (σ : Perm (Fin 3)) :
    Space.relabelLegs R σ (triangle.cls R) = Perm.sign σ • triangle.cls R :=
  Space.relabelLegs_eq_sign_smul (fun _ _ hij => relabelLegs_swap_triangle_cls R hij) σ

/-- The edges of the triangle, as a colouring of its half-edges: the legs are the edges `0`,
`1`, `2`. -/
def triangleEdge : HalfEdge (Fin 3) (Fin 3) → Fin 6
  | Sum.inl (w, i) => ![![0, 3, 5], ![1, 4, 3], ![2, 5, 4]] w i
  | Sum.inr l => ![0, 1, 2] l

/-- The state sum of the alternating tensor on the triangle whose legs carry the colours `0`,
`1`, `2` in their order. -/
theorem stateSum_epsilonInt_triangle :
    triangle.stateSum epsilonInt (fun l : Fin 3 => l) = -1 := by
  rw [stateSum_eq_sum_comp epsilonInt triangle _ triangleEdge (by decide) (by decide)]
  have hl (k : Fin 6 → Fin 3) : (∀ l, k (triangleEdge (Sum.inr l)) = l) ↔
      k 0 = 0 ∧ k 1 = 1 ∧ k 2 = 2 :=
    ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h => Fin.forall_fin_succ.2 ⟨h.1, Fin.forall_fin_two.2 h.2⟩⟩
  have h (k : Fin 6 → Fin 3) : vertexProd epsilonInt (k ∘ triangleEdge) =
      epsilonInt (k 0) (k 3) (k 5) * epsilonInt (k 1) (k 4) (k 3) *
        epsilonInt (k 2) (k 5) (k 4) := Fin.prod_univ_three _
  simp only [hl, h, sum_fin_succ_fun, sum_fin_zero_fun]
  change ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, (if a = 0 ∧ b = 1 ∧ c = 2 then
    epsilonInt a d f * epsilonInt b e d * epsilonInt c f e else 0) = -1
  decide

/-- The class of the triangle does not vanish over a nontrivial ring. -/
theorem cls_triangle_ne_zero [Nontrivial R] : triangle.cls R ≠ 0 := by
  intro h
  have h1 := Space.epsilonWeight_cls R (fun l : Fin 3 => l) triangle
  rw [h, map_zero, stateSum_epsilonInt_triangle] at h1
  norm_num at h1

/-- The pairing of the tetrahedron. -/
def tetrahedronFun : HalfEdge (Fin 4) Empty → HalfEdge (Fin 4) Empty
  | Sum.inl (v, i) =>
    Sum.inl (![![(3, 0), (1, 2), (2, 1)], ![(3, 2), (2, 2), (0, 1)], ![(3, 1), (0, 2), (1, 1)],
      ![(0, 0), (2, 0), (1, 0)]] v i)
  | Sum.inr e => Sum.inr e

/-- The pairing of the tetrahedron is an involution. -/
theorem tetrahedronFun_involutive : Function.Involutive tetrahedronFun := by
  intro x; revert x; decide

/-- The tetrahedron: four trivalent vertices, any two of them joined by an edge. The vertices
`0`, `1`, `2` form a triangle as in `triangle`, and their first half-edges go to the vertex
`3`. -/
def tetrahedron : Diagram (Fin 4) Empty where
  pair := tetrahedronFun_involutive.toPerm
  pair_pair := tetrahedronFun_involutive
  pair_ne := by decide

/-- The vertices of the theta graph with the triangle inserted at its first vertex, numbered:
the vertices of the triangle keep their numbers and the second vertex of the theta graph
becomes the vertex `3`. -/
def tetrahedronVertexEquiv : Fin 3 ⊕ {u : Fin 2 // u ≠ 0} ≃ Fin 4 where
  toFun := Sum.elim Fin.castSucc fun _ => 3
  invFun v := if h : (v : ℕ) < 3 then Sum.inl ⟨v, h⟩ else Sum.inr ⟨1, by decide⟩
  left_inv := by decide
  right_inv := by decide

/-- The theta graph with the triangle inserted at its first vertex is the tetrahedron. -/
theorem theta_replaceVertex_triangle :
    (theta.replaceVertex 0 triangle triangle_legsOnVertices).relabel tetrahedronVertexEquiv =
      tetrahedron := by
  have key : ∀ x : HalfEdge (Fin 4) Empty,
      ((theta.replaceVertex 0 triangle triangle_legsOnVertices).relabel
        tetrahedronVertexEquiv).pair x = tetrahedron.pair x := by
    decide
  exact Diagram.ext key

/-- The edges of the tetrahedron, as a colouring of its half-edges. -/
def tetrahedronEdge : HalfEdge (Fin 4) Empty → Fin 6
  | Sum.inl (v, i) => ![![0, 3, 5], ![1, 4, 3], ![2, 5, 4], ![0, 2, 1]] v i
  | Sum.inr e => e.elim

/-- The state sum of the alternating tensor on the tetrahedron. -/
theorem stateSum_epsilonInt_tetrahedron (c : Empty → Fin 3) :
    tetrahedron.stateSum epsilonInt c = 6 := by
  rw [stateSum_eq_sum_comp epsilonInt tetrahedron c tetrahedronEdge (by decide) (by decide)]
  have h (k : Fin 6 → Fin 3) : vertexProd epsilonInt (k ∘ tetrahedronEdge) =
      epsilonInt (k 0) (k 3) (k 5) * epsilonInt (k 1) (k 4) (k 3) * epsilonInt (k 2) (k 5) (k 4) *
        epsilonInt (k 0) (k 2) (k 1) := Fin.prod_univ_four _
  simp only [h, sum_fin_succ_fun, sum_fin_zero_fun, IsEmpty.forall_iff, if_true]
  change ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, epsilonInt a d f * epsilonInt b e d * epsilonInt c f e *
    epsilonInt a c b = 6
  decide

/-- The class of the tetrahedron does not vanish in characteristic zero. -/
theorem cls_tetrahedron_ne_zero [CharZero R] : tetrahedron.cls R ≠ 0 := by
  intro h
  have h1 := Space.epsilonWeight_cls R (fun e : Empty => e.elim) tetrahedron
  rw [h, map_zero, stateSum_epsilonInt_tetrahedron] at h1
  norm_num at h1

end Diagram

end Jacobi
