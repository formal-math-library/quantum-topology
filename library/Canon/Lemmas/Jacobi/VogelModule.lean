import Canon.Lemmas.Jacobi.VogelRing
import Canon.Lemmas.Jacobi.Sum
import Canon.Jacobi.ConnectedSum

/-!
# The connected sum is bilinear over Vogel's `Λ`

Inserting at a vertex of the first summand of a disjoint union is inserting in that summand, and
likewise for the connected sum: the insertion at a vertex of the first of two diagrams commutes
with the connected sum along half-edges, the half-edge of the first diagram being replaced by its
end.

Inserting an element at a vertex of the first of two connected closed diagrams and then taking
the connected sum is the same as inserting it at that vertex of the connected sum. Hence the
action of `Λ` on the space of closed diagrams commutes with the connected sum in each argument.
-/

noncomputable section

namespace Jacobi

open Equiv

namespace Diagram

variable {V W Z L M : Type*}

/-- The vertices of an insertion in the first summand of a disjoint union, listed in two ways. -/
def sumInsertEquiv (v : V) (W Z : Type*) :
    Z ⊕ {a : V ⊕ W // a ≠ Sum.inl v} ≃ (Z ⊕ {u : V // u ≠ v}) ⊕ W where
  toFun
    | Sum.inl z => Sum.inl (Sum.inl z)
    | Sum.inr ⟨Sum.inl u, h⟩ => Sum.inl (Sum.inr ⟨u, fun hu => h (by rw [hu])⟩)
    | Sum.inr ⟨Sum.inr w, _⟩ => Sum.inr w
  invFun
    | Sum.inl (Sum.inl z) => Sum.inl z
    | Sum.inl (Sum.inr u) => Sum.inr ⟨Sum.inl u.1, fun h => u.2 (Sum.inl_injective h)⟩
    | Sum.inr w => Sum.inr ⟨Sum.inr w, by simp⟩
  left_inv := by rintro (z | ⟨u | w, h⟩) <;> rfl
  right_inv := by rintro ((z | u) | w) <;> rfl

variable [DecidableEq V] [DecidableEq W]

/-- The end of a half-edge of the first summand, in the insertion in the disjoint union. -/
theorem sumInsert_end_inl (v : V) {U : Diagram Z (Fin 3)} (hU : U.LegsOnVertices)
    (x' : HalfEdge (Z ⊕ {a : V ⊕ W // a ≠ Sum.inl v}) (L ⊕ M))
    (x0 : HalfEdge (Z ⊕ {u : V // u ≠ v}) L) (s : HalfEdge V L) :
    vertexEquiv (L ⊕ M) (sumInsertEquiv v W Z)
        (replaceVertexEnd (Sum.inl v) U x' (sumEquiv V W L M (Sum.inl s))) =
      sumEquiv _ W L M (Sum.inl (replaceVertexEnd v U x0 s)) := by
  rcases s with ⟨u, k⟩ | l
  · by_cases hu : u = v
    · subst hu
      obtain ⟨⟨z, j⟩, hk⟩ := hU k
      rw [sumEquiv_inl_inl, replaceVertexEnd_self _ _ _ hk, replaceVertexEnd_self _ _ _ hk]
      rfl
    · rw [sumEquiv_inl_inl, replaceVertexEnd_of_ne _ _ _ (fun h => hu (Sum.inl_injective h)),
        replaceVertexEnd_of_ne _ _ _ hu]
      rfl
  · rfl

/-- The end of a half-edge of the second summand, in the insertion in the disjoint union. -/
theorem sumInsert_end_inr (v : V) (U : Diagram Z (Fin 3))
    (x' : HalfEdge (Z ⊕ {a : V ⊕ W // a ≠ Sum.inl v}) (L ⊕ M)) (s : HalfEdge W M) :
    vertexEquiv (L ⊕ M) (sumInsertEquiv v W Z)
        (replaceVertexEnd (Sum.inl v) U x' (sumEquiv V W L M (Sum.inr s))) =
      sumEquiv _ W L M (Sum.inr s) := by
  rcases s with ⟨w, k⟩ | m
  · rw [sumEquiv_inr_inl, replaceVertexEnd_of_ne _ _ _ (by simp)]
    rfl
  · rfl

/-- Inserting at a vertex of the first summand of a disjoint union is inserting in that
summand. -/
theorem sum_replaceVertex (D : Diagram V L) (E : Diagram W M) (v : V) {U : Diagram Z (Fin 3)}
    (hU : U.LegsOnVertices) :
    ((D.sum E).replaceVertex (Sum.inl v) U hU).relabel (sumInsertEquiv v W Z) =
      (D.replaceVertex v U hU).sum E := by
  obtain ⟨⟨z0, j0⟩, -⟩ := hU 0
  set x0 : HalfEdge (Z ⊕ {u : V // u ≠ v}) L := Sum.inl (Sum.inl z0, j0) with hx0
  have key : (D.sum E).replaceVertex (Sum.inl v) U hU =
      ((D.replaceVertex v U hU).sum E).relabel (sumInsertEquiv v W Z).symm := by
    symm
    refine eq_replaceVertex _ (Sum.inl v) hU _ (fun x' t => ?_) (fun z j z' j' h => ?_)
    · obtain ⟨t, rfl⟩ := (sumEquiv V W L M).surjective t
      rw [relabel, map_pair, vertexEquiv_symm, Equiv.symm_symm, ← Equiv.eq_symm_apply,
        vertexEquiv_symm, Equiv.symm_symm]
      rcases t with s | s
      · rw [sumInsert_end_inl v hU x' x0, sum_pair_inl, sum_pair_inl,
          sumInsert_end_inl v hU x' x0, replaceVertex_pair_replaceVertexEnd D v hU x0 x0]
      · rw [sumInsert_end_inr, sum_pair_inr, sum_pair_inr, sumInsert_end_inr]
    · have h1 := map_pair_apply (vertexEquiv (L ⊕ M) (sumInsertEquiv v W Z).symm)
        ((D.replaceVertex v U hU).sum E) (sumEquiv _ W L M (Sum.inl (Sum.inl (Sum.inl z, j))))
      rw [sum_pair_inl, replaceVertex_pair_of_vertex D v hU h] at h1
      exact h1
  rw [key, relabel_relabel, Equiv.symm_trans_self, relabel_refl]

variable [DecidableEq Z] [DecidableEq L] [DecidableEq M]

/-- Insertion at a vertex of the first of two diagrams commutes with their connected sum: the
half-edge of the first diagram along which the sum is taken is replaced by its end. -/
theorem connSum_replaceVertex (D : Diagram V L) (E : Diagram W M) (v : V) {U : Diagram Z (Fin 3)}
    (hU : U.LegsOnVertices) (x0 : HalfEdge (Z ⊕ {u : V // u ≠ v}) L) (x : HalfEdge V L)
    (y : HalfEdge W M) :
    ((D.connSum E x y).replaceVertex (Sum.inl v) U hU).relabel (sumInsertEquiv v W Z) =
      (D.replaceVertex v U hU).connSum E (replaceVertexEnd v U x0 x) y := by
  obtain ⟨⟨z0, j0⟩, -⟩ := hU 0
  rw [connSum, replaceVertex_conj_swap (D.sum E) (Sum.inl v) hU (Sum.inl (Sum.inl z0, j0)),
    relabel_conj_swap, sum_replaceVertex, sumInsert_end_inl v hU _ x0, sumInsert_end_inr, connSum]

end Diagram

end Jacobi

namespace Jacobi

open Diagram

section general

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- The connected sum of the insertion of an element of the connected part at a vertex of `D`
with `E` is the insertion at that vertex of the connected sum of `D` and `E`. -/
theorem connSumMap_insertAt {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {D : Diagram V Empty} {E : Diagram W Empty} (hD : D.Connected)
    (hE : E.Connected) (v : V) (x : HalfEdge V Empty) (y : HalfEdge W Empty)
    {w : Space R (Fin 3)} (hw : w ∈ connSubmodule R (Fin 3)) :
    connSumMap R (D.insertAt R v w) (E.cls R) =
      Space.relabelLegs R (Equiv.sumEmpty Empty Empty)
        ((D.connSum E x y).insertAt R (Sum.inl v) w) := by
  refine Submodule.span_induction
    (p := fun w _ => connSumMap R (D.insertAt R v w) (E.cls R) =
      Space.relabelLegs R (Equiv.sumEmpty Empty Empty)
        ((D.connSum E x y).insertAt R (Sum.inl v) w)) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨k, U, hU, rfl⟩
    have hL := hU.legsOnVertices
    obtain ⟨⟨z0, j0⟩, -⟩ := hL 0
    rw [insertAt_of, insertAt_of, insertCls_of_legsOnVertices D v hL,
      insertCls_of_legsOnVertices _ _ hL,
      connSumMap_cls_cls R (hD.replaceVertex v hU) hE
        (replaceVertexEnd v U (Sum.inl (Sum.inl z0, j0)) x) y,
      ← connSum_replaceVertex D E v hL (Sum.inl (Sum.inl z0, j0)) x y, cls_relabel]
  · simp
  · intro a b _ _ ha hb
    simp only [map_add, LinearMap.add_apply, ha, hb]
  · intro r a _ ha
    simp only [map_smul, LinearMap.smul_apply, ha]

end general

namespace Lambda

/-- The action of `Λ` commutes with the connected sum, on the classes of two diagrams. -/
theorem act_connSumMap_of (u : Lambda) (n : ℕ) (D : Diagram (Fin n) Empty) (m : ℕ)
    (E : Diagram (Fin m) Empty) :
    act Empty u (connSumMap ℚ (Space.of ℚ n D) (Space.of ℚ m E)) =
      connSumMap ℚ (act Empty u (Space.of ℚ n D)) (Space.of ℚ m E) := by
  by_cases hD : D.Connected
  swap
  · rw [connSumMap_of_not_connected_left ℚ hD, map_zero, act_of_not_connected _ _ _ hD, map_zero,
      LinearMap.zero_apply]
  by_cases hE : E.Connected
  swap
  · rw [connSumMap_of_not_connected_right ℚ hE, connSumMap_of_not_connected_right ℚ hE, map_zero]
  obtain ⟨v⟩ := nonempty_of_connected_empty hD
  obtain ⟨y⟩ := hE.nonempty_halfEdge
  by_cases hC : (D.connSum E (Sum.inl (v, 0)) y).Connected
  · rw [← cls_fin n D, ← cls_fin m E, act_cls u D hD v,
      connSumMap_insertAt hD hE v (Sum.inl (v, 0)) y (val_mem_conn u),
      connSumMap_cls_cls ℚ hD hE (Sum.inl (v, 0)) y, ← relabelLegs_act,
      act_cls u _ hC (Sum.inl v)]
  · have h0 : Space.of ℚ n D = 0 := by
      rw [← cls_fin]
      exact cls_eq_zero_of_connSum_not_connected hD hE (Sum.inl (v, 0)) y hC
    simp only [h0, map_zero, LinearMap.zero_apply]

/-- The action of `Λ` commutes with the connected sum in the first argument. -/
theorem act_connSumMap (u : Lambda) (a b : Space ℚ Empty) :
    act Empty u (connSumMap ℚ a b) = connSumMap ℚ (act Empty u a) b := by
  induction a using Space.induction_on with
  | h0 => simp
  | hadd a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | hof n D =>
    induction b using Space.induction_on with
    | h0 => simp
    | hadd b b' hb hb' => simp only [map_add, hb, hb']
    | hsmul r b hb => simp only [map_smul, hb]
    | hof m E => exact act_connSumMap_of u n D m E

/-- The action of `Λ` commutes with the connected sum in the second argument. -/
theorem act_connSumMap_right (u : Lambda) (a b : Space ℚ Empty) :
    act Empty u (connSumMap ℚ a b) = connSumMap ℚ a (act Empty u b) := by
  rw [connSumMap_comm, act_connSumMap, connSumMap_comm]

end Lambda

end Jacobi
