import Canon.Jacobi.VertexAction
import Canon.Lemmas.Jacobi.InsertAssoc
import Canon.Lemmas.Jacobi.OpenAt
import Canon.Lemmas.Jacobi.Triangle

/-!
# The ring axioms of Vogel's `Λ` and the module axioms of its action

The action of an element of `Λ` on the class of a connected diagram is the insertion at any of its
trivalent vertices; the classes of the other diagrams go to zero.
The action of a product of two elements of `Λ` is the composite of their actions, the tripod acts
as the identity on connected diagrams with a trivalent vertex, and acting on the tripod gives the
element back. The product is commutative: the closure of `x * y` is `x` and `y` glued along
their legs, which is symmetric, and the closing map is injective on `Λ`, because opening the
closure at the new vertex and alternating gives six times the element back. The class of the
triangle is an element of `Λ`.
-/

noncomputable section

namespace Jacobi

namespace Lambda

variable {L : Type*} [DecidableEq L]

/-- On the class of a connected diagram an element of `Λ` acts by insertion at any trivalent
vertex. -/
theorem act_cls (u : Lambda) {V : Type*} [Fintype V] [DecidableEq V] (D : Diagram V L)
    (hD : D.Connected) (v : V) : act L u (D.cls ℚ) = D.insertAt ℚ v (val u) := by
  rw [Diagram.cls, act_of,
    vertexInsert_eq (relabelLegs_val u) _ _ (hD.relabel _) (Fintype.equivFin V v),
    Diagram.insertAt_relabel]

/-- An element of `Λ` sends the class of a diagram that is not connected to zero. -/
theorem act_of_not_connected (u : Lambda) (n : ℕ) (D : Diagram (Fin n) L)
    (hD : ¬ D.Connected) : act L u (Space.of ℚ n D) = 0 := by
  rw [act_of]
  cases n with
  | zero => rfl
  | succ m => rw [vertexInsert, if_neg hD]

/-- A connected diagram with three legs has a trivalent vertex. -/
theorem nonempty_of_connected_three {V : Type*} {E : Diagram V (Fin 3)} (hE : E.Connected) :
    Nonempty V := by
  obtain ⟨⟨y, -⟩, -⟩ := hE.legsOnVertices 0
  exact ⟨y⟩

/-- A connected diagram without legs has a trivalent vertex. -/
theorem nonempty_of_connected_empty {V : Type*} {E : Diagram V Empty} (hE : E.Connected) :
    Nonempty V := by
  obtain ⟨v | e⟩ := hE.1
  · exact ⟨v⟩
  · exact e.elim

/-- Acting on the insertion of an element of the connected part in a connected diagram is
inserting the result of the action on that element. -/
theorem act_insertAt (x : Lambda) {V : Type*} [Fintype V] [DecidableEq V]
    (D : Diagram V L) (hD : D.Connected) (v : V) {w : Space ℚ (Fin 3)}
    (hw : w ∈ connSubmodule ℚ (Fin 3)) :
    act L x (D.insertAt ℚ v w) = D.insertAt ℚ v (act (Fin 3) x w) := by
  refine Submodule.span_induction
    (p := fun w _ => act L x (D.insertAt ℚ v w) = D.insertAt ℚ v (act (Fin 3) x w))
    ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨k, E, hE, rfl⟩
    obtain ⟨y⟩ := nonempty_of_connected_three hE
    rw [Diagram.insertAt_of, Diagram.insertCls_of_legsOnVertices D v hE.legsOnVertices,
      act_cls x _ (hD.replaceVertex v hE) (Sum.inl y), Diagram.insertAt_replaceVertex,
      LinearMap.comp_apply, ← Diagram.cls_fin (R := ℚ) k E, act_cls x E hE y]
  · simp
  · intro a b _ _ ha hb
    rw [map_add, map_add, ha, hb, map_add, map_add]
  · intro r a _ ha
    rw [map_smul, map_smul, ha, map_smul, map_smul]

/-- The action of a product of two elements of `Λ` is the composite of their actions. -/
theorem act_mul (x y : Lambda) (z : Space ℚ L) :
    act L (x * y) z = act L x (act L y z) := by
  have h : act L (x * y) = (act L x).comp (act L y) := by
    refine Space.hom_ext fun n D => ?_
    rw [LinearMap.comp_apply]
    by_cases hD : D.Connected
    · cases n with
      | zero =>
        rw [act_of, act_of]
        exact (map_zero _).symm
      | succ m =>
        rw [← Diagram.cls_fin (R := ℚ), act_cls _ D hD 0, act_cls _ D hD 0,
          act_insertAt x D hD 0 (val_mem_conn y), val_mul]
    · rw [act_of_not_connected _ _ _ hD, act_of_not_connected _ _ _ hD, map_zero]
  exact LinearMap.congr_fun h z

/-- The unit of `Λ` acts as the identity on the class of a connected diagram with a trivalent
vertex. -/
theorem act_one_cls {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (D : Diagram V L)
    (hD : D.Connected) : act L 1 (D.cls ℚ) = D.cls ℚ := by
  obtain ⟨v⟩ := ‹Nonempty V›
  rw [act_cls 1 D hD v, val_one, Diagram.insertAt_tripod]

/-- The unit of `Λ` acts as the identity on the connected part of the space of diagrams with
three legs. -/
theorem act_one_of_mem_conn_three {z : Space ℚ (Fin 3)} (hz : z ∈ connSubmodule ℚ (Fin 3)) :
    act (Fin 3) 1 z = z := by
  refine Submodule.span_induction (p := fun z _ => act (Fin 3) 1 z = z) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨n, D, hD, rfl⟩
    have := nonempty_of_connected_three hD
    rw [← Diagram.cls_fin (R := ℚ), act_one_cls D hD]
  · simp
  · intro a b _ _ ha hb
    rw [map_add, ha, hb]
  · intro r a _ ha
    rw [map_smul, ha]

/-- The unit of `Λ` acts as the identity on the connected part of the space of diagrams without
legs. -/
theorem act_one_of_mem_conn_empty {z : Space ℚ Empty} (hz : z ∈ connSubmodule ℚ Empty) :
    act Empty 1 z = z := by
  refine Submodule.span_induction (p := fun z _ => act Empty 1 z = z) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨n, D, hD, rfl⟩
    have := nonempty_of_connected_empty hD
    rw [← Diagram.cls_fin (R := ℚ), act_one_cls D hD]
  · simp
  · intro a b _ _ ha hb
    rw [map_add, ha, hb]
  · intro r a _ ha
    rw [map_smul, ha]

/-- Acting on the tripod gives the element back. -/
theorem act_tripod (x : Lambda) : act (Fin 3) x (Diagram.tripod.cls ℚ) = val x := by
  rw [act_cls x _ Diagram.tripod_connected 0, Diagram.tripod_insertAt (val_mem_conn x)]

/-- The closure of the result of acting on an element of the connected part is the gluing of
the two elements along their legs. -/
theorem closeMap_act (x : Lambda) {w : Space ℚ (Fin 3)}
    (hw : w ∈ connSubmodule ℚ (Fin 3)) :
    closeMap ℚ (act (Fin 3) x w) = glueMap ℚ w (val x) := by
  refine Submodule.span_induction
    (p := fun w _ => closeMap ℚ (act (Fin 3) x w) = glueMap ℚ w (val x)) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨k, E, hE, rfl⟩
    obtain ⟨y⟩ := nonempty_of_connected_three hE
    rw [glueMap_of, ← Diagram.cls_fin (R := ℚ) k E, act_cls x E hE y,
      ← LinearMap.comp_apply, closeMap_insertAt,
      Diagram.insertAt_eq_of_connected (relabelLegs_val x) E.close hE.close (some y) none]
  · simp
  · intro a b _ _ ha hb
    rw [map_add, map_add, ha, hb, map_add, LinearMap.add_apply]
  · intro r a _ ha
    rw [map_smul, map_smul, ha, map_smul, LinearMap.smul_apply]

/-- The product of `Λ` is commutative. -/
theorem act_comm (x y : Lambda) : act (Fin 3) x (val y) = act (Fin 3) y (val x) := by
  have h1 : closeMap ℚ (act (Fin 3) x (val y)) = closeMap ℚ (act (Fin 3) y (val x)) := by
    rw [closeMap_act x (val_mem_conn y), closeMap_act y (val_mem_conn x),
      glueMap_comm (val_mem_conn y) (val_mem_conn x)]
  have h2 := congrArg (openMap ℚ) h1
  rw [openMap_closeMap (act_mem_conn x _), openMap_closeMap (act_mem_conn y _),
    altLegs_of_sign (act_mem x y).2, altLegs_of_sign (act_mem y x).2] at h2
  exact smul_right_injective _ (by norm_num : (6 : ℚ) ≠ 0) h2

end Lambda

namespace Diagram

/-- The class of the triangle is an element of `Λ`: the triangle is connected, and a permutation
of its legs multiplies its class by the sign of the permutation. -/
theorem triangle_cls_mem_lambda : triangle.cls ℚ ∈ Lambda :=
  ⟨cls_mem_connSubmodule triangle_connected, relabelLegs_triangle_cls ℚ⟩

end Diagram

end Jacobi
