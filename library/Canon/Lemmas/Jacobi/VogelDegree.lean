import Canon.Lemmas.Jacobi.VogelElement
import Canon.Lemmas.Jacobi.VogelLadder
import Canon.Lemmas.Jacobi.InsertAtConnected
import Canon.Lemmas.Jacobi.MercedesInjective

/-!
# The degree in Vogel's algebra

Vogel's algebra `Λ` is graded by the number of trivalent vertices: an element has degree `d` when
it is a combination of connected diagrams with `2 d + 1` trivalent vertices. The unit has degree
`0`, the triangle degree `1`, the ladder with `k` rungs degree `k`, and the degree is additive
under the product, the insertion at a trivalent vertex. Hence the element `vogelU` has degree
`33`, and the closed diagram obtained by inserting it in the Mercedes-Benz diagram is a
combination of connected closed diagrams of degree `35` with a trivalent vertex.

## Main definitions and results

* `Jacobi.Space.connTrivalentPart R L d`: the span of the connected diagrams with `d` trivalent
  vertices.
* `Jacobi.Lambda.degreePart d`: the part of degree `d` of `Λ`.
* `Jacobi.Lambda.mul_mem_degreePart`: the degree is additive.
* `Jacobi.Lambda.vogelU_mem_degreePart`: `vogelU` has degree `33`.
* `Jacobi.mercedesAct_mem_span_connected`: the closed diagram of an element of degree `d`.
-/

noncomputable section

namespace Jacobi

open Diagram

section connPart

variable (R : Type*) [CommRing R] (L : Type*) [DecidableEq L]

/-- The span of the classes of the connected diagrams with legs `L` and `d` trivalent
vertices. -/
def Space.connTrivalentPart (d : ℕ) : Submodule R (Space R L) :=
  Submodule.span R {x | ∃ D : Diagram (Fin d) L, D.Connected ∧ x = Space.of R d D}

variable {R L}

/-- The class of a connected diagram with `d` trivalent vertices lies in the span of such
classes. -/
theorem Diagram.cls_mem_connTrivalentPart {V : Type*} [Fintype V] {D : Diagram V L}
    (hD : D.Connected) {d : ℕ} (hd : Fintype.card V = d) :
    D.cls R ∈ Space.connTrivalentPart R L d := by
  subst hd
  exact Submodule.subset_span ⟨_, hD.relabel _, rfl⟩

end connPart

namespace Lambda

/-- The part of degree `d` of Vogel's algebra `Λ`: the elements that are combinations of
connected diagrams with `2 d + 1` trivalent vertices. -/
def degreePart (d : ℕ) : Submodule ℚ Lambda :=
  (Space.connTrivalentPart ℚ (Fin 3) (2 * d + 1)).comap val

/-- An element of `Λ` has degree `d` when it is a combination of connected diagrams with
`2 d + 1` trivalent vertices. -/
theorem mem_degreePart {u : Lambda} {d : ℕ} :
    u ∈ degreePart d ↔ val u ∈ Space.connTrivalentPart ℚ (Fin 3) (2 * d + 1) :=
  Iff.rfl

/-- The unit of `Λ`, the tripod, has degree zero. -/
theorem one_mem_degreePart : (1 : Lambda) ∈ degreePart 0 := by
  rw [mem_degreePart, val_one]
  exact cls_mem_connTrivalentPart tripod_connected rfl

/-- The natural numbers have degree zero in `Λ`. -/
theorem natCast_mem_degreePart (n : ℕ) : (n : Lambda) ∈ degreePart 0 := by
  rw [← nsmul_one]
  exact (degreePart 0).nsmul_mem one_mem_degreePart n

/-- The numerals have degree zero in `Λ`. -/
theorem ofNat_mem_degreePart (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : Lambda) ∈ degreePart 0 := by
  have h : (OfNat.ofNat n : Lambda) = ((OfNat.ofNat n : ℕ) : Lambda) := Nat.cast_ofNat.symm
  rw [h]
  exact natCast_mem_degreePart _

/-- The triangle has degree one. -/
theorem T_mem_degreePart : T ∈ degreePart 1 := by
  rw [mem_degreePart, val_T]
  exact cls_mem_connTrivalentPart triangle_connected rfl

/-- The ladder with `k` rungs has degree `k`. -/
theorem X_mem_degreePart (k : ℕ) : X k ∈ degreePart k := by
  rw [mem_degreePart, val_X]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · change (vogelLadder 0).cls ℚ ∈ _
    rw [cls_vogelLadder_zero]
    exact Submodule.zero_mem _
  · exact cls_mem_connTrivalentPart (vogelLadder_connected hk) (card_ladderVertex k)

/-- The degree is additive under the product of `Λ`. -/
theorem mul_mem_degreePart {x y : Lambda} {i j : ℕ} (hx : x ∈ degreePart i)
    (hy : y ∈ degreePart j) : x * y ∈ degreePart (i + j) := by
  rw [mem_degreePart] at hx hy ⊢
  rw [val_mul]
  refine Submodule.span_induction
    (p := fun z _ => act (Fin 3) x z ∈ Space.connTrivalentPart ℚ (Fin 3) (2 * (i + j) + 1))
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨D, hD, rfl⟩
    rw [← Diagram.cls_fin (R := ℚ), act_cls x D hD 0]
    refine Submodule.span_induction
      (p := fun w _ => D.insertAt ℚ 0 w ∈ Space.connTrivalentPart ℚ (Fin 3) (2 * (i + j) + 1))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨E, hE, rfl⟩
      rw [Diagram.insertAt_of, Diagram.insertCls_of_legsOnVertices D 0 hE.legsOnVertices]
      refine cls_mem_connTrivalentPart (hD.replaceVertex 0 hE) ?_
      simp
      omega
    · rw [map_zero]
      exact zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact add_mem ha hb
    · intro r a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ r ha
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro r a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ r ha

/-- The degree is additive under the product of `Λ`, with the sum of the degrees given. -/
theorem mul_mem_degreePart' {x y : Lambda} {i j d : ℕ} (hx : x ∈ degreePart i)
    (hy : y ∈ degreePart j) (h : i + j = d) : x * y ∈ degreePart d :=
  h ▸ mul_mem_degreePart hx hy

/-- The degree of a power in `Λ`. -/
theorem pow_mem_degreePart {x : Lambda} {i : ℕ} (hx : x ∈ degreePart i) (n : ℕ) {d : ℕ}
    (h : n * i = d) : x ^ n ∈ degreePart d := by
  subst h
  induction n with
  | zero =>
    rw [pow_zero, Nat.zero_mul]
    exact one_mem_degreePart
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem_degreePart ih hx

/-- The element `W` of `Λ` has degree three. -/
theorem W_mem_degreePart : W ∈ degreePart 3 := by
  have h1 : (4 : Lambda) * T ^ 3 ∈ degreePart 3 :=
    mul_mem_degreePart' (ofNat_mem_degreePart 4) (pow_mem_degreePart T_mem_degreePart 3 rfl) rfl
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ h1 (X_mem_degreePart 3))

/-- The element `S` of `Λ` has degree five. -/
theorem S_mem_degreePart : S ∈ degreePart 5 := by
  have h1 : (12 : Lambda) * T ^ 5 ∈ degreePart 5 :=
    mul_mem_degreePart' (ofNat_mem_degreePart 12) (pow_mem_degreePart T_mem_degreePart 5 rfl) rfl
  have h2 : T ^ 2 * W ∈ degreePart 5 :=
    mul_mem_degreePart' (pow_mem_degreePart T_mem_degreePart 2 rfl) W_mem_degreePart rfl
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sub_mem _ (X_mem_degreePart 5) h1)
    (Submodule.smul_mem _ _ h2))

/-- Vogel's element `vogelU` has degree `33`. -/
theorem vogelU_mem_degreePart : vogelU ∈ degreePart 33 := by
  have hT := T_mem_degreePart
  have hW := W_mem_degreePart
  have hS := S_mem_degreePart
  have c : ∀ (n : ℕ) [n.AtLeastTwo], (OfNat.ofNat n : Lambda) ∈ degreePart 0 :=
    fun n _ => ofNat_mem_degreePart n
  have hT2 : T ^ 2 ∈ degreePart 2 := pow_mem_degreePart hT 2 rfl
  have hT3 : T ^ 3 ∈ degreePart 3 := pow_mem_degreePart hT 3 rfl
  have hT4 : T ^ 4 ∈ degreePart 4 := pow_mem_degreePart hT 4 rfl
  have hW2 : W ^ 2 ∈ degreePart 6 := pow_mem_degreePart hW 2 rfl
  have hW3 : W ^ 3 ∈ degreePart 9 := pow_mem_degreePart hW 3 rfl
  have hW4 : W ^ 4 ∈ degreePart 12 := pow_mem_degreePart hW 4 rfl
  have hW5 : W ^ 5 ∈ degreePart 15 := pow_mem_degreePart hW 5 rfl
  have hS2 : S ^ 2 ∈ degreePart 10 := pow_mem_degreePart hS 2 rfl
  have hS3 : S ^ 3 ∈ degreePart 15 := pow_mem_degreePart hS 3 rfl
  have f2 : (10 : Lambda) * T ^ 3 - 9 * W ∈ degreePart 3 :=
    Submodule.sub_mem _ (mul_mem_degreePart' (c 10) hT3 rfl) (mul_mem_degreePart' (c 9) hW rfl)
  have f3 : (2 : Lambda) * T * S - 2 * T ^ 3 * W - W ^ 2 ∈ degreePart 6 :=
    Submodule.sub_mem _ (Submodule.sub_mem _
      (mul_mem_degreePart' (mul_mem_degreePart' (c 2) hT rfl) hS rfl)
      (mul_mem_degreePart' (mul_mem_degreePart' (c 2) hT3 rfl) hW rfl)) hW2
  have f4 : (27 : Lambda) * W ^ 5 + 4 * S ^ 3 - 72 * T * S * W ^ 3 + 29 * T ^ 2 * S ^ 2 * W +
      40 * T ^ 3 * W ^ 4 - 24 * T ^ 4 * S * W ^ 2 ∈ degreePart 15 :=
    Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.add_mem _ (mul_mem_degreePart' (c 27) hW5 rfl) (mul_mem_degreePart' (c 4) hS3 rfl))
      (mul_mem_degreePart' (mul_mem_degreePart' (mul_mem_degreePart' (c 72) hT rfl) hS rfl) hW3
        rfl))
      (mul_mem_degreePart' (mul_mem_degreePart' (mul_mem_degreePart' (c 29) hT2 rfl) hS2 rfl) hW
        rfl))
      (mul_mem_degreePart' (mul_mem_degreePart' (c 40) hT3 rfl) hW4 rfl))
      (mul_mem_degreePart' (mul_mem_degreePart' (mul_mem_degreePart' (c 24) hT4 rfl) hS rfl) hW2
        rfl)
  have f5 : (27 : Lambda) * W ^ 2 - 45 * T * S + 40 * T ^ 3 * W ∈ degreePart 6 :=
    Submodule.add_mem _ (Submodule.sub_mem _ (mul_mem_degreePart' (c 27) hW2 rfl)
      (mul_mem_degreePart' (mul_mem_degreePart' (c 45) hT rfl) hS rfl))
      (mul_mem_degreePart' (mul_mem_degreePart' (c 40) hT3 rfl) hW rfl)
  exact mul_mem_degreePart' (mul_mem_degreePart' (mul_mem_degreePart'
    (mul_mem_degreePart' hW f2 rfl) f3 rfl) f4 rfl) f5 rfl

end Lambda

/-- The closed diagram obtained by inserting an element of degree `d` of `Λ` in the
Mercedes-Benz diagram is a combination of connected closed diagrams of degree `d + 2` with a
trivalent vertex. -/
theorem mercedesAct_mem_span_connected {u : Lambda} {d : ℕ} (hu : u ∈ Lambda.degreePart d) :
    mercedesAct u ∈ Submodule.span ℚ {x : ClosedSpace ℚ | ∃ D : TangleDiagram Unit,
      D.graph.Connected ∧ Nonempty D.V ∧ D.degree = d + 2 ∧ x = TangleSpace.of ℚ _ D} := by
  rw [mercedesAct_eq_attachLoop]
  rw [Lambda.mem_degreePart] at hu
  refine Submodule.span_induction
    (p := fun w _ => attachLoop ℚ w ∈ Submodule.span ℚ {x : ClosedSpace ℚ |
      ∃ D : TangleDiagram Unit,
        D.graph.Connected ∧ Nonempty D.V ∧ D.degree = d + 2 ∧ x = TangleSpace.of ℚ _ D})
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨G, hG, rfl⟩
    have h : G.LegLinked := fun v => ⟨(0 : Fin 3), hG.2 _ _⟩
    have e : attachLoop ℚ (Space.of ℚ _ G)
        = TangleSpace.of ℚ _ (mercedesDiagram.withGraph G h) := by
      rw [← Diagram.cls_fin (R := ℚ)]
      exact TangleSpace.ofGraph_cls (fun _ : Unit => SiteKind.circle) mercedesDiagram G h
    rw [e]
    refine Submodule.subset_span
      ⟨mercedesDiagram.withGraph G h, hG, ⟨(0 : Fin (2 * d + 1))⟩, ?_, rfl⟩
    change (Fintype.card (Fin (2 * d + 1)) + Fintype.card (Fin 3)) / 2 = d + 2
    rw [Fintype.card_fin, Fintype.card_fin]
    omega
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro r a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ r ha

end Jacobi
