import Canon.Lemmas.Jacobi.WheelsPairing.Elimination

/-!
# Strutless coloured diagrams with a given number of vertices

The terms of a product of wheels elements at colours are combinations of strutless diagrams whose
legs have these colours and whose number of trivalent vertices is the degree. Their pairings have
as many vertices, so that the pairing of such a series is computed term by term.

## Main definitions and results

* `Jacobi.strutlessPart k S d`: such combinations.
* `Jacobi.component_pairingSeries_of_mem`: the pairing of such a series, term by term.
* `Jacobi.component_prod_wheelsColour_mem`: the products of wheels elements.
-/

noncomputable section

namespace Jacobi

open Diagram TangleDiagram TangleSpace GaussianParts GradedCompletion

variable (k : Type*) [Field k] [CharZero k] {q : ℕ}

/-- The combinations of the strutless coloured diagrams with `d` trivalent vertices and all legs
at the colours of `S`. -/
def strutlessPart (S : Set (Colour q)) (d : ℕ) : Submodule k (TangleSpace k (colourKinds q)) :=
  Submodule.span k {x | ∃ D : TangleDiagram (Colour q), D.graph.LegsOnVertices ∧
    Fintype.card D.V = d ∧ (∀ l, D.site l ∈ S) ∧ x = of k _ D}

variable {k}

omit [CharZero k] in
/-- More colours give more combinations. -/
theorem strutlessPart_mono {S T : Set (Colour q)} (h : S ⊆ T) (d : ℕ) :
    strutlessPart k S d ≤ strutlessPart k T d :=
  Submodule.span_mono fun _ ⟨D, h₁, h₂, h₃, hx⟩ => ⟨D, h₁, h₂, fun l => h (h₃ l), hx⟩

omit [CharZero k] in
/-- The empty diagram. -/
theorem one_mem_strutlessPart (S : Set (Colour q)) :
    (1 : TangleSpace k (colourKinds q)) ∈ strutlessPart k S 0 :=
  Submodule.subset_span
    ⟨TangleDiagram.empty (Colour q), fun l => l.elim, Fintype.card_empty, fun l => l.elim, rfl⟩

omit [CharZero k] in
/-- The numbers of vertices add up in a product. -/
theorem mul_mem_strutlessPart {S : Set (Colour q)} {i j : ℕ}
    {x y : TangleSpace k (colourKinds q)} (hx : x ∈ strutlessPart k S i)
    (hy : y ∈ strutlessPart k S j) : x * y ∈ strutlessPart k S (i + j) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, hi, hsD, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨E, hE, hj, hsE, rfl⟩ := hy
      rw [colouredOpenAlgebra.of_mul_of]
      refine Submodule.subset_span ⟨_, hD.sum hE, Fintype.card_sum.trans (hi ▸ hj ▸ rfl), ?_, rfl⟩
      rintro (l | l)
      · rw [(D.stack E).site_eq_of_mem (s := D.site l)
          (List.mem_append_left _ (List.mem_map_of_mem (D.mem_legs_site l)))]
        exact hsD l
      · rw [(D.stack E).site_eq_of_mem (s := E.site l)
          (List.mem_append_right _ (List.mem_map_of_mem (E.mem_legs_site l)))]
        exact hsE l
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y y' _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
    | smul r y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x x' _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
  | smul r x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h

/-- A strutless open diagram placed at a colour. -/
theorem union_mem_strutlessPart (c : Colour q) {d : ℕ} {x : OpenSpace k}
    (hx : x ∈ OpenSpace.wheelsSpan k d) :
    union k (colourKinds q) c (Or.inl rfl) x 1 ∈ strutlessPart k {c} d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, hC, hd, rfl⟩ := hx
    rw [colouredOpenAlgebra.one_def, union_of_of]
    refine Submodule.subset_span ⟨_, hC.sum (fun l => l.elim), ?_, fun l => ?_, rfl⟩
    · exact (Fintype.card_sum.trans (congrArg (_ + ·) Fintype.card_empty)).trans
        ((add_zero _).trans hd)
    · exact (unionAt c C (TangleDiagram.empty (Colour q))).site_eq_of_mem
        (mem_unionAt_empty_legs c C l)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha

/-- The terms of the wheels element at a colour. -/
theorem component_wheelsColour_mem (c : Colour q) (d : ℕ) :
    component _ d (wheelsColour k c) ∈ strutlessPart k {c} d := by
  rw [component_wheelsColour]
  exact union_mem_strutlessPart c (OpenSpace.component_wheelsElement_mem_wheelsSpan k d)

/-- The terms of a product of wheels elements at colours. -/
theorem component_prod_wheelsColour_mem (cols : List (Colour q)) (d : ℕ) :
    component _ d (cols.map (wheelsColour k)).prod ∈ strutlessPart k {c | c ∈ cols} d := by
  induction cols generalizing d with
  | nil =>
    rw [List.map_nil, List.prod_nil, component_one]
    split_ifs with h
    · exact h ▸ one_mem_strutlessPart _
    · exact Submodule.zero_mem _
  | cons c cols ih =>
    rw [List.map_cons, List.prod_cons, component_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [← Finset.mem_antidiagonal.mp hp]
    exact mul_mem_strutlessPart
      (strutlessPart_mono (by simp) _ (component_wheelsColour_mem c p.1))
      (strutlessPart_mono (fun x hx => List.mem_cons_of_mem c hx) _ (ih p.2))

/-- The pairing of such a combination has as many vertices. -/
theorem strutPairing_mem_trivalentPart (A : Matrix (Colour q) (Colour q) k) {S : Set (Colour q)}
    {d : ℕ} {x : TangleSpace k (colourKinds q)} (hx : x ∈ strutlessPart k S d) :
    strutPairing A x ∈ Space.trivalentPart k Empty d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl, -, rfl⟩ := hx
    rw [of_eq_openClass, strutPairing_openClass_cls, if_pos D.linked_leg, glueThroughStruts_eq_sum]
    refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
    by_cases hne : ∀ l, m.1 l ≠ l
    swap
    · obtain ⟨l, hl⟩ := not_forall_not.mp hne
      rw [closeUp_of_fixed m hl]
      exact Submodule.zero_mem _
    have : IsEmpty {l // m.1 l = l} := ⟨fun l => hne l.1 l.2⟩
    rw [closeUp_of_ne, Space.contract_cls_of_legsOnVertices hD m.2, Space.relabelLegs_cls]
    exact Space.cls_mem_trivalentPart k _
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- **The pairing of a strutless series, term by term.** -/
theorem component_pairingSeries_of_mem (A : Matrix (Colour q) (Colour q) k) {S : Set (Colour q)}
    {P : GradedCompletion (TangleSpace.degreePart k (colourKinds q))}
    (hP : ∀ d, component _ d P ∈ strutlessPart k S d) (n : ℕ) :
    component (Space.degreePart k) n (pairingSeries A P) =
      strutPairing A (component _ (2 * n) P) := by
  rw [component_pairingSeries, map_sum, Finset.sum_eq_single (2 * n)]
  · exact Space.vertexProj_of_mem k _ (strutPairing_mem_trivalentPart A (hP _))
  · exact fun d _ hd => Space.vertexProj_of_mem_ne k hd (strutPairing_mem_trivalentPart A (hP d))
  · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h

end Jacobi

end
