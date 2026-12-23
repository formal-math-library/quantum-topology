import Canon.Lemmas.Jacobi.WheelsPairing.Parts

/-!
# The elimination step for wheels elements

If the rest has no leg of a colour joined to `u` by a strut, the wheels elements at `u` and at `w`
pair with it as follows: the struts at `u` give powers of the theta graph, the struts from `u` to
`w` the pairings of the terms of the wheels element with themselves, and the wheels element at
`w` is left.

## Main results

* `Jacobi.strutPairing_component_wheelsColour_mul`: the step, term by term.
-/

noncomputable section

namespace Jacobi

open Diagram TangleDiagram TangleSpace GaussianParts GradedCompletion

section empty

variable {R : Type*} [CommRing R]

/-- A combination of graphs without legs acts by multiplication. -/
theorem FullOpenSpace.diffOp_ofSpace_empty (b : Space R Empty) (z : FullOpenSpace R) :
    FullOpenSpace.diffOp R (FullOpenSpace.ofSpace R Empty b) z =
      FullOpenSpace.ofSpace R Empty b * z := by
  classical
  induction b using Space.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, add_mul, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, ha]
  | hof n K =>
    induction z using FullOpenSpace.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, mul_add, ha, hb]
    | hsmul r a ha => simp only [map_smul, mul_smul_comm, ha]
    | hof s l D =>
      rw [← Diagram.cls_fin, FullOpenSpace.ofSpace_cls, ← FullOpenSpace.cls_fin,
        FullOpenSpace.diffOp_cls_cls, FullOpenSpace.cls_mul_cls]
      let φ₀ : Empty ↪ Fin l := ⟨fun e => e.elim, fun e => e.elim⟩
      rw [Fintype.sum_eq_single φ₀
        (fun φ hφ => absurd (DFunLike.ext φ φ₀ fun e => e.elim) hφ)]
      have key : ∀ (m : Empty ⊕ Fin l → Empty ⊕ Fin l) (h : (K.sum D).GlueValid m),
          m = (noPairs (Empty ⊕ Fin l)).1 →
          FullOpenSpace.cls R ((K.sum D).glue m h) = FullOpenSpace.cls R (K.sum D) := by
        intro m h hm
        subst hm
        rw [glue_noPairs, FullOpenSpace.cls_map]
      refine key _ _ (funext fun x => ?_)
      rcases x with e | i
      · exact e.elim
      · exact matching_inr_of_not_exists φ₀ fun ⟨e, _⟩ => e.elim

end empty

variable {k : Type*} [Field k] [CharZero k] {q : ℕ} {A : Matrix (Colour q) (Colour q) k}
  {u w : Colour q}

/-- The pairing of two strutless open diagrams at `u` and `w` with a coloured diagram. -/
theorem strutPairing_union_mul (hA : A.IsSymm) {D : TangleDiagram (Colour q)}
    (hD : D.graph.LegsOnVertices) (hu : ∀ l, A u (D.site l) = 0) {i j : ℕ} {x y : OpenSpace k}
    (hx : x ∈ OpenSpace.wheelsSpan k i) (hy : y ∈ OpenSpace.wheelsSpan k j) :
    strutPairing A (union k (colourKinds q) u (Or.inl rfl) x 1 *
        (union k (colourKinds q) w (Or.inl rfl) y 1 * of k _ D)) =
      glueWith A w D.site (D.graph.cls k)
        (FullOpenSpace.diffOp k (selfGlue (-A u u) (-A u w) (FullOpenSpace.ofOpen k x))
          (FullOpenSpace.ofOpen k y)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, hC, -, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨E, hE, -, rfl⟩ := hy
      rw [union_of_one, union_of_one, of_eq_openClass D, ← openClass_union, ← openClass_union,
        Space.union_cls_cls, Space.union_cls_cls, strutPairing_openClass_cls,
        if_pos ((forall_exists_linked_sum_iff _ _).mpr
          ⟨C.linked_leg, (forall_exists_linked_sum_iff _ _).mpr ⟨E.linked_leg, D.linked_leg⟩⟩),
        glueThroughStruts_eliminate hA hu hC hE hD, FullOpenSpace.ofOpen_of,
        FullOpenSpace.ofOpen_of]
    | zero => simp
    | add y y' _ _ h h' =>
      simp only [map_add, LinearMap.add_apply, add_mul, mul_add, h, h']
    | smul r y _ h =>
      simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, h]
  | zero => simp
  | add x x' _ _ h h' => simp only [map_add, LinearMap.add_apply, add_mul, h, h']
  | smul r x _ h => simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, h]

/-- A factor without legs beside a strutless open diagram at `w`. -/
theorem glueWith_mul_ofOpen {D : TangleDiagram (Colour q)} (hD : D.graph.LegsOnVertices)
    (b : Space k Empty) {j : ℕ} {y : OpenSpace k} (hy : y ∈ OpenSpace.wheelsSpan k j) :
    glueWith A w D.site (D.graph.cls k)
        (FullOpenSpace.ofSpace k Empty b * FullOpenSpace.ofOpen k y) =
      b * strutPairing A (union k (colourKinds q) w (Or.inl rfl) y 1 * of k _ D) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨E, hE, -, rfl⟩ := hy
    rw [FullOpenSpace.ofOpen_of, glueWith_ofSpace_mul hD A w D.site b hE, union_of_one,
      of_eq_openClass D, ← openClass_union, Space.union_cls_cls, strutPairing_openClass_cls,
      if_pos ((forall_exists_linked_sum_iff _ _).mpr ⟨E.linked_leg, D.linked_leg⟩),
      ← FullOpenSpace.ofSpace_cls, glueWith_ofSpace, Space.union_cls_cls]
  | zero => simp
  | add y y' _ _ h h' => simp only [map_add, LinearMap.add_apply, add_mul, mul_add, h, h']
  | smul r y _ h => simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, h]

/-- **The elimination step**, term by term: the terms of the wheels elements at `u` and at `w`
with a rest that has no leg of a colour joined to `u`. -/
theorem strutPairing_component_wheelsColour_mul (hA : A.IsSymm) {S : Set (Colour q)}
    (hu : ∀ c ∈ S, A u c = 0) {T : TangleSpace k (colourKinds q)} {e : ℕ}
    (hT : T ∈ strutlessPart k S e) (i j : ℕ) :
    strutPairing A (component _ i (wheelsColour k u) * (component _ j (wheelsColour k w) * T)) =
      ∑ s ∈ Finset.range (i / 2 + 1), if i - 2 * s ≤ j then
        ((-A u u) ^ s * (-A u w) ^ (i - 2 * s) / ((48 : k) ^ s * (s.factorial : k))) •
          (Diagram.theta.cls k ^ s * FullOpenSpace.wheelsNorm k (i - 2 * s) *
            strutPairing A (component _ (j - (i - 2 * s)) (wheelsColour k w) * T))
        else 0 := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨D, hD, -, hS, rfl⟩ := hT
    simp only [component_wheelsColour]
    rw [strutPairing_union_mul hA hD (fun l => hu _ (hS l))
        (OpenSpace.component_wheelsElement_mem_wheelsSpan k i)
        (OpenSpace.component_wheelsElement_mem_wheelsSpan k j),
      FullOpenSpace.ofOpen_component_wheelsElement, FullOpenSpace.ofOpen_component_wheelsElement,
      selfGlue_component_wheels, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, LinearMap.smul_apply, map_smul, mul_comm _ (FullOpenSpace.ofSpace k Empty _),
      FullOpenSpace.diffOp_mul, FullOpenSpace.diffOp_component_wheels_component_wheels]
    split_ifs with hl
    · congr 1
      rw [FullOpenSpace.diffOp_ofSpace_empty, mul_comm _ (FullOpenSpace.ofSpace k Empty _),
        ← mul_assoc, ← FullOpenSpace.ofSpace_empty_mul,
        ← FullOpenSpace.ofOpen_component_wheelsElement,
        glueWith_mul_ofOpen hD _ (OpenSpace.component_wheelsElement_mem_wheelsSpan k _)]
    · rw [map_zero, map_zero, smul_zero]
  | zero => simp
  | add T T' _ _ h h' =>
    rw [mul_add, mul_add, map_add, h, h', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp [mul_add]
  | smul r T _ h =>
    rw [mul_smul_comm, mul_smul_comm, map_smul, h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with hl
    · rw [mul_smul_comm, map_smul, mul_smul_comm, smul_comm]
    · rw [smul_zero]

end Jacobi

end
