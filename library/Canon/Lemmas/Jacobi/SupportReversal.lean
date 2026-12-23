import Canon.Jacobi.SupportReversal

/-!
# Lemmas on the orientation-reversal map of chord diagrams

The value of `Jacobi.SupportSpace.reversal` on a chord diagram; the map is an involution, the
maps for two components commute, and a diagram with at most one univalent vertex on the reversed
component is multiplied by the sign alone. The same for the map on the completed space.
-/

noncomputable section

namespace Jacobi

namespace SupportSpace

open ListedDiagram

variable {k : Type*} [CommRing k] {X : Type} [DecidableEq X] {closed : X → Bool}

/-- The orientation-reversal map on a chord diagram: the sign `(-1) ^ m`, for the `m` univalent
vertices on the component, times the diagram with that component reversed. -/
@[simp]
theorem reversal_of (c : X) (D : ListedDiagram X) :
    reversal k closed c (of k closed D)
      = (-1 : k) ^ (D.legs c).length • of k closed (D.reverseAt c) :=
  lift_of _ _ _ _ _ D

/-- A diagram whose univalent vertices on the component read the same in both directions is
multiplied by the sign. -/
theorem reversal_of_of_reverse_eq (c : X) (D : ListedDiagram X)
    (h : (D.legs c).reverse = D.legs c) :
    reversal k closed c (of k closed D) = (-1 : k) ^ (D.legs c).length • of k closed D := by
  rw [reversal_of, D.reverseAt_eq_self h]

/-- A diagram without univalent vertices on the component is fixed. -/
theorem reversal_of_of_legs_eq_nil (c : X) (D : ListedDiagram X) (h : D.legs c = []) :
    reversal k closed c (of k closed D) = of k closed D := by
  rw [reversal_of_of_reverse_eq c D (by rw [h]; rfl), h, List.length_nil, pow_zero, one_smul]

/-- Reversing a component twice is the identity. -/
theorem reversal_reversal (c : X) (a : SupportSpace k closed) :
    reversal k closed c (reversal k closed c a) = a := by
  induction a using induction_on with
  | h0 => rw [map_zero, map_zero]
  | hof D =>
    rw [reversal_of, map_smul, reversal_of, reverseAt_reverseAt, length_legs_reverseAt,
      smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hsmul r a ha => rw [map_smul, map_smul, ha]

/-- The orientation-reversal maps for two components commute. -/
theorem reversal_comm (c c' : X) (a : SupportSpace k closed) :
    reversal k closed c (reversal k closed c' a)
      = reversal k closed c' (reversal k closed c a) := by
  induction a using induction_on with
  | h0 => simp only [map_zero]
  | hof D =>
    rw [reversal_of, reversal_of, map_smul, map_smul, reversal_of, reversal_of,
      length_legs_reverseAt, length_legs_reverseAt, reverseAt_comm, smul_comm]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

/-- The orientation-reversal map is a bijection. -/
theorem reversal_bijective (c : X) : Function.Bijective (reversal k closed c) :=
  Function.Involutive.bijective (reversal_reversal c)

/-- An element is homogeneous of degree `n` exactly when its image under the orientation-reversal
map is. -/
theorem reversal_mem_degreePart_iff (c : X) {n : ℕ} {a : SupportSpace k closed} :
    reversal k closed c a ∈ degreePart k closed n ↔ a ∈ degreePart k closed n :=
  ⟨fun h => by
    have h' := reversal_mem_degreePart k closed c h
    rwa [reversal_reversal] at h', reversal_mem_degreePart k closed c⟩

/-- The orientation-reversal map on the completed space acts on every term. -/
@[simp]
theorem completedReversal_apply (c : X) (a : Completed k closed) (n : ℕ) :
    (completedReversal k closed c a).1 n = reversal k closed c (a.1 n) :=
  rfl

/-- Reversing a component twice is the identity of the completed space. -/
theorem completedReversal_completedReversal (c : X) (a : Completed k closed) :
    completedReversal k closed c (completedReversal k closed c a) = a :=
  Subtype.ext (funext fun n => reversal_reversal c (a.1 n))

end SupportSpace

end Jacobi
