import Canon.Lemmas.Jacobi.SupportConnSum
import Canon.Lemmas.Jacobi.SupportReverse

/-!
# Connected sums along a reversed component

For chord diagrams `D` and `D'` and components `c` and `c'` of their supports, all the components
of the support of `D` being circles, the diagram `(-1) ^ m • (D.reverseAt c).connSumAlong c D' c'`
is the connected sum in which the arc of `c` is glued in with the opposite orientation; here `m`
is the number of the univalent vertices of `D` on `c`. Like the connected sum it respects, in
`D`, the identification of diagrams and the relations AS, IHX and STU.
-/

noncomputable section

namespace Jacobi

namespace SupportSpace

open ListedDiagram

variable {k : Type*} [CommRing k] [Invertible (2 : k)] {X X' : Type} [DecidableEq X]
  [DecidableEq X']
  (closed' : X' → Bool) (c : X) (c' : X')

omit [DecidableEq X] in
/-- The connected sum with a fixed second chord diagram is a linear map on the classes of the
first one, when all the components of the first support are circles. -/
theorem exists_forall_apply_of_eq_of_connSumAlong (D' : ListedDiagram X') :
    ∃ f : SupportSpace k (fun _ : X => true) →ₗ[k]
        SupportSpace k (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed'),
      ∀ D : ListedDiagram X, f (of k _ D) = of k _ (D.connSumAlong c D' c') :=
  ⟨lift (fun D => of k _ (D.connSumAlong c D' c'))
      (fun _ _ h => of_connSumAlong_iso_left closed' c c' h D')
      (fun D v _ _ hij => of_connSumAlong_swapSlots_left c c' D D' v hij)
      (fun D _ _ hvw hD => of_connSumAlong_ihx_left c c' D D' hvw hD)
      (fun D _ _ _ _ _ hpq hl => of_connSumAlong_stu_left c c' D D' hpq hl),
    fun D => lift_of _ _ _ _ _ D⟩

/-- Identified first summands give the same signed connected sum along the reversed
component. -/
theorem reversedConnSumTerm_iso {D E : ListedDiagram X}
    (h : ListedDiagram.Iso (fun _ : X => true) D E) (D' : ListedDiagram X') :
    (-1 : k) ^ (E.legs c).length
        • of k (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed')
          ((E.reverseAt c).connSumAlong c D' c')
      = (-1 : k) ^ (D.legs c).length
        • of k (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed')
          ((D.reverseAt c).connSumAlong c D' c') := by
  obtain ⟨f, hf⟩ := exists_forall_apply_of_eq_of_connSumAlong (k := k) closed' c c' D'
  rw [← hf, ← hf, ← map_smul, ← map_smul, reversalTerm_iso c h]

/-- AS in the first summand of the signed connected sum along the reversed component. -/
theorem reversedConnSumTerm_swapSlots (D : ListedDiagram X) (D' : ListedDiagram X') (v : D.V)
    {i j : Fin 3} (hij : i ≠ j) :
    (-1 : k) ^ ((D.swapSlots v i j).legs c).length
        • of k (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed')
          (((D.swapSlots v i j).reverseAt c).connSumAlong c D' c')
      = - ((-1 : k) ^ (D.legs c).length
        • of k (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed')
          ((D.reverseAt c).connSumAlong c D' c')) := by
  obtain ⟨f, hf⟩ := exists_forall_apply_of_eq_of_connSumAlong (k := k) closed' c c' D'
  rw [← hf, ← hf, ← map_smul, ← map_smul, ← map_neg, reversalTerm_swapSlots c D v hij]

/-- IHX in the first summand of the signed connected sum along the reversed component. -/
theorem reversedConnSumTerm_ihx (D : ListedDiagram X) (D' : ListedDiagram X') {v w : D.V}
    (hvw : v ≠ w) (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    (-1 : k) ^ (D.legs c).length
        • of k (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed')
          ((D.reverseAt c).connSumAlong c D' c')
      = (-1 : k) ^ ((D.ihxH v w).legs c).length
          • of k (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed')
            (((D.ihxH v w).reverseAt c).connSumAlong c D' c')
        - (-1 : k) ^ ((D.ihxX v w).legs c).length
          • of k (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed')
            (((D.ihxX v w).reverseAt c).connSumAlong c D' c') := by
  obtain ⟨f, hf⟩ := exists_forall_apply_of_eq_of_connSumAlong (k := k) closed' c c' D'
  rw [← hf, ← hf, ← hf, ← map_smul, ← map_smul, ← map_smul, ← map_sub,
    reversalTerm_ihx c D hvw hD]

/-- STU in the first summand of the signed connected sum along the reversed component. -/
theorem reversedConnSumTerm_stu (D : ListedDiagram X) (D' : ListedDiagram X') {x : X}
    {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q) (hl : D.legs x = l₁ ++ p :: q :: l₂) :
    (-1 : k) ^ ((D.fuse p q hpq).legs c).length
        • of k (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed')
          (((D.fuse p q hpq).reverseAt c).connSumAlong c D' c')
      = (-1 : k) ^ (D.legs c).length
          • of k (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed')
            ((D.reverseAt c).connSumAlong c D' c')
        - (-1 : k) ^ ((D.permLegs (Equiv.swap p q)).legs c).length
          • of k (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed')
            (((D.permLegs (Equiv.swap p q)).reverseAt c).connSumAlong c D' c') := by
  obtain ⟨f, hf⟩ := exists_forall_apply_of_eq_of_connSumAlong (k := k) closed' c c' D'
  rw [← hf, ← hf, ← hf, ← map_smul, ← map_smul, ← map_smul, ← map_sub,
    reversalTerm_stu c D hpq hl]

end SupportSpace

end Jacobi

end
