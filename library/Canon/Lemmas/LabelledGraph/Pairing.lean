/-
The parity rule and the number of crossings of two paired labelled graphs.
-/
import Canon.Knot.LabelledPairing
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Paired labelled graphs

## Main results

* `Knot.LabelledGraph.Pairing.vertexSign_partner_eq_iff`: the parity rule.
* `Knot.LabelledGraph.Pairing.card_label_eq`: the boundary circles at any vertex of one graph and
  at any vertex of the other cross equally often.
* `Knot.LabelledGraph.Pairing.addOrderOf_shift`: this number is the order of the shift.
* `Knot.LabelledGraph.exists_pairing`: a labelled graph with finitely many vertices is paired with
  a graph whose vertices are its labels.
-/

namespace Knot.LabelledGraph

variable {V W : Type*} {m n : ℕ} {Γ : LabelledGraph V m} {Γ' : LabelledGraph W n}

/-- If all fibres of a map have `c` elements, its source has `c` times as many as its target. -/
theorem card_eq_mul_of_fiber {α β : Type*} [Finite α] [Finite β] (f : α → β) {c : ℕ}
    (h : ∀ b, Nat.card {a // f a = b} = c) : Nat.card α = c * Nat.card β := by
  have := Fintype.ofFinite β
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma]
  simp [h, mul_comm]

namespace Pairing

variable (P : Pairing Γ Γ')

/-- **The parity rule**: an edge joins vertices of one sign in one of two paired graphs exactly
when it joins vertices of opposite signs in the other. -/
theorem vertexSign_partner_eq_iff (d : V × ZMod m) :
    Γ.vertexSign (Γ.partner d).1 = Γ.vertexSign d.1 ↔
      Γ'.vertexSign (Γ'.partner (P.endpoint d)).1 = -Γ'.vertexSign (P.endpoint d).1 := by
  have h := Γ.parity_rule d
  rw [← P.endpoint_partner, P.fst_endpoint, P.fst_endpoint, P.vertexSign_label, P.vertexSign_label]
  revert h
  generalize Γ.vertexSign (Γ.partner d).1 = a
  generalize Γ.vertexSign d.1 = b
  generalize Γ.labelSign (Γ.partner d).2 = a'
  generalize Γ.labelSign d.2 = b'
  revert a b a' b'
  decide

/-- The boundary circles at a vertex of one graph and at a vertex of the other cross at the
endpoints that lie at both, so their number can be counted around either. -/
theorem card_label_eq (v : V) (w : W) :
    Nat.card {i // P.label i = w} = Nat.card {j // P.label' j = v} := by
  refine Nat.card_congr
    { toFun i := ⟨(P.endpoint (v, i.1)).2, ?_⟩
      invFun j := ⟨(P.endpoint.symm (w, j.1)).2, ?_⟩
      left_inv i := Subtype.ext ?_
      right_inv j := Subtype.ext ?_ }
  · rw [← P.fst_endpoint_symm, Equiv.symm_apply_apply]
  · rw [← P.fst_endpoint, Equiv.apply_symm_apply]
  · have h : (w, (P.endpoint (v, i.1)).2) = P.endpoint (v, i.1) :=
      Prod.ext (i.2.symm.trans (P.fst_endpoint (v, i.1)).symm) rfl
    simp [h]
  · have h : (v, (P.endpoint.symm (w, j.1)).2) = P.endpoint.symm (w, j.1) :=
      Prod.ext (j.2.symm.trans (P.fst_endpoint_symm (w, j.1)).symm) rfl
    simp [h]

/-- The labels repeat as often as the boundary circles cross. -/
theorem addOrderOf_shift (i : ZMod m) :
    Nat.card {j // P.label j = P.label i} = addOrderOf P.shift := by
  rw [← Nat.card_zmultiples]
  refine Nat.card_congr
    { toFun j := ⟨j.1 - i, ?_⟩
      invFun k := ⟨i + k.1, ?_⟩
      left_inv j := Subtype.ext (by simp)
      right_inv k := Subtype.ext (by simp) }
  · obtain ⟨k, hk⟩ := P.exists_nsmul_of_label_eq i j j.2.symm
    rw [hk, add_sub_cancel_left]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 k.2
    rw [← hk]
    exact P.periodic_label.zsmul k i

/-- Every vertex of the second graph is a label of the first. -/
theorem surjective_label [NeZero n] : Function.Surjective P.label := fun w =>
  ⟨(P.endpoint.symm (w, 0)).2, by rw [← P.fst_endpoint, Equiv.apply_symm_apply]⟩

/-- **The numbers of labels**: if two boundary circles cross `Δ` times, the vertices of either
graph have `Δ` endpoints for each vertex of the other. -/
theorem eq_addOrderOf_mul_card [NeZero m] [NeZero n] :
    m = addOrderOf P.shift * Nat.card W ∧ n = addOrderOf P.shift * Nat.card V := by
  have hW : Finite W := Finite.of_surjective _ P.surjective_label
  have hV : Finite V := Finite.of_surjective P.label' fun v =>
    ⟨(P.endpoint (v, 0)).2, by rw [← P.fst_endpoint_symm, Equiv.symm_apply_apply]⟩
  have h1 : ∀ w, Nat.card {i // P.label i = w} = addOrderOf P.shift := fun w => by
    obtain ⟨i, rfl⟩ := P.surjective_label w
    exact P.addOrderOf_shift i
  have h2 : ∀ v, Nat.card {j // P.label' j = v} = addOrderOf P.shift := fun v =>
    (P.card_label_eq v (P.label 0)).symm.trans (h1 _)
  exact ⟨by simpa using card_eq_mul_of_fiber P.label h1,
    by simpa using card_eq_mul_of_fiber P.label' h2⟩

end Pairing

/-- **A labelled graph is one of a pair**: with finitely many vertices it has the same edges as a
graph whose vertices are its labels, with the signs of the labels. -/
theorem exists_pairing [Finite V] [Nonempty V] (Γ : LabelledGraph V m) :
    ∃ (Γ' : LabelledGraph (ZMod m) (Nat.card V)) (P : Pairing Γ Γ'),
      P.label = id ∧ Function.Bijective P.label' := by
  have : NeZero (Nat.card V) := ⟨Nat.card_pos.ne'⟩
  let e : V ≃ ZMod (Nat.card V) := (Finite.equivFin V).trans (ZMod.finEquiv _).toEquiv
  let q : V × ZMod m ≃ ZMod m × ZMod (Nat.card V) :=
    (Equiv.prodComm _ _).trans ((Equiv.refl _).prodCongr e)
  let Γ' : LabelledGraph (ZMod m) (Nat.card V) :=
    { partner := q.permCongr Γ.partner
      partner_partner := fun d => by simp [Γ.partner_partner]
      vertexSign := Γ.labelSign
      labelSign := fun j => Γ.vertexSign (e.symm j)
      parity_rule := fun d => by
        have h := Γ.parity_rule (q.symm d)
        rw [mul_comm, mul_comm (Γ.vertexSign (q.symm d).1)] at h
        simpa [q] using h }
  exact ⟨Γ', {
    endpoint := q
    endpoint_partner := fun d => by simp [Γ']
    label := id
    fst_endpoint := fun d => rfl
    vertexSign_label := fun i => rfl
    shift := 0
    periodic_label := fun i => by simp
    exists_nsmul_of_label_eq := fun i j h => ⟨0, by simpa using h.symm⟩
    label' := e.symm
    fst_endpoint_symm := fun d => rfl
    vertexSign_label' := fun j => rfl
    shift' := 0
    periodic_label' := fun i => by simp
    exists_nsmul_of_label'_eq := fun i j h => ⟨0, by simpa using h.symm⟩ }, rfl, e.symm.bijective⟩

end Knot.LabelledGraph
