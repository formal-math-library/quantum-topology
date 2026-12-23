import Canon.Lemmas.Jacobi.ConwayState
import Canon.Lemmas.Perm.LocalCycle
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Local identities for the state sum of closed diagrams

The states of a closed diagram are grouped by their values away from a few chosen trivalent
vertices. Within a group the boundary walks differ by rotations of the slots of the chosen
vertices, so an identity between state sums that holds for every permutation of these slots in
place of the rest of the diagram holds for the diagram.

* `Jacobi.TangleDiagram.ribbonRot_extend`: the rotation in a state that is changed at the chosen
  vertices.
* `Jacobi.TangleDiagram.sum_stateSumOf_eq_zero_of_local`: the reduction of a linear relation
  between state sums to the slots of the chosen vertices.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Equiv

variable (D : TangleDiagram Unit) {m : ℕ}

/-- At a trivalent vertex the rotation of a state turns the slots forwards or backwards,
as the state says. -/
theorem ribbonRot_apply_inl (s : D.V → Bool) (v : D.V) (i : Fin 3) :
    D.ribbonRot s (Sum.inl (v, i)) =
      Sum.inl (v, if s v then finRotate 3 i else (finRotate 3).symm i) := by
  unfold ribbonRot
  rw [Equiv.sumCongr_apply, Sum.map_inl]
  by_cases h : s v <;> simp [Equiv.prodShear, h]

/-- On the legs the rotation of a state goes backwards along the list of the legs. -/
theorem ribbonRot_apply_inr (s : D.V → Bool) (l : D.L) :
    D.ribbonRot s (Sum.inr l) = Sum.inr (((D.legs ()).formPerm)⁻¹ l) := by
  unfold ribbonRot
  rw [Equiv.sumCongr_apply, Sum.map_inr]

/-- The boundary walk at a half-edge whose edge ends at the slot `j` of a vertex in the state
`true` goes on to the slot `j + 1`. -/
theorem ribbonFace_apply_of_pair (s : D.V → Bool) {x : HalfEdge D.V D.L} {w : D.V} {j : Fin 3}
    (h : D.graph.pair x = Sum.inl (w, j)) (hs : s w = true) :
    D.ribbonFace s x = Sum.inl (w, j + 1) := by
  rw [ribbonFace, Perm.mul_apply, h, ribbonRot_apply_inl, if_pos hs, finRotate_apply]

/-- The slots of the chosen vertices `vert u`, counted at each from the slot `off u`. -/
def slotEmb (vert : Fin m ↪ D.V) (off : Fin m → Fin 3) :
    Fin m × Fin 3 ↪ HalfEdge D.V D.L where
  toFun p := Sum.inl (vert p.1, off p.1 + p.2)
  inj' := by
    rintro ⟨u, i⟩ ⟨u', i'⟩ h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    obtain rfl := vert.injective h.1
    rw [add_right_inj] at h
    rw [h.2]

/-- The slot `i` of the `u`-th chosen vertex is its half-edge in position `off u + i`. -/
theorem slotEmb_apply (vert : Fin m ↪ D.V) (off : Fin m → Fin 3) (u : Fin m) (i : Fin 3) :
    D.slotEmb vert off (u, i) = Sum.inl (vert u, off u + i) := rfl

/-- Every half-edge at a chosen vertex is one of its slots. -/
theorem inl_eq_slotEmb (vert : Fin m ↪ D.V) (off : Fin m → Fin 3) (u : Fin m) (j : Fin 3) :
    (Sum.inl (vert u, j) : HalfEdge D.V D.L) = D.slotEmb vert off (u, j - off u) := by
  rw [slotEmb_apply, add_sub_cancel]

/-- A half-edge at a vertex that is not chosen is not a slot. -/
theorem inl_notMem_range_slotEmb (vert : Fin m ↪ D.V) (off : Fin m → Fin 3) {v : D.V}
    (hv : ¬ ∃ u, vert u = v) (i : Fin 3) :
    (Sum.inl (v, i) : HalfEdge D.V D.L) ∉ Set.range (D.slotEmb vert off) := by
  rintro ⟨⟨u, j⟩, h⟩
  rw [slotEmb_apply] at h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at h
  exact hv ⟨u, h.1⟩

/-- A leg is not a slot. -/
theorem inr_notMem_range_slotEmb (vert : Fin m ↪ D.V) (off : Fin m → Fin 3) (l : D.L) :
    (Sum.inr l : HalfEdge D.V D.L) ∉ Set.range (D.slotEmb vert off) := by
  rintro ⟨⟨u, j⟩, h⟩
  rw [slotEmb_apply] at h
  exact Sum.inl_ne_inr h

end TangleDiagram

/-- The change of the rotation at the slots of `m` vertices when the state is changed from all
`true` to `t`: the slots of a vertex with `t u = false` are rotated by one step. -/
def flipRot {m : ℕ} (t : Fin m → Bool) : Equiv.Perm (Fin m × Fin 3) :=
  Equiv.prodShear (Equiv.refl _) fun u => if t u then 1 else finRotate 3

/-- The rotation of the slots for a state `t` leaves the slots of the vertices with `t u`
true in place and turns the others by one step. -/
theorem flipRot_apply {m : ℕ} (t : Fin m → Bool) (u : Fin m) (i : Fin 3) :
    flipRot t (u, i) = (u, if t u then i else i + 1) := by
  by_cases h : t u <;> simp [flipRot, Equiv.prodShear, h]

/-- The sign of a state of `m` vertices. -/
def flipSign {m : ℕ} (t : Fin m → Bool) : ℤ :=
  ∏ u, if t u then 1 else -1

namespace TangleDiagram

open Equiv

variable (D : TangleDiagram Unit) {m : ℕ}

/-- The rotation in the state that is `t` at the chosen vertices and `s` elsewhere is the
rotation in the state that is `true` at the chosen vertices and `s` elsewhere, followed by the
rotation of the slots of the chosen vertices with `t u = false`. -/
theorem ribbonRot_extend (vert : Fin m ↪ D.V) (off : Fin m → Fin 3) (s : D.V → Bool)
    (t : Fin m → Bool) :
    D.ribbonRot (Function.extend vert t s) =
      (flipRot t).viaEmbedding (D.slotEmb vert off) *
        D.ribbonRot (Function.extend vert (fun _ => true) s) := by
  ext x
  rw [Perm.mul_apply]
  rcases x with ⟨v, i⟩ | l
  · rw [ribbonRot_apply_inl, ribbonRot_apply_inl]
    by_cases hv : ∃ u, vert u = v
    · obtain ⟨u, rfl⟩ := hv
      rw [vert.injective.extend_apply, vert.injective.extend_apply, if_pos rfl,
        D.inl_eq_slotEmb vert off u (finRotate 3 i), Perm.viaEmbedding_apply, flipRot_apply,
        slotEmb_apply]
      by_cases ht : t u
      · simp [ht]
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq, true_and]
        rw [finRotate_apply]
        revert i
        generalize off u = o
        revert o
        decide
    · rw [Function.extend_apply' _ _ _ hv, Function.extend_apply' _ _ _ hv,
        Perm.viaEmbedding_apply_of_notMem _ _ _ (D.inl_notMem_range_slotEmb vert off hv _)]
  · rw [ribbonRot_apply_inr, ribbonRot_apply_inr,
      Perm.viaEmbedding_apply_of_notMem _ _ _ (D.inr_notMem_range_slotEmb vert off _)]

/-- The sign of the state that is `t` at the chosen vertices and `s` elsewhere. -/
theorem stateSign_extend (vert : Fin m ↪ D.V) (s : D.V → Bool) (t : Fin m → Bool) :
    D.stateSign (Function.extend vert t s) =
      flipSign t * D.stateSign (Function.extend vert (fun _ => true) s) := by
  unfold stateSign flipSign
  have h1 : ∀ v : D.V, (if Function.extend vert t s v then (1 : ℤ) else -1) =
      (if Function.extend vert t (fun _ => true) v then 1 else -1) *
        (if Function.extend vert (fun _ => true) s v then 1 else -1) := by
    intro v
    by_cases hv : ∃ u, vert u = v
    · obtain ⟨u, rfl⟩ := hv
      rw [vert.injective.extend_apply, vert.injective.extend_apply,
        vert.injective.extend_apply, if_pos rfl, mul_one]
    · rw [Function.extend_apply' _ _ _ hv, Function.extend_apply' _ _ _ hv,
        Function.extend_apply' _ _ _ hv, if_pos rfl, one_mul]
  rw [Finset.prod_congr rfl fun v _ => h1 v, Finset.prod_mul_distrib]
  congr 1
  refine (Fintype.prod_of_injective vert vert.injective _ _ (fun v hv => ?_) fun u => ?_).symm
  · rw [Function.extend_apply' _ _ _ (fun ⟨u, hu⟩ => hv ⟨u, hu⟩), if_pos rfl]
  · rw [vert.injective.extend_apply]

/-- Changing a state at the chosen vertices to its own values there gives it back. -/
theorem extend_comp_extend (vert : Fin m ↪ D.V) (s : D.V → Bool) (t : Fin m → Bool) :
    Function.extend vert (s ∘ vert) (Function.extend vert t s) = s := by
  funext v
  by_cases hv : ∃ u, vert u = v
  · obtain ⟨u, rfl⟩ := hv
    rw [vert.injective.extend_apply, Function.comp_apply]
  · rw [Function.extend_apply' _ _ _ hv, Function.extend_apply' _ _ _ hv]

/-- A sum over all states, counted `2 ^ m` times, is the sum over all states `s` and all states
`t` of the chosen vertices of the values at the state that is `t` at the chosen vertices and `s`
elsewhere. -/
theorem two_pow_mul_sum_state (vert : Fin m ↪ D.V) (f : (D.V → Bool) → ℤ) :
    (2 : ℤ) ^ m * ∑ s, f s = ∑ s, ∑ t : Fin m → Bool, f (Function.extend vert t s) := by
  let Φ : (D.V → Bool) × (Fin m → Bool) ≃ (D.V → Bool) × (Fin m → Bool) :=
    { toFun := fun p => (Function.extend vert p.2 p.1, p.1 ∘ vert)
      invFun := fun p => (Function.extend vert p.2 p.1, p.1 ∘ vert)
      left_inv := fun p => Prod.ext (D.extend_comp_extend vert p.1 p.2)
        (Function.extend_comp vert.injective _ _)
      right_inv := fun p => Prod.ext (D.extend_comp_extend vert p.1 p.2)
        (Function.extend_comp vert.injective _ _) }
  have h1 : ∑ s, ∑ t : Fin m → Bool, f (Function.extend vert t s) =
      ∑ p : (D.V → Bool) × (Fin m → Bool), f p.1 := by
    rw [← Φ.sum_comp fun p => f p.1, Fintype.sum_prod_type]
    rfl
  rw [h1, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  change _ = ∑ _y : Fin m → Bool, f s
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- The state sum with the pairing of the half-edges replaced by a permutation `P`: the sum of
the signs of the states in which the rotation followed after `P` runs through all half-edges in
one cycle. For the pairing of the diagram it is the state sum `conwayState`. -/
def stateSumOf (P : Perm (HalfEdge D.V D.L)) : ℤ :=
  ∑ s : D.V → Bool, if ∀ x y, (D.ribbonRot s * P).SameCycle x y then D.stateSign s else 0

/-- The state sum of a diagram is the state sum of its pairing of half-edges. -/
theorem conwayState_eq_stateSumOf : D.conwayState = D.stateSumOf D.graph.pair := rfl

/-- **Local identities.** Choose `m ≥ 1` trivalent vertices of a closed diagram. Suppose that
for each term `j` of a linear combination of state sums, taken for permutations `P j` in place
of the pairing, the boundary walk in the state that is `t` at the chosen vertices is one cycle
exactly when `κ j t`, a permutation of the slots of the chosen vertices, followed after the
boundary walk for a fixed pairing `P₀` in the state that is `true` at the chosen vertices, is
one cycle. If the corresponding relation holds with every permutation `R` of the slots in
place of that boundary walk, where `R` has the values that the boundary walk is known to have,
then the linear combination of the state sums vanishes. -/
theorem sum_stateSumOf_eq_zero_of_local {J : Type*} [Fintype J] [NeZero m] (vert : Fin m ↪ D.V)
    (off : Fin m → Fin 3) (pins : List ((Fin m × Fin 3) × (Fin m × Fin 3))) (c : J → ℤ)
    (κ : J → (Fin m → Bool) → Perm (Fin m × Fin 3)) (P : J → Perm (HalfEdge D.V D.L))
    (P₀ : Perm (HalfEdge D.V D.L))
    (hκ : ∀ j s t, (∀ x y, (D.ribbonRot (Function.extend vert t s) * P j).SameCycle x y) ↔
      ∀ x y, ((κ j t).viaEmbedding (D.slotEmb vert off) *
        (D.ribbonRot (Function.extend vert (fun _ => true) s) * P₀)).SameCycle x y)
    (hfin : ∀ R : Perm (Fin m × Fin 3), (∀ p ∈ pins, R p.1 = p.2) →
      ∑ j, ∑ t, (if ∀ x y, (κ j t * R).SameCycle x y then c j * flipSign t else 0) = 0)
    (hpins : ∀ s : D.V → Bool, (∀ u, s (vert u) = true) → ∀ p ∈ pins,
      (D.ribbonRot s * P₀) (D.slotEmb vert off p.1) = D.slotEmb vert off p.2) :
    ∑ j, c j * D.stateSumOf (P j) = 0 := by
  set e := D.slotEmb vert off with he
  have h1 : ∀ j, (2 : ℤ) ^ m * D.stateSumOf (P j) = ∑ s, ∑ t : Fin m → Bool,
      if ∀ x y, ((κ j t).viaEmbedding e *
        (D.ribbonRot (Function.extend vert (fun _ => true) s) * P₀)).SameCycle x y
      then flipSign t * D.stateSign (Function.extend vert (fun _ => true) s) else 0 := by
    intro j
    rw [stateSumOf, D.two_pow_mul_sum_state vert]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    exact if_congr (hκ j s t) (D.stateSign_extend vert s t) rfl
  have h2 : ∀ s : D.V → Bool, ∑ j, ∑ t : Fin m → Bool,
      (if ∀ x y, ((κ j t).viaEmbedding e *
        (D.ribbonRot (Function.extend vert (fun _ => true) s) * P₀)).SameCycle x y
      then c j * flipSign t else 0) = 0 := by
    intro s
    rw [← Fintype.sum_prod_type']
    refine Perm.sum_ite_forall_sameCycle_viaEmbedding_eq_zero e
      (fun q : J × (Fin m → Bool) => c q.1 * flipSign q.2) (fun q => κ q.1 q.2) pins ?_ _ ?_
    · intro R hR
      rw [Fintype.sum_prod_type]
      exact hfin R hR
    · exact hpins _ fun u => by rw [vert.injective.extend_apply]
  have h3 : (2 : ℤ) ^ m * ∑ j, c j * D.stateSumOf (P j) = 0 := by
    rw [Finset.mul_sum]
    have : ∀ j, (2 : ℤ) ^ m * (c j * D.stateSumOf (P j)) = ∑ s, ∑ t : Fin m → Bool,
        D.stateSign (Function.extend vert (fun _ => true) s) *
          if ∀ x y, ((κ j t).viaEmbedding e *
            (D.ribbonRot (Function.extend vert (fun _ => true) s) * P₀)).SameCycle x y
          then c j * flipSign t else 0 := by
      intro j
      rw [mul_left_comm, h1 j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs
      · ring
      · simp
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp_rw [← Finset.mul_sum]
    rw [h2 s, mul_zero]
  exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero _ two_ne_zero)

end TangleDiagram

end Jacobi
