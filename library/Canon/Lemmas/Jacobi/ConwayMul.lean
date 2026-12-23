import Canon.Jacobi.UnionAt
import Canon.Jacobi.Algebra
import Canon.Lemmas.Jacobi.ConwayState
import Canon.Lemmas.Jacobi.ConwayWeight
import Canon.Lemmas.Perm.CycleEmbedding
import Canon.Lemmas.Perm.SwapCycles

/-!
# The state sum of the Alexander–Conway weight system is multiplicative

The state sum of the connected sum of two closed diagrams is the product of their state sums, so
the Alexander–Conway weight system is a homomorphism of rings from the algebra of closed
diagrams.

A state of the connected sum is a pair of states. On the disjoint union of the half-edges of the
two diagrams, the boundary walk of the connected sum is the disjoint union of the two boundary
walks followed by one transposition of a half-edge of the first diagram and a half-edge of the
second: the two Wilson loops are cut at their first legs and joined. Such a transposition merges
the two cycles through its points and leaves the other cycles alone, so the connected sum has one
boundary circle exactly when both diagrams have one.

## Main results

* `List.formPerm_map_inl_append_map_inr`: the cyclic permutation of a list in a disjoint union
  that runs first through one summand and then through the other.
* `Jacobi.TangleDiagram.forall_sameCycle_unionAt`: the boundary walk of the connected sum has one
  cycle exactly when the boundary walks of both diagrams have one.
* `Jacobi.TangleDiagram.conwayState_unionAt`: the state sum is multiplicative.
* `Jacobi.conwayWeight_mul`: the Alexander–Conway weight system is multiplicative.
-/

namespace List

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The cyclic permutation of the concatenation of two nonempty lists: the cyclic permutation of
the second list, then the transposition of the last entry of the first list and the first entry
of the second, then the cyclic permutation of the first list. -/
theorem formPerm_append_cons (l₁ : List α) (h₁ : l₁ ≠ []) (b : α) (l₂ : List α) :
    formPerm (l₁ ++ b :: l₂) =
      formPerm l₁ * Equiv.swap (l₁.getLast h₁) b * formPerm (b :: l₂) := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons x l₁ ih =>
    cases l₁ with
    | nil => simp [formPerm_cons_cons]
    | cons y l₁ =>
      rw [cons_append, cons_append, formPerm_cons_cons, ← cons_append, ih (cons_ne_nil y l₁),
        formPerm_cons_cons, getLast_cons_cons]
      simp only [mul_assoc]

/-- The cyclic permutation of a list of points of the first summand of a disjoint union. -/
theorem formPerm_map_inl (l : List α) :
    formPerm (l.map Sum.inl) = Equiv.Perm.sumCongr (formPerm l) (1 : Equiv.Perm β) := by
  ext x
  rcases x with x | y
  · exact formPerm_map_apply_of_injective Sum.inl_injective l x
  · exact formPerm_apply_of_notMem (by simp)

/-- The cyclic permutation of a list of points of the second summand of a disjoint union. -/
theorem formPerm_map_inr (l : List β) :
    formPerm (l.map Sum.inr) = Equiv.Perm.sumCongr (1 : Equiv.Perm α) (formPerm l) := by
  ext x
  rcases x with x | y
  · exact formPerm_apply_of_notMem (by simp)
  · exact formPerm_map_apply_of_injective Sum.inr_injective l y

/-- The cyclic permutation of a list in a disjoint union that runs first through a nonempty list
of the first summand and then through a nonempty list of the second: the two cyclic permutations
side by side, followed by the transposition of the two first entries. -/
theorem formPerm_map_inl_append_map_inr (a : α) (l₁ : List α) (b : β) (l₂ : List β) :
    formPerm ((a :: l₁).map Sum.inl ++ (b :: l₂).map Sum.inr) =
      Equiv.swap (Sum.inl a) (Sum.inr b) *
        Equiv.Perm.sumCongr (formPerm (a :: l₁)) (formPerm (b :: l₂)) := by
  have h₁ : (a :: l₁).map (Sum.inl : α → α ⊕ β) ≠ [] := by simp
  have hlast : ((a :: l₁).map (Sum.inl : α → α ⊕ β)).getLast h₁ =
      Sum.inl ((a :: l₁).getLast (cons_ne_nil a l₁)) := by
    rw [getLast_map]
  rw [map_cons (f := (Sum.inr : β → α ⊕ β)), formPerm_append_cons _ h₁, ← map_cons, hlast,
    formPerm_map_inl, formPerm_map_inr, Equiv.mul_swap_eq_swap_mul]
  simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.Perm.coe_one, id_eq,
    formPerm_apply_getLast]
  rw [mul_assoc, Equiv.Perm.sumCongr_mul, mul_one, one_mul]

end List

namespace Equiv.Perm

variable {α β : Type*}

/-- A bijection that intertwines two permutations carries the property that all points lie on
one cycle from one to the other. -/
theorem forall_sameCycle_iff_of_equiv {f : Perm α} {g : Perm β} (ε : β ≃ α)
    (h : ∀ y, f (ε y) = ε (g y)) :
    (∀ x x', f.SameCycle x x') ↔ ∀ y y', g.SameCycle y y' := by
  refine ⟨fun H y y' => (sameCycle_iff_of_embedding h ε.injective y y').1 (H (ε y) (ε y')),
    fun H x x' => ?_⟩
  have h' := (sameCycle_iff_of_embedding h ε.injective (ε.symm x) (ε.symm x')).2 (H _ _)
  rwa [ε.apply_symm_apply, ε.apply_symm_apply] at h'

/-- Two points of the first summand lie on one cycle of a disjoint union of two permutations
exactly when they lie on one cycle of the first permutation. -/
theorem sameCycle_sumCongr_inl (σ : Perm α) (τ : Perm β) (x y : α) :
    (sumCongr σ τ).SameCycle (Sum.inl x) (Sum.inl y) ↔ σ.SameCycle x y :=
  sameCycle_iff_of_embedding (f := sumCongr σ τ) (g := σ) (ι := Sum.inl) (fun _ => rfl)
    Sum.inl_injective x y

/-- Two points of the second summand lie on one cycle of a disjoint union of two permutations
exactly when they lie on one cycle of the second permutation. -/
theorem sameCycle_sumCongr_inr (σ : Perm α) (τ : Perm β) (x y : β) :
    (sumCongr σ τ).SameCycle (Sum.inr x) (Sum.inr y) ↔ τ.SameCycle x y :=
  sameCycle_iff_of_embedding (f := sumCongr σ τ) (g := τ) (ι := Sum.inr) (fun _ => rfl)
    Sum.inr_injective x y

/-- Points of different summands lie on different cycles of a disjoint union of two
permutations. -/
theorem not_sameCycle_sumCongr_inl_inr (σ : Perm α) (τ : Perm β) (x : α) (y : β) :
    ¬ (sumCongr σ τ).SameCycle (Sum.inl x) (Sum.inr y) := by
  rintro ⟨k, hk⟩
  rw [zpow_apply_of_equivariant (f := sumCongr σ τ) (g := σ) (ι := Sum.inl) (fun _ => rfl)] at hk
  exact Sum.inl_ne_inr hk

/-- If one of the summands is empty, all points lie on one cycle of a disjoint union of two
permutations exactly when this holds for both permutations. -/
theorem forall_sameCycle_sumCongr_of_isEmpty (σ : Perm α) (τ : Perm β)
    (h : IsEmpty α ∨ IsEmpty β) :
    (∀ z w, (sumCongr σ τ).SameCycle z w) ↔
      (∀ x y, σ.SameCycle x y) ∧ ∀ x y, τ.SameCycle x y := by
  constructor
  · exact fun H => ⟨fun x y => (sameCycle_sumCongr_inl σ τ x y).1 (H _ _),
      fun x y => (sameCycle_sumCongr_inr σ τ x y).1 (H _ _)⟩
  · rintro ⟨h1, h2⟩ (x | x) (y | y)
    · exact (sameCycle_sumCongr_inl σ τ x y).2 (h1 x y)
    · rcases h with h | h
      · exact h.elim x
      · exact h.elim y
    · rcases h with h | h
      · exact h.elim y
      · exact h.elim x
    · exact (sameCycle_sumCongr_inr σ τ x y).2 (h2 x y)

/-- **Joining two cycles.** All points lie on one cycle of a disjoint union of two permutations
followed by a transposition of a point of the first summand and a point of the second exactly
when all points lie on one cycle of each of the two permutations. -/
theorem forall_sameCycle_sumCongr_mul_swap [DecidableEq α] [DecidableEq β] [Finite α] [Finite β]
    (σ : Perm α) (τ : Perm β) (a : α) (b : β) :
    (∀ z w, (sumCongr σ τ * swap (Sum.inl a) (Sum.inr b)).SameCycle z w) ↔
      (∀ x y, σ.SameCycle x y) ∧ ∀ x y, τ.SameCycle x y := by
  have hne := not_sameCycle_sumCongr_inl_inr σ τ a b
  have hlr := not_sameCycle_sumCongr_inl_inr σ τ
  have hrl : ∀ (y : β) (x : α), ¬ (sumCongr σ τ).SameCycle (Sum.inr y) (Sum.inl x) :=
    fun y x H => hlr x y H.symm
  simp only [sameCycle_mul_swap_iff_of_not_sameCycle hne]
  constructor
  · intro H
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · rcases H (Sum.inl x) (Sum.inl y) with h1 | ⟨-, h2⟩ | ⟨h1, -⟩
      · exact (sameCycle_sumCongr_inl σ τ x y).1 h1
      · exact absurd h2 (hrl b y)
      · exact absurd h1 (hlr x b)
    · rcases H (Sum.inr x) (Sum.inr y) with h1 | ⟨h1, -⟩ | ⟨-, h2⟩
      · exact (sameCycle_sumCongr_inr σ τ x y).1 h1
      · exact absurd h1 (hrl x a)
      · exact absurd h2 (hlr a y)
  · rintro ⟨h1, h2⟩ (x | x) (y | y)
    · exact Or.inl ((sameCycle_sumCongr_inl σ τ x y).2 (h1 x y))
    · exact Or.inr (Or.inl ⟨(sameCycle_sumCongr_inl σ τ x a).2 (h1 x a),
        (sameCycle_sumCongr_inr σ τ b y).2 (h2 b y)⟩)
    · exact Or.inr (Or.inr ⟨(sameCycle_sumCongr_inr σ τ x b).2 (h2 x b),
        (sameCycle_sumCongr_inl σ τ a y).2 (h1 a y)⟩)
    · exact Or.inl ((sameCycle_sumCongr_inr σ τ x y).2 (h2 x y))

end Equiv.Perm

namespace Jacobi

namespace TangleDiagram

open Equiv

variable (D E : TangleDiagram Unit)

/-- The rotation of the half-edges of the connected sum of `D` and `E` in the state `s`, written
out on the disjoint unions of the vertices and of the legs: the legs are those of `D` followed by
those of `E`. -/
def unionRot (s : D.V ⊕ E.V → Bool) : Perm (HalfEdge (D.V ⊕ E.V) (D.L ⊕ E.L)) :=
  Equiv.sumCongr
    (Equiv.prodShear (Equiv.refl (D.V ⊕ E.V)) fun v =>
      if s v then finRotate 3 else (finRotate 3).symm)
    ((D.legs ()).map Sum.inl ++ (E.legs ()).map Sum.inr).formPerm⁻¹

/-- The sign of a state of the connected sum, written out. -/
theorem stateSign_unionAt (s : D.V ⊕ E.V → Bool) :
    (unionAt () D E).stateSign s = D.stateSign (s ∘ Sum.inl) * E.stateSign (s ∘ Sum.inr) :=
  Fintype.prod_sum_type fun v => if s v then (1 : ℤ) else -1

/-- The rotation of the connected sum at a leg: the leg before it in the list of the legs of the
first diagram followed by the legs of the second. -/
theorem unionRot_inr (s : D.V ⊕ E.V → Bool) (w : D.L ⊕ E.L) :
    unionRot D E s (Sum.inr w) =
      Sum.inr (((D.legs ()).map Sum.inl ++ (E.legs ()).map Sum.inr).formPerm⁻¹ w) :=
  rfl

/-- The edges of the connected sum, on the disjoint union of the half-edges of the two
diagrams. -/
theorem sum_pair_sumEquiv (z : HalfEdge D.V D.L ⊕ HalfEdge E.V E.L) :
    (D.graph.sum E.graph).pair (Diagram.sumEquiv D.V E.V D.L E.L z) =
      Diagram.sumEquiv D.V E.V D.L E.L (Perm.sumCongr D.graph.pair E.graph.pair z) := by
  rcases z with x | y
  · exact Diagram.sum_pair_inl D.graph E.graph x
  · exact Diagram.sum_pair_inr D.graph E.graph y

/-- The two rotations side by side at a leg, seen in the connected sum. -/
theorem sumEquiv_sumCongr_ribbonRot_map (s : D.V ⊕ E.V → Bool) (w : D.L ⊕ E.L) :
    Diagram.sumEquiv D.V E.V D.L E.L
        (Perm.sumCongr (D.ribbonRot (s ∘ Sum.inl)) (E.ribbonRot (s ∘ Sum.inr))
          (Sum.map Sum.inr Sum.inr w)) =
      Sum.inr (Perm.sumCongr (D.legs ()).formPerm⁻¹ (E.legs ()).formPerm⁻¹ w) := by
  rcases w with l | l <;> rfl

/-- **The boundary walk of the connected sum when one of the diagrams has no legs**: on the
disjoint union of the half-edges it is the disjoint union of the two boundary walks. -/
theorem unionFace_sumEquiv_of_nil (h : D.legs () = [] ∨ E.legs () = []) (s : D.V ⊕ E.V → Bool)
    (z : HalfEdge D.V D.L ⊕ HalfEdge E.V E.L) :
    (unionRot D E s * (D.graph.sum E.graph).pair) (Diagram.sumEquiv D.V E.V D.L E.L z) =
      Diagram.sumEquiv D.V E.V D.L E.L
        (Perm.sumCongr (D.ribbonFace (s ∘ Sum.inl)) (E.ribbonFace (s ∘ Sum.inr)) z) := by
  have hP : ((D.legs ()).map Sum.inl ++ (E.legs ()).map Sum.inr).formPerm⁻¹ =
      Perm.sumCongr (D.legs ()).formPerm⁻¹ (E.legs ()).formPerm⁻¹ := by
    rcases h with h | h
    · rw [h, List.map_nil, List.nil_append, List.formPerm_map_inr, List.formPerm_nil,
        Perm.sumCongr_inv]
    · rw [h, List.map_nil, List.append_nil, List.formPerm_map_inl, List.formPerm_nil,
        Perm.sumCongr_inv]
  have hrot : ∀ z' : HalfEdge D.V D.L ⊕ HalfEdge E.V E.L,
      unionRot D E s (Diagram.sumEquiv D.V E.V D.L E.L z') =
        Diagram.sumEquiv D.V E.V D.L E.L
          (Perm.sumCongr (D.ribbonRot (s ∘ Sum.inl)) (E.ribbonRot (s ∘ Sum.inr)) z') := by
    rintro ((x | l) | (x | l))
    · rfl
    · exact (unionRot_inr D E s (Sum.inl l)).trans (by rw [hP]; rfl)
    · rfl
    · exact (unionRot_inr D E s (Sum.inr l)).trans (by rw [hP]; rfl)
  rw [Perm.mul_apply, sum_pair_sumEquiv, hrot]
  rcases z with x | y <;> rfl

/-- **The boundary walk of the connected sum of two diagrams with legs**: on the disjoint union
of the half-edges it is the disjoint union of the two boundary walks, after the transposition of
the half-edges that are joined to the first legs of the two diagrams. -/
theorem unionFace_sumEquiv_of_cons {a : D.L} {l₁ : List D.L} {b : E.L} {l₂ : List E.L}
    (hD : D.legs () = a :: l₁) (hE : E.legs () = b :: l₂) (s : D.V ⊕ E.V → Bool)
    (z : HalfEdge D.V D.L ⊕ HalfEdge E.V E.L) :
    (unionRot D E s * (D.graph.sum E.graph).pair) (Diagram.sumEquiv D.V E.V D.L E.L z) =
      Diagram.sumEquiv D.V E.V D.L E.L
        ((Perm.sumCongr (D.ribbonFace (s ∘ Sum.inl)) (E.ribbonFace (s ∘ Sum.inr)) *
          swap (Sum.inl (D.graph.pair (Sum.inr a))) (Sum.inr (E.graph.pair (Sum.inr b)))) z) := by
  have hP : ((D.legs ()).map Sum.inl ++ (E.legs ()).map Sum.inr).formPerm⁻¹ =
      Perm.sumCongr (D.legs ()).formPerm⁻¹ (E.legs ()).formPerm⁻¹ *
        swap (Sum.inl a) (Sum.inr b) := by
    rw [hD, hE, List.formPerm_map_inl_append_map_inr, mul_inv_rev, swap_inv, Perm.sumCongr_inv]
  have hι : Function.Injective
      (Sum.map Sum.inr Sum.inr : D.L ⊕ E.L → HalfEdge D.V D.L ⊕ HalfEdge E.V E.L) :=
    Sum.map_injective.2 ⟨Sum.inr_injective, Sum.inr_injective⟩
  have hleg : ∀ w : D.L ⊕ E.L, unionRot D E s (Sum.inr w) =
      Diagram.sumEquiv D.V E.V D.L E.L
        ((Perm.sumCongr (D.ribbonRot (s ∘ Sum.inl)) (E.ribbonRot (s ∘ Sum.inr)) *
            swap (Sum.inl (Sum.inr a)) (Sum.inr (Sum.inr b)) :
              Perm (HalfEdge D.V D.L ⊕ HalfEdge E.V E.L)) (Sum.map Sum.inr Sum.inr w)) := by
    intro w
    rw [unionRot_inr, hP, Perm.mul_apply, Perm.mul_apply,
      ← sumEquiv_sumCongr_ribbonRot_map D E s, ← hι.swap_apply]
    rfl
  have hrot : ∀ z' : HalfEdge D.V D.L ⊕ HalfEdge E.V E.L,
      unionRot D E s (Diagram.sumEquiv D.V E.V D.L E.L z') =
        Diagram.sumEquiv D.V E.V D.L E.L
          ((Perm.sumCongr (D.ribbonRot (s ∘ Sum.inl)) (E.ribbonRot (s ∘ Sum.inr)) *
              swap (Sum.inl (Sum.inr a)) (Sum.inr (Sum.inr b)) :
                Perm (HalfEdge D.V D.L ⊕ HalfEdge E.V E.L)) z') := by
    rintro ((x | l) | (x | l))
    · rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by simp) (by simp)]
      rfl
    · exact hleg (Sum.inl l)
    · rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by simp) (by simp)]
      rfl
    · exact hleg (Sum.inr l)
  have hmul : (Perm.sumCongr (D.ribbonRot (s ∘ Sum.inl)) (E.ribbonRot (s ∘ Sum.inr)) *
        swap (Sum.inl (Sum.inr a)) (Sum.inr (Sum.inr b)) *
        Perm.sumCongr D.graph.pair E.graph.pair : Perm (HalfEdge D.V D.L ⊕ HalfEdge E.V E.L)) =
      Perm.sumCongr (D.ribbonFace (s ∘ Sum.inl)) (E.ribbonFace (s ∘ Sum.inr)) *
        swap (Sum.inl (D.graph.pair (Sum.inr a))) (Sum.inr (E.graph.pair (Sum.inr b))) := by
    rw [mul_assoc, swap_mul_eq_mul_swap, ← mul_assoc, Perm.sumCongr_mul, Perm.sumCongr_inv]
    simp [ribbonFace, Perm.inv_def]
  rw [Perm.mul_apply, sum_pair_sumEquiv, hrot, ← hmul]
  rfl

/-- A closed diagram without legs has no half-edges: every trivalent vertex is joined to a
leg. -/
theorem isEmpty_halfEdge_of_legs_eq_nil (h : D.legs () = []) : IsEmpty (HalfEdge D.V D.L) := by
  have hL : IsEmpty D.L := ⟨fun l => by
    obtain ⟨u, hu⟩ := D.legs_cover l
    rw [h] at hu
    exact List.not_mem_nil hu⟩
  have hV : IsEmpty D.V := ⟨fun v => by
    obtain ⟨l, -⟩ := D.linked_leg v
    exact hL.false l⟩
  exact ⟨fun x => x.elim (fun y => hV.false y.1) hL.false⟩

/-- **The boundary circles of a connected sum.**  In a state of the connected sum of two closed
diagrams the boundary walk runs through all half-edges in one cycle exactly when this holds for
both diagrams, in the restrictions of the state. -/
theorem forall_sameCycle_unionAt (s : D.V ⊕ E.V → Bool) :
    (∀ x y, ((unionAt () D E).ribbonFace s).SameCycle x y) ↔
      (∀ x y, (D.ribbonFace (s ∘ Sum.inl)).SameCycle x y) ∧
        ∀ x y, (E.ribbonFace (s ∘ Sum.inr)).SameCycle x y := by
  change (∀ x y : HalfEdge (D.V ⊕ E.V) (D.L ⊕ E.L),
    (unionRot D E s * (D.graph.sum E.graph).pair).SameCycle x y) ↔ _
  have := D.graph.finite_halfEdge
  have := E.graph.finite_halfEdge
  rcases hD : D.legs () with _ | ⟨a, l₁⟩
  · rw [Perm.forall_sameCycle_iff_of_equiv (Diagram.sumEquiv D.V E.V D.L E.L)
      (unionFace_sumEquiv_of_nil D E (Or.inl hD) s)]
    exact Perm.forall_sameCycle_sumCongr_of_isEmpty _ _
      (Or.inl (D.isEmpty_halfEdge_of_legs_eq_nil hD))
  · rcases hE : E.legs () with _ | ⟨b, l₂⟩
    · rw [Perm.forall_sameCycle_iff_of_equiv (Diagram.sumEquiv D.V E.V D.L E.L)
        (unionFace_sumEquiv_of_nil D E (Or.inr hE) s)]
      exact Perm.forall_sameCycle_sumCongr_of_isEmpty _ _
        (Or.inr (E.isEmpty_halfEdge_of_legs_eq_nil hE))
    · rw [Perm.forall_sameCycle_iff_of_equiv (Diagram.sumEquiv D.V E.V D.L E.L)
        (unionFace_sumEquiv_of_cons D E hD hE s)]
      exact Perm.forall_sameCycle_sumCongr_mul_swap _ _ _ _

/-- The state sum of the connected sum of two closed diagrams is the product of their state
sums: a state of the connected sum is a pair of states, and its ribbon graph has one boundary
circle exactly when both ribbon graphs have one. -/
theorem conwayState_unionAt (D E : TangleDiagram Unit) :
    (unionAt () D E).conwayState = D.conwayState * E.conwayState := by
  have key : ∀ s : D.V ⊕ E.V → Bool,
      (if ∀ x y, ((unionAt () D E).ribbonFace s).SameCycle x y then (unionAt () D E).stateSign s
        else 0) =
      (if ∀ x y, (D.ribbonFace (s ∘ Sum.inl)).SameCycle x y then D.stateSign (s ∘ Sum.inl)
        else 0) *
      (if ∀ x y, (E.ribbonFace (s ∘ Sum.inr)).SameCycle x y then E.stateSign (s ∘ Sum.inr)
        else 0) := by
    intro s
    rw [stateSign_unionAt]
    by_cases h1 : ∀ x y, (D.ribbonFace (s ∘ Sum.inl)).SameCycle x y
    · by_cases h2 : ∀ x y, (E.ribbonFace (s ∘ Sum.inr)).SameCycle x y
      · rw [if_pos ((forall_sameCycle_unionAt D E s).2 ⟨h1, h2⟩), if_pos h1, if_pos h2]
      · rw [if_neg fun h => h2 ((forall_sameCycle_unionAt D E s).1 h).2, if_neg h2, mul_zero]
    · rw [if_neg fun h => h1 ((forall_sameCycle_unionAt D E s).1 h).1, if_neg h1, zero_mul]
  calc (unionAt () D E).conwayState
      = ∑ s : D.V ⊕ E.V → Bool,
          (if ∀ x y, (D.ribbonFace (s ∘ Sum.inl)).SameCycle x y then D.stateSign (s ∘ Sum.inl)
            else 0) *
          (if ∀ x y, (E.ribbonFace (s ∘ Sum.inr)).SameCycle x y then E.stateSign (s ∘ Sum.inr)
            else 0) := Finset.sum_congr rfl fun s _ => key s
    _ = ∑ p : (D.V → Bool) × (E.V → Bool),
          (if ∀ x y, (D.ribbonFace p.1).SameCycle x y then D.stateSign p.1 else 0) *
          (if ∀ x y, (E.ribbonFace p.2).SameCycle x y then E.stateSign p.2 else 0) :=
        Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow D.V E.V Bool) _ _ fun s => rfl
    _ = D.conwayState * E.conwayState := by
        rw [Fintype.sum_prod_type, conwayState, conwayState, Finset.sum_mul_sum]

end TangleDiagram

/-- The Alexander–Conway weight system is multiplicative for the connected sum of closed
diagrams. -/
theorem conwayWeight_mul (k : Type*) [CommRing k] [Invertible (2 : k)] (x y : ClosedSpace k) :
    conwayWeight k (x * y) = conwayWeight k x * conwayWeight k y := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => simp
    | hof E =>
      rw [ClosedSpace.of_mul_of, conwayWeight_of, conwayWeight_of, conwayWeight_of,
        TangleDiagram.conwayState_unionAt, Int.cast_mul]
    | hadd a b ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add]
    | hsmul r a ha =>
      rw [mul_smul_comm, map_smul, map_smul, ha, smul_eq_mul, smul_eq_mul, mul_left_comm]
  | hadd a b ha hb => rw [add_mul, map_add, map_add, ha, hb, add_mul]
  | hsmul r a ha =>
    rw [smul_mul_assoc, map_smul, map_smul, ha, smul_eq_mul, smul_eq_mul, mul_assoc]

end Jacobi
