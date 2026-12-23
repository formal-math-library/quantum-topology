/-
Diagrams of rational tangles are connected.
-/
import Canon.Diagram.RationalTangle
import Canon.Lemmas.Diagram.DetachThread
import Canon.Lemmas.Diagram.RationalLoops
import Canon.Lemmas.Tangle.Pieces

/-!
# Connected diagrams of rational tangles

The diagram of a rational tangle is connected, together with the boundary of the strip: a new
crossing is joined to two of the ends.

## Main results

* `Published2.SymmetricQuandle.numPieces_rationalTangle`: a rational tangle has one connected piece.
-/

namespace Published2.SymmetricQuandle

open Equiv Diagram TangleB.PD
open Sum (inl inr)

/-- Two darts of a tangle diagram are in one connected piece. -/
abbrev pieceSetoid {a b : ℕ} (D : TangleB.PD a b) : Setoid D.Dart :=
  Perm.SameCycle.setoid D.toRaw.rotPerm ⊔ Perm.SameCycle.setoid D.toRaw.edgePerm

section

variable {a b : ℕ} (D : TangleB.PD a b)

theorem pieceSetoid_rotPerm (d : D.Dart) : pieceSetoid D d (D.toRaw.rotPerm d) :=
  (le_sup_left : Perm.SameCycle.setoid D.toRaw.rotPerm ≤ _) ⟨1, rfl⟩

theorem pieceSetoid_edge (d : D.Dart) : pieceSetoid D d (D.edge d) :=
  (le_sup_right : Perm.SameCycle.setoid D.toRaw.edgePerm ≤ _) ⟨1, rfl⟩

/-- The four darts at a crossing are in one piece. -/
theorem pieceSetoid_crossing (c : D.Crossing) (i j : ZMod 4) :
    pieceSetoid D (inl (c, i)) (inl (c, j)) := by
  have h : ∀ k : ℕ, pieceSetoid D (inl (c, i)) (inl (c, i + k)) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.cast_zero, add_zero]
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact Setoid.trans' _ ih ((congrArg (pieceSetoid D (inl (c, i + k)))
        (D.toRaw.rotPerm_apply_inl (c, i + k))).mp (pieceSetoid_rotPerm D _))
  have hj := h (j - i).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at hj

/-- A diagram has one piece if all its darts are in the piece of one of them. -/
theorem numPieces_eq_one (d : D.Dart) (h : ∀ e, pieceSetoid D d e) : numPieces D.edge = 1 := by
  refine Finset.card_eq_one.2 ⟨D.toRaw.reachStep^[Fintype.card D.Dart] {d}, ?_⟩
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_image.2 ⟨d, Finset.mem_univ _, rfl⟩, ?_⟩
  intro S hS
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hS
  exact (D.toRaw.iterate_reachStep_card_eq_of_rel (h e)).symm

end

/-- The four ends of a tangle are in one piece. -/
theorem pieceSetoid_end (D : TangleB.PD 2 2) (z w : Fin 2 ⊕ Fin 2) :
    pieceSetoid D (inr z) (inr w) := by
  let f : Perm (Fin 2 ⊕ Fin 2) :=
    (boundaryEquiv 2 2).trans ((finRotate (2 + 2)).symm.trans (boundaryEquiv 2 2).symm)
  have h : ∀ z w, ∃ k : Fin 4, f^[k] z = w := by decide
  obtain ⟨k, rfl⟩ := h z w
  induction k.val with
  | zero => exact Setoid.refl' _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Setoid.trans' _ ih (pieceSetoid_rotPerm D _)

/-- The darts in a cycle are related if each is related to the next one. -/
theorem sameCycle_le {α : Type*} [Finite α] {f : Perm α} {s : Setoid α} (h : ∀ x, s x (f x)) :
    Perm.SameCycle.setoid f ≤ s := by
  intro x y hxy
  obtain ⟨k, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq hxy
  induction k with
  | zero => exact Setoid.refl' _ _
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    exact Setoid.trans' _ (ih ⟨k, rfl⟩) (h _)

variable {T : TangleB.PD 2 2} {κ : ZMod 4 → ZMod 4} {hκ : ∀ i, κ (κ i) = i}
  {hκ' : ∀ i, κ i ≠ i} {b₁ b₂ : Fin 2 ⊕ Fin 2} {i₁ i₂ : ZMod 4} {pos : Bool}
  {hP : TangleB.PD.IsPlanar
    (detach (detach (extendEdge T.edge κ) (inr b₁) (inl (Fin.last _, i₁)))
      (inr b₂) (inl (Fin.last _, i₂)))}

/-- With a new crossing the diagram remains connected. -/
theorem pieceSetoid_addCrossing (hb : b₁ ≠ b₂) (hi : i₁ ≠ i₂) (hκi : κ i₁ ≠ i₂)
    (hT : ∀ d e, pieceSetoid T d e) :
    ∀ d e, pieceSetoid (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP) d e := by
  obtain ⟨K, hK, hKslot, hKend, hKb₁, hKb₂, hD₁, -⟩ :=
    exists_thread_detach_detach_extendEdge T.edge_edge T.edge_ne hκ hκ' hb hi hκi
  set D := addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP
  have hlast : ∀ i, pieceSetoid D (inr b₁) (inl (Fin.last _, i)) := fun i =>
    Setoid.symm' _ (Setoid.trans' _ (pieceSetoid_crossing D _ i i₁)
      ((congrArg (pieceSetoid D (inl (Fin.last _, i₁))) hD₁).mp (pieceSetoid_edge D _)))
  have hKr : ∀ z, pieceSetoid D (inr b₁) (K (inr z)) := by
    intro z
    by_cases h1 : z = b₁
    · rw [h1, hKb₁]
      exact hlast _
    by_cases h2 : z = b₂
    · rw [h2, hKb₂]
      exact hlast _
    · rw [hKend z h1 h2]
      exact pieceSetoid_end D _ _
  have hle : pieceSetoid T ≤ Setoid.comap K (pieceSetoid D) := by
    refine sup_le (sameCycle_le ?_) (sameCycle_le fun x => ?_)
    · rintro (⟨c, i⟩ | z)
      · refine (congrArg₂ (pieceSetoid D) (hKslot c i)
          ((congrArg K (T.toRaw.rotPerm_apply_inl (c, i))).trans (hKslot c (i + 1)))).mpr ?_
        exact pieceSetoid_crossing D _ _ _
      · exact Setoid.trans' (pieceSetoid D) (Setoid.symm' _ (hKr z)) (hKr _)
    · exact (congrArg (pieceSetoid D (K x)) (hK x)).mp (pieceSetoid_edge D _)
  have hall : ∀ e, pieceSetoid D (inr b₁) e := by
    rintro (⟨c, i⟩ | z)
    · induction c using Fin.lastCases with
      | last => exact hlast i
      | cast c =>
        exact (congrArg (pieceSetoid D (inr b₁)) (hKslot c i)).mp
          (Setoid.trans' (pieceSetoid D) (hKr b₁) (hle (hT (inr b₁) (inl (c, i)))))
    · exact pieceSetoid_end D _ _
  exact fun d e => Setoid.trans' _ (Setoid.symm' _ (hall d)) (hall e)

/-- The diagrams of rational tangles are connected, and so are the parts of which they are made. -/
theorem pieceSetoid_rationalAux (b : Bool) (a : List ℤ) :
    ∀ d e, pieceSetoid (rationalAux b a) d e := by
  have h0 : ∀ T : TangleB.PD 2 2, T.numCrossings = 0 → ∀ d e, pieceSetoid T d e := by
    intro T hT
    have : IsEmpty T.Crossing := by
      rw [TangleB.PD.Crossing, hT]
      infer_instance
    rintro (x | z) (y | w)
    exacts [isEmptyElim x.1, isEmptyElim x.1, isEmptyElim y.1, pieceSetoid_end T z w]
  induction a generalizing b with
  | nil => cases b <;> exact h0 _ rfl
  | cons a l ih =>
    cases b
    · exact Function.Iterate.rec (fun T : TangleB.PD 2 2 => ∀ d e, pieceSetoid T d e) (ih true)
        (fun _ => pieceSetoid_addCrossing (by decide) (by decide) (by decide)) _
    · exact Function.Iterate.rec (fun T : TangleB.PD 2 2 => ∀ d e, pieceSetoid T d e) (ih false)
        (fun _ => pieceSetoid_addCrossing (by decide) (by decide) (by decide)) _

/-- The diagram of a rational tangle is connected, together with the boundary of the strip. -/
theorem numPieces_rationalTangle (a : List ℤ) :
    numPieces (rationalTangle a).edge + (rationalTangle a).loops = 1 := by
  rw [show (rationalTangle a).loops = 0 from (rationalAux_arcs true a).1, add_zero]
  exact numPieces_eq_one _ (inr endNW) (pieceSetoid_rationalAux true a _)

end Published2.SymmetricQuandle
