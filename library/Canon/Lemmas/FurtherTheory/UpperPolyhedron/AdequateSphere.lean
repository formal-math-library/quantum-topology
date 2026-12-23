/-
The upper polyhedron of a connected adequate diagram.
-/
import Canon.Lemmas.Diagram.Reduced
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.AdequateFaces
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Sphere
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The upper polyhedron of a connected adequate diagram

The nodes of the upper ball and the edges between them make a planar forest, so there are no more
shaded faces than trees.  White faces, shaded faces and ideal vertices make a surface of genus zero,
and by their numbers it is a single sphere if the diagram is connected.

## Main results

* `Setoid.card_quotient_add_le_of_bridges`: joining classes in pairs.
* `FurtherTheory.sup_alongStrand_eq_top`: the upper polyhedron is connected.
-/

/-- **Bridges.**  Let some classes of `r` be joined in pairs, and let each pair be separated by a
set of classes that does not separate the other pairs.  Then every pair lowers the number of
classes. -/
theorem Setoid.card_quotient_add_le_of_bridges {X α : Type*} [Finite X] [Finite α] {r s : Setoid X}
    (hrs : r ≤ s) {u v : α → X} (huv : ∀ a, s (u a) (v a)) (T : α → Set X)
    (hT : ∀ a x y, r x y → (x ∈ T a ↔ y ∈ T a)) (hu : ∀ a, u a ∈ T a) (hv : ∀ a, v a ∉ T a)
    (h : ∀ a b, b ≠ a → (u b ∈ T a ↔ v b ∈ T a)) :
    Nat.card (Quotient s) + Nat.card α ≤ Nat.card (Quotient r) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite (Quotient r)
  have := Fintype.ofFinite (Quotient s)
  -- functions on the new classes and the indicators of the sets are independent
  let χ (a : α) : Quotient r → ℚ :=
    Quotient.lift (fun x => if x ∈ T a then 1 else 0) fun x y h => by simp only [hT a x y h]
  let F : (Quotient s → ℚ) × (α → ℚ) →ₗ[ℚ] (Quotient r → ℚ) :=
    (LinearMap.funLeft ℚ ℚ (Quotient.map id fun _ _ h => hrs h)).coprod
      (Fintype.linearCombination ℚ χ)
  have hF : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨g, ε⟩ hp
    have h₁ (x : X) : g (Quotient.mk _ x) + ∑ a, ε a * (if x ∈ T a then 1 else 0) = 0 := by
      simpa [F, χ, Fintype.linearCombination_apply, LinearMap.funLeft_apply] using
        congrFun hp (Quotient.mk _ x)
    have hε : ε = 0 := funext fun b => by
      have h₂ := (h₁ (u b)).trans (h₁ (v b)).symm
      rw [Quotient.sound (huv b), add_right_inj, ← sub_eq_zero, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single b] at h₂
      · simpa [hu, hv] using h₂
      · intro a _ hab
        simp [h a b hab.symm]
      · simp
    refine Prod.ext (funext fun q => ?_) hε
    induction q using Quotient.inductionOn with
    | _ x => simpa [hε] using h₁ x
  simpa [Nat.card_eq_fintype_card] using LinearMap.finrank_le_finrank_of_injective hF

open Equiv Equiv.Perm CombinatorialMapB Diagram Relation
open SkeinStructure.Guts

namespace FurtherTheory

variable {P : PD} {w : Perm (UnderEnd P)}

/-- The walk round the nodes of the upper ball, from one end of the diagram to the next. -/
noncomputable abbrev nodeWalk (w : Perm (UnderEnd P)) : Perm P.Dart :=
  P.nextCorner * (ofSubtype w)⁻¹

/-- The permutation that smooths the crossings as the all-`A` state does. -/
abbrev allASmoothing (P : PD) : Perm P.Dart := ofSubtype (throughCrossing P) * P.rotPerm

/-- A permutation of the undercrossing ends, seen among all ends. -/
theorem ofSubtype_underEnd (f : Perm (UnderEnd P)) (e : UnderEnd P) : ofSubtype f e.1 = (f e).1 :=
  ofSubtype_apply_of_mem f e.2

/-- A permutation of the undercrossing ends leaves the other ends in place. -/
theorem ofSubtype_of_isOver (f : Perm (UnderEnd P)) {d : P.Dart} (hd : ¬P.isOver d = false) :
    ofSubtype f d = d :=
  ofSubtype_apply_of_not_mem f hd

/-- Every new white face takes a node away. -/
theorem card_nodeWalk_add_le (w : Perm (UnderEnd P)) :
    Nat.card (Quotient (SameCycle.setoid (nodeWalk w))) +
        Nat.card (Quotient (SameCycle.setoid w)) ≤
      2 * P.numCrossings + Nat.card (Quotient (SameCycle.setoid P.nextCorner)) := by
  classical
  set W : Perm P.Dart := ofSubtype w
  have h₁ := card_cycles_add_le (nodeWalk w) W
  have h₂ := Setoid.card_quotient_le_of_le (sameCycle_setoid_mul_le (nodeWalk w) W)
  rw [inv_mul_cancel_right] at h₁ h₂
  have h₃ : Nat.card P.Dart = Nat.card (UnderEnd P) + Nat.card {d // ¬P.isOver d = false} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl _).symm
  have h₄ := card_quotient_eq_add_card_not (SameCycle.setoid W) (fun d => P.isOver d = false)
    fun u d hd hud => eq_of_sameCycle_of_apply_eq (ofSubtype_of_isOver w hd) hud
  have h₅ : (SameCycle.setoid W).comap Subtype.val = SameCycle.setoid w := by
    rw [← subtypePerm_ofSubtype w]
    exact Setoid.ext fun x y => sameCycle_subtypePerm.symm
  rw [h₅] at h₄
  rw [card_underEnd] at h₃
  have := P.card_dart
  change _ = Nat.card (Quotient (SameCycle.setoid w)) + Nat.card {d // ¬P.isOver d = false} at h₄
  omega

/-- **The upper ball has no cycle of nodes**: each of its edges takes a tree away. -/
theorem card_sup_smoothing_add_le (hA : P.IsAAdequate) (hw : IsWhiteFaceWalk P w) :
    Nat.card (Quotient (SameCycle.setoid (nodeWalk w) ⊔ SameCycle.setoid (allASmoothing P))) +
      2 * P.numCrossings ≤ Nat.card (Quotient (SameCycle.setoid (nodeWalk w))) := by
  let C := whiteFaceClusters hA hw
  choose T h₁ h₂ h₃ using C.exists_bridge
  -- the node of an end
  let N (d : P.Dart) : Quotient (SameCycle.setoid P.nextCorner) × P.Circle fun _ => false :=
    (Quotient.mk _ d, P.dartCircle (fun _ => false) (P.rotPerm.symm d))
  have hrot (d : P.Dart) : N (P.rot d) = nodeAt (P.edge d) :=
    (congrArg (Prod.mk _) (congrArg _ (P.rotPerm.symm_apply_apply d))).trans (nodeAt_edge d).symm
  have hunder (e : UnderEnd P) : N e.1 = cornerNode e := by
    have h : P.rotPerm.symm e.1 = P.rot (throughCrossing P e).1 := by
      rw [Equiv.symm_apply_eq]
      exact ((P.rot_rot _).trans (P.opp_opp e.1)).symm
    exact congrArg (Prod.mk _) (h ▸ dartCircle_rot (throughCrossing P e))
  have hwalk : SameCycle.setoid (nodeWalk w) ≤ Setoid.ker N := by
    refine sameCycle_setoid_le_of_step _ _ fun d => ?_
    obtain ⟨d, rfl⟩ := (ofSubtype w).surjective d
    rw [Setoid.ker_def, show nodeWalk w (ofSubtype w d) = P.rot (P.edge d) from
      congrArg P.nextCorner ((ofSubtype w).symm_apply_apply d), hrot, P.edge_edge]
    by_cases hd : P.isOver d = false
    · rw [ofSubtype_underEnd w ⟨d, hd⟩, hunder]
      exact cornerNode_apply hw.1 ⟨d, hd⟩
    · rw [ofSubtype_of_isOver w hd]
      obtain ⟨b, rfl⟩ := exists_rot_eq hd
      rw [hrot, nodeAt_edge, nodeAt, dartCircle_rot]
  have hsmooth (e : UnderEnd P) : N (allASmoothing P e.1) = nodeAt (P.edge e.1) := by
    rw [ofSubtype_throughCrossing_rotPerm, ← hrot]
    exact congrArg N (if_pos e.2)
  rw [← card_underEnd]
  refine Setoid.card_quotient_add_le_of_bridges le_sup_left (u := fun e : UnderEnd P => e.1)
    (v := fun e => allASmoothing P e.1) (fun e => ?_) (fun e => N ⁻¹' T e) (fun e x y h => ?_)
    (fun e => ?_) (fun e => ?_) fun e f h => ?_
  · exact (le_sup_right : SameCycle.setoid (allASmoothing P) ≤ _) ⟨1, rfl⟩
  · exact Set.mem_preimage.trans (hwalk h ▸ Iff.rfl)
  · rw [Set.mem_preimage, hunder]
    exact h₁ e
  · rw [Set.mem_preimage, hsmooth]
    exact h₂ e
  · rw [Set.mem_preimage, Set.mem_preimage, hunder, hsmooth]
    exact h₃ e f h

/-- The shaded faces run round the trees of nodes. -/
theorem card_shadedFaces_le (w : Perm (UnderEnd P)) :
    Nat.card (Quotient (SameCycle.setoid (w * alongStrand P))) ≤
      Nat.card (Quotient (SameCycle.setoid (nodeWalk w * allASmoothing P))) := by
  have hinv (f : Perm (UnderEnd P)) : SameCycle.setoid f⁻¹ = SameCycle.setoid f :=
    Setoid.ext fun _ _ => sameCycle_inv
  set W : Perm P.Dart := ofSubtype w
  set t : Perm P.Dart := ofSubtype (throughCrossing P)
  set F := P.edgePerm * P.oppPerm
  -- up to conjugation, pass through the undercrossings and go back along the white faces
  have hW : W⁻¹ * (t * P.oppPerm) = P.oppPerm * (t * W⁻¹) := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc, eq_mul_inv_iff_mul_eq]
    refine Equiv.ext fun d => ?_
    show t (P.opp (W d)) = W (P.opp (t d))
    by_cases hd : P.isOver d = false
    · rw [show t d = P.opp d from ofSubtype_underEnd (throughCrossing P) ⟨d, hd⟩, P.opp_opp,
        ofSubtype_underEnd w ⟨d, hd⟩]
      exact (ofSubtype_underEnd _ (throughCrossing P (w ⟨d, hd⟩))).trans (P.opp_opp _)
    · have hd' : ¬P.isOver (P.opp d) = false := by rwa [isOver_opp]
      rw [ofSubtype_of_isOver _ hd, ofSubtype_of_isOver _ hd, ofSubtype_of_isOver _ hd',
        ofSubtype_of_isOver _ hd']
  have h₁ : nodeWalk w * allASmoothing P = P.rotPerm * (P.edgePerm * (W⁻¹ * (t * P.rotPerm))) := by
    simp only [nodeWalk, allASmoothing, PD.nextCorner, mul_assoc, W, t]
  have h₂ : P.edgePerm * (W⁻¹ * (t * P.rotPerm)) * P.rotPerm = F * (t * W⁻¹) := by
    rw [mul_assoc, mul_assoc, mul_assoc, show P.rotPerm * P.rotPerm = P.oppPerm from
      Equiv.ext P.rot_rot, hW, ← mul_assoc]
  have h₃ (d : P.Dart) (hd : ¬P.isOver d = false) : (t * W⁻¹) d = d := by
    rw [mul_apply, Perm.inv_eq_iff_eq.2 (ofSubtype_of_isOver w hd).symm, ofSubtype_of_isOver _ hd]
  have h₄ : throughCrossing P * throughCrossing P = 1 :=
    Equiv.ext (throughCrossing_throughCrossing P)
  have h₅ : firstReturn (t * W⁻¹ * F) (fun d => P.isOver d = false) =
      throughCrossing P * w⁻¹ * (alongStrand P * throughCrossing P) := by
    rw [firstReturn_mul h₃, alongStrand, mul_assoc _ (throughCrossing P), h₄, mul_one]
    congr 1
    rw [← subtypePerm_ofSubtype (throughCrossing P * w⁻¹)]
    simp [t, W, map_mul]
  have h₆ : (alongStrand P)⁻¹ = alongStrand P :=
    inv_eq_of_mul_eq_one_left (Equiv.ext (alongStrand_alongStrand P))
  have h₇ := Setoid.card_quotient_eq_add_card_not_range (SameCycle.setoid (t * W⁻¹ * F))
    (SameCycle.setoid (firstReturn (t * W⁻¹ * F) fun d => P.isOver d = false)) Subtype.val
      (sameCycle_firstReturn _)
  rw [h₁, card_cycles_mul_comm P.rotPerm, h₂, card_cycles_mul_comm F, h₇, h₅,
    card_cycles_mul_comm (throughCrossing P * w⁻¹), mul_assoc, ← mul_assoc (throughCrossing P), h₄,
    one_mul, ← hinv (alongStrand P * w⁻¹), mul_inv_rev, inv_inv, h₆]
  exact Nat.le_add_right _ _

/-- The upper polyhedron of an `A`-adequate diagram has no more pieces than the diagram. -/
theorem card_sup_alongStrand_le (hA : P.IsAAdequate) (hw : IsWhiteFaceWalk P w) :
    Nat.card (Quotient (SameCycle.setoid w ⊔ SameCycle.setoid (alongStrand P))) ≤
      Nat.card (Quotient (SameCycle.setoid P.rotPerm ⊔ SameCycle.setoid P.edgePerm)) := by
  have h₁ := card_nodeWalk_add_le w
  have h₂ := card_sup_smoothing_add_le hA hw
  have h₃ := card_cycles_add_le (nodeWalk w) (allASmoothing P)
  have h₄ := card_shadedFaces_le w
  have h₅ := (isGenusZero_iff _ _).1 (isGenusZero_of_reflTransGen P hw.1)
  have h₆ := (isGenusZero_iff _ _).1 P.isGenusZero
  have h₇ := two_mul_card_cycles_involution (alongStrand_alongStrand P)
  have h₈ := two_mul_card_cycles_involution (t := allASmoothing P) fun d => by
    rw [ofSubtype_throughCrossing_rotPerm, ofSubtype_throughCrossing_rotPerm]
    exact P.smooth_involutive _ d
  have : IsEmpty {d // alongStrand P d = d} := ⟨fun d => alongStrand_ne P _ d.2⟩
  rw [Nat.card_of_isEmpty (α := {d // alongStrand P d = d}), card_underEnd] at h₇
  rw [card_underEnd] at h₅
  rw [P.card_dart] at h₃ h₆ h₈
  rw [P.card_cycles_rotPerm, P.card_cycles_edgePerm] at h₆
  change _ + _ + Nat.card (Quotient (SameCycle.setoid P.nextCorner)) = _ at h₆
  omega

/-- **The upper polyhedron of a connected `A`-adequate diagram is connected.** -/
theorem sup_alongStrand_eq_top (hc : P.IsConnected) (hA : P.IsAAdequate)
    (hw : IsWhiteFaceWalk P w) : SameCycle.setoid w ⊔ SameCycle.setoid (alongStrand P) = ⊤ := by
  have h := card_sup_alongStrand_le hA hw
  rw [← numOrbits_pair P.rotPerm, P.numOrbits_rotPerm_edgePerm] at h
  have h₁ := P.isConnected_iff_numPieces_add_loops.1 hc
  have := Finite.card_le_one_iff_subsingleton.1 (h.trans (by omega : P.numPieces ≤ 1))
  exact top_unique fun x y _ => Quotient.exact (Subsingleton.elim _ _)

end FurtherTheory
