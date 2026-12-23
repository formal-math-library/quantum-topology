/-
The white faces of a code with fixed slots and the prime decomposition of the diagram.
-/
import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Proofs.CutFaces
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Proofs.UpperFaces

/-!
# The slots of a code and the undercrossing ends of the diagram

A slot that faces its band names the corner to its left, and so does an undercrossing end.  This
carries the face walk of the code to the walk round the regions of the diagram, the bands to the
undercrossings and the partners to the strands above the plane.  So a face walk that is compressed
as far as possible is the prime decomposition of the diagram.

## Main definitions

* `FurtherTheory.slotCode`: the code with fixed slots.
* `FurtherTheory.slotEnd`: the undercrossing end of a slot.

## Main results

* `FurtherTheory.isWhiteFaceWalk_permCongr`
-/

noncomputable section

open Equiv Equiv.Perm Relation Canon Canon.UnorientedDiagram Diagram
open SkeinStructure.Guts SkeinStructure.Guts.StateMap
open SkeinStructure.StateSurface (acrossBand)

namespace FurtherTheory

variable (P : PD) (o : P.Orientation)

/-- The code with fixed slots, without its orientation. -/
abbrev slotCode : Canon.UnorientedDiagram := (P.toLinkDiagram o).toUnorientedDiagram

/-- The dart of a slot of the code with fixed slots. -/
def codeDart : Fin (slotCode P o).numCrossings × Fin 4 ≃ P.Dart := P.slotDart o

/-- The dart across the crossing. -/
theorem codeDart_add_two (x : Fin (slotCode P o).numCrossings × Fin 4) :
    codeDart P o (x.1, x.2 + 2) = P.opp (codeDart P o x) :=
  Prod.ext rfl (by
    show P.underInPos o x.1 + (ZMod.finEquiv 4) (x.2 + 2) =
      P.underInPos o x.1 + (ZMod.finEquiv 4) x.2 + 2
    rw [map_add, add_assoc]
    rfl)

/-- The next dart round the crossing. -/
theorem codeDart_add_one (x : Fin (slotCode P o).numCrossings × Fin 4) :
    codeDart P o (x.1, x.2 + 1) = P.rot (codeDart P o x) :=
  Prod.ext rfl (by
    show P.underInPos o x.1 + (ZMod.finEquiv 4) (x.2 + 1) =
      P.underInPos o x.1 + (ZMod.finEquiv 4) x.2 + 1
    rw [map_add, add_assoc, map_one])

/-- The dart at the other end of the edge. -/
theorem codeDart_edge (x : Fin (slotCode P o).numCrossings × Fin 4) :
    codeDart P o ((slotCode P o).edge x) = P.edge (codeDart P o x) :=
  P.slotDart_toLinkDiagram_edge o x

/-- The slots that face their bands lie on the upper strands. -/
theorem isOver_codeDart (x : Fin (slotCode P o).numCrossings × Fin 4) :
    P.isOver (codeDart P o x) = true ↔ (slotCode P o).FacesBand x := by
  rw [show P.isOver (codeDart P o x) = decide (x.2 = 1 ∨ x.2 = 3) from P.isOver_slotDart o x,
    decide_eq_true_iff]
  rfl

/-- Over the band of a slot lies an undercrossing end. -/
theorem isOver_codeDart_arcPartner (x : Fin (slotCode P o).numCrossings × Fin 4) :
    P.isOver (codeDart P o ((slotCode P o).arcPartner true x)) = false ↔
      (slotCode P o).FacesBand x := by
  rw [← Bool.not_eq_true, isOver_codeDart, facesBand_bandPartner, not_not]

/-- The undercrossing end at the corner to the left of a slot. -/
def slotEnd : Slot (slotCode P o) ≃ UnderEnd P :=
  ((bandSwap (slotCode P o)).trans (codeDart P o)).subtypeEquiv fun x =>
    (isOver_codeDart_arcPartner P o x).symm

/-- The undercrossing end as a dart. -/
theorem coe_slotEnd (x : Slot (slotCode P o)) :
    (slotEnd P o x : P.Dart) = codeDart P o ((slotCode P o).arcPartner true x.1) := rfl

/-- Across the band is the other end of the undercrossing. -/
theorem slotEnd_across (x : Slot (slotCode P o)) :
    slotEnd P o (across _ x) = throughCrossing P (slotEnd P o x) := by
  refine Subtype.ext ?_
  have h := (arcPartner_add_two ((slotCode P o).arcPartner true x.1)).1
  have h' : (slotCode P o).arcPartner true (across _ x).1 =
      (((slotCode P o).arcPartner true x.1).1, ((slotCode P o).arcPartner true x.1).2 + 2) := by
    show (slotCode P o).arcPartner true (acrossBand x.1) = _
    rw [acrossBand, ← h, arcPartner_arcPartner]
  rw [coe_slotEnd, h']
  exact codeDart_add_two P o _

/-- The walk round the regions, from undercrossing to undercrossing. -/
theorem slotEnd_faceWalk (x : Slot (slotCode P o)) :
    slotEnd P o (faceWalk _ x) = regionWalk P (slotEnd P o x) := by
  -- the corner to the left of a slot
  let N : Fin (slotCode P o).numCrossings × Fin 4 → P.Dart := fun y => P.rot (codeDart P o y)
  have hN : ∀ y : Slot (slotCode P o), (slotEnd P o y : P.Dart) = N y.1 := fun y => by
    show codeDart P o ((slotCode P o).arcPartner true y.1) = P.rot (codeDart P o y.1)
    rw [← codeDart_add_one P o]
    obtain ⟨⟨c, s⟩, hs⟩ := y
    obtain rfl | rfl : s = 1 ∨ s = 3 := hs <;> rw [arcPartner_true_apply] <;> rfl
  have hover : ∀ y, P.isOver (N y) = false → (slotCode P o).FacesBand y := fun y hy => by
    have h₁ : P.isOver (N y) = !P.isOver (codeDart P o y) := P.isOver_rot _ _
    rw [← isOver_codeDart, ← Bool.not_eq_false_eq_eq_true, ← h₁, hy]
  have hstep : ∀ y, P.nextCorner (N (facePerm (slotCode P o) y)) = N y := fun y => by
    have h₁ : N (facePerm (slotCode P o) y) = P.edge (codeDart P o y) := by
      show P.rot (codeDart P o (((slotCode P o).edge y).1, ((slotCode P o).edge y).2 - 1)) = _
      rw [← codeDart_add_one P o, ← codeDart_edge P o]
      exact congrArg _ (Prod.ext rfl (sub_add_cancel _ _))
    rw [h₁]
    show P.rot (P.edge (P.edge _)) = _
    rw [P.edge_edge]
  have hiter : ∀ i j y, P.nextCorner^[i] (N ((facePerm (slotCode P o))^[i + j] y)) =
      N ((facePerm (slotCode P o))^[j] y) := by
    intro i
    induction i with
    | zero => intro j y; rw [zero_add]; rfl
    | succ i ih =>
      intro j y
      rw [Function.iterate_succ_apply', show i + 1 + j = i + (j + 1) by omega, ih,
        Function.iterate_succ_apply', hstep]
  obtain ⟨k, hk, hk'⟩ := faceWalk_inv_spec (faceWalk _ x)
  rw [show (faceWalk _)⁻¹ (faceWalk _ x) = x from (faceWalk _).symm_apply_apply x] at hk
  refine (firstReturn_eq (j := k) ?_ fun i hi h => ?_).symm
  · rw [hN, hN, hk]
    exact hiter (k + 1) 0 _
  · rw [hN, hk, show k + 1 = i + 1 + (k - i - 1 + 1) by omega, hiter] at h
    exact hk' (k - i - 1) (by omega) (hover _ h)

/-- The strands from undercrossing to undercrossing. -/
theorem slotEnd_upperPartner (x : Slot (slotCode P o)) :
    slotEnd P o (upperPartner _ x) = alongStrand P (slotEnd P o x) := by
  let N : Fin (slotCode P o).numCrossings × Fin 4 → P.Dart := fun y =>
    codeDart P o ((slotCode P o).arcPartner true y)
  have hstep : ∀ y, N (straight (slotCode P o) y) = (P.edgePerm * P.oppPerm) (N y) := fun y => by
    show codeDart P o ((slotCode P o).arcPartner true (straight (slotCode P o) y)) =
      P.edge (P.opp (N y))
    rw [straight_apply, arcPartner_arcPartner, codeDart_edge, codeDart_add_two]
  have hiter : ∀ i y, (P.edgePerm * P.oppPerm)^[i] (N y) =
      N ((straight (slotCode P o))^[i] y) := by
    intro i
    induction i with
    | zero => exact fun y => rfl
    | succ i ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]
  obtain ⟨k, hk, hk'⟩ : ∃ k, (upperPartner (slotCode P o) x).1 =
      (straight (slotCode P o))^[k + 1] (across (slotCode P o) x).1 ∧
      ∀ i < k, ¬(slotCode P o).FacesBand
        ((straight (slotCode P o))^[i + 1] (across (slotCode P o) x).1) :=
    ⟨_, rfl, (LinkDiagram.returnTime_spec (straight (slotCode P o)) (slotCode P o).FacesBand
      (across (slotCode P o) x).2).2⟩
  have hx : (slotEnd P o (across _ x) : P.Dart) = N (across _ x).1 := rfl
  rw [alongStrand, mul_apply, ← slotEnd_across]
  refine (firstReturn_eq (j := k) ?_ fun i hi h => hk' i hi ?_).symm
  · rw [hx, hiter, ← hk]
    rfl
  · rw [hx, hiter] at h
    exact (isOver_codeDart_arcPartner P o _).1 h

/-- Cycles carried over. -/
theorem sameCycle_permCongr {S D : Type*} (e : S ≃ D) (π : Perm S) (x y : S) :
    (e.permCongr π).SameCycle (e x) (e y) ↔ π.SameCycle x y := by
  refine exists_congr fun n => ?_
  rw [show (e.permCongr π) ^ n = e.permCongr (π ^ n) from (map_zpow e.permCongrHom π n).symm,
    permCongr_apply, symm_apply_apply, e.apply_eq_iff_eq]

/-- The face walk is the walk round the regions. -/
theorem permCongr_faceWalk : (slotEnd P o).permCongr (faceWalk _) = regionWalk P :=
  Equiv.ext fun d => by
    rw [permCongr_apply, slotEnd_faceWalk, apply_symm_apply]

/-- The bands are the undercrossings. -/
theorem permCongr_across : (slotEnd P o).permCongr (across _) = throughCrossing P :=
  Equiv.ext fun d => by
    rw [permCongr_apply, slotEnd_across, apply_symm_apply]

/-- The partners are the strands. -/
theorem permCongr_upperPartner : (slotEnd P o).permCongr (upperPartner _) = alongStrand P :=
  Equiv.ext fun d => by
    rw [permCongr_apply, slotEnd_upperPartner, apply_symm_apply]

variable {P o}

/-- **A fully compressed face walk leads round the white faces of the prime decomposition.** -/
theorem isWhiteFaceWalk_permCongr (hU : (slotCode P o).IsPlanar)
    {σ : Perm (Slot (slotCode P o))}
    (h : ReflTransGen (IsWalkCut (lo _)) (faceWalk _) σ)
    (hinj : ∀ a b, σ.SameCycle a b → lo _ a = lo _ b → a = b) :
    IsWhiteFaceWalk P ((slotEnd P o).permCongr σ) := by
  set E := slotEnd P o
  have hl : (throughCrossing P)⁻¹ = throughCrossing P :=
    inv_eq_of_mul_eq_one_left (Equiv.ext (throughCrossing_throughCrossing P))
  have hface : ∀ (σ : Perm (Slot (slotCode P o))) a b,
      (E.permCongr σ)⁻¹.SameCycle (E a) (E b) ↔ σ.SameCycle a b := fun σ a b =>
    sameCycle_inv.trans (sameCycle_permCongr E σ a b)
  -- a corner on a white face and at a circle, for both descriptions
  have hvert : ∀ σ, IsPrimed (faceWalk _) σ (across _) (lo _) → ∀ a b, σ.SameCycle a b →
      (((E.permCongr σ)⁻¹ * throughCrossing P).SameCycle (E a) (E b) ↔
        lo _ (σ a) = lo _ (σ b)) := by
    intro σ hσ a b hab
    rw [← sameCycle_inv, mul_inv_rev, inv_inv, hl, ← permCongr_across P o, ← permCongr_mul,
      sameCycle_permCongr]
    have h₁ := sameCycle_conj (f := across _ * σ) (g := σ) (x := σ a) (y := σ b)
    rw [← mul_apply, ← mul_apply, inv_mul_cancel, one_apply, one_apply, ← mul_assoc,
      mul_inv_cancel_right] at h₁
    rw [← h₁]
    exact ⟨fun h => (hσ.vertices.le h).1, fun h => hσ.vertices.ge
      ⟨h, (le_sup_left : _ ≤ pieces σ (across _))
        (sameCycle_apply_left.2 (sameCycle_apply_right.2 hab))⟩⟩
  refine (isWhiteFaceWalk_iff P _).2 ⟨?_, fun e f h₁ h₂ => ?_⟩
  · clear hinj
    induction h with
    | refl => exact permCongr_faceWalk P o ▸ .refl
    | @tail σ _ h hcut ih =>
      obtain ⟨p, q, hne, hpq, hlo, rfl⟩ := hcut
      refine ih.tail ⟨E (σ⁻¹ p), E (σ⁻¹ q), ?_, ?_, ?_, ?_⟩
      · exact fun e => hne (σ⁻¹.injective (E.injective e))
      · exact (hface σ _ _).2 (by simpa using hpq)
      · exact (hvert σ (isPrimed_of_cuts (isPrimed hU) h) _ _ (by simpa using hpq)).2
          (by simpa using hlo)
      · rw [swap_mul_eq_mul_swap, permCongr_mul, mul_inv_rev, show E.permCongr (swap _ _) = _ from
          symm_trans_swap_trans _ _ E, swap_inv]
  · obtain ⟨a, rfl⟩ := E.surjective e
    obtain ⟨b, rfl⟩ := E.surjective f
    have hab := (hface σ a b).1 h₁
    rw [σ.injective (hinj _ _ (sameCycle_apply_left.2 (sameCycle_apply_right.2 hab))
      ((hvert σ (isPrimed_of_cuts (isPrimed hU) h) a b hab).1 h₂))]

end FurtherTheory

end
