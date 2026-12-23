/-
The number of complex discs of a diagram by classes of slots.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.IntervalBundle
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Proofs.BigonChains
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Proofs.JoinedDiscs
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Proofs.SlotEnds

/-!
# The number of complex discs and the slots of the code

A fully compressed face walk of the code with fixed slots is the prime decomposition of the diagram.
So the number of complex discs is found from the slots alone, when the shaded faces of the upper
polyhedron are the upper faces of the code.

## Main results

* `FurtherTheory.complexDiscNumber_add_ncard`: the number by classes of slots.
-/

noncomputable section

open Equiv Equiv.Perm Relation Canon Canon.UnorientedDiagram Diagram
open SkeinStructure.Guts SkeinStructure.Guts.StateMap

namespace FurtherTheory

variable {P : PD} {o : P.Orientation}

/-- There are as many cycles of a permutation carried over. -/
theorem card_cycles_permCongr {S D : Type*} (e : S ≃ D) (π : Perm S) :
    Nat.card (Quotient (SameCycle.setoid (e.permCongr π))) =
      Nat.card (Quotient (SameCycle.setoid π)) :=
  (Nat.card_congr (Quotient.congr e fun a b => (sameCycle_permCongr e π a b).symm)).symm

/-- Exchanging the edges of the bigons, carried over. -/
theorem bigonSwap_permCongr {S D : Type*} (e : S ≃ D) (π : Perm S) :
    bigonSwap (e.permCongr π) = e.permCongr (bigonSwap π) := by
  refine Equiv.ext fun d => ?_
  obtain ⟨x, rfl⟩ := e.surjective d
  have hx : ∀ y, e.permCongr π (e y) = e (π y) := fun y => by
    rw [permCongr_apply, symm_apply_apply]
  rw [permCongr_apply, symm_apply_apply]
  by_cases h : π (π x) = x
  · rw [bigonSwap_of_eq h, bigonSwap_of_eq (by rw [hx, hx, h]), hx]
  · rw [bigonSwap_of_ne h, bigonSwap_of_ne fun e' => h (e.injective (by rwa [hx, hx] at e'))]

/-- **The number of complex discs of a diagram** by numbers of classes of slots, when the upper
faces of the code are those of the upper polyhedron. -/
theorem complexDiscNumber_add_ncard (hU : (slotCode P o).IsPlanar) (hA : (slotCode P o).IsAAdequate)
    {σ : Perm (Slot (slotCode P o))}
    (h : ReflTransGen (IsWalkCut (lo _)) (faceWalk _) σ)
    (hinj : ∀ a b, σ.SameCycle a b → lo _ a = lo _ b → a = b)
    (hface : Setoid.ker (upperFace (slotCode P o)) = SameCycle.setoid (σ * upperPartner _))
    (htop : SameCycle.setoid σ ⊔ SameCycle.setoid (upperPartner _) = ⊤)
    (hne : ∀ x, upperFace (slotCode P o) x ≠ upperFace _ (faceWalk _ x)) (hbig : ∃ x, σ (σ x) ≠ x) :
    complexDiscNumber P + P.numCrossings + (Set.range (facePair (slotCode P o))).ncard =
      Nat.card (Quotient (SameCycle.setoid (bigonSwap σ))) := by
  have hσ := isPrimed_of_cuts (isPrimed hU) h
  set E := slotEnd P o
  set w := E.permCongr σ
  have hstep : ∀ x, upperFace (slotCode P o) (σ x) = upperFace _ (faceWalk _ x) :=
    upperFace_primeWalk hU hA hσ
  -- the shaded faces of the upper polyhedron are the upper faces
  have hvert : ∀ x y, (alongStrand P * w).SameCycle (E x) (E y) ↔
      upperFace (slotCode P o) (σ x) = upperFace _ (σ y) := by
    intro x y
    rw [← permCongr_upperPartner P o, ← permCongr_mul, sameCycle_permCongr]
    have h₁ := sameCycle_conj (f := upperPartner _ * σ) (g := σ) (x := σ x) (y := σ y)
    rw [← mul_apply, ← mul_apply, inv_mul_cancel, one_apply, one_apply, ← mul_assoc,
      mul_inv_cancel_right] at h₁
    rw [← h₁]
    exact (Setoid.ext_iff.1 hface _ _).symm
  have hflip : ∀ x, alongStrand P (E x) = E (upperPartner _ x) := fun x =>
    (slotEnd_upperPartner P o x).symm
  have hback : ∀ x, upperFace (slotCode P o) (σ (upperPartner _ x)) = upperFace _ x := fun x =>
    (Setoid.ext_iff.1 hface _ _).2
      (sameCycle_apply_left.2 .rfl : (σ * upperPartner _).SameCycle _ x)
  have hne' : ∀ d, ¬(alongStrand P * w).SameCycle d (alongStrand P d) := fun d hd => by
    obtain ⟨x, rfl⟩ := E.surjective d
    rw [hflip, hvert, hback, hstep] at hd
    exact hne x hd.symm
  have htop' : SameCycle.setoid w ⊔ SameCycle.setoid (alongStrand P) = ⊤ := by
    refine top_unique fun d e _ => ?_
    obtain ⟨x, rfl⟩ := E.surjective d
    obtain ⟨y, rfl⟩ := E.surjective e
    have hle : SameCycle.setoid σ ⊔ SameCycle.setoid (upperPartner _) ≤
        (SameCycle.setoid w ⊔ SameCycle.setoid (alongStrand P)).comap E :=
      sup_le (fun a b hab => (le_sup_left : SameCycle.setoid w ≤ _)
          ((sameCycle_permCongr E σ a b).2 hab))
        fun a b hab => (le_sup_right : SameCycle.setoid (alongStrand P) ≤ _) (by
          rw [← permCongr_upperPartner P o]
          exact (sameCycle_permCongr E _ a b).2 hab)
    exact hle (htop ▸ trivial)
  have key := numComplexEdges_mapOfWalk (w := w) (alongStrand_alongStrand P) (alongStrand_ne P)
    hne' htop' ?_
  · rw [complexDiscNumber_eq (isWhiteFaceWalk_permCongr hU h hinj) hne' htop']
    have h₁ := two_mul_card_cycles_involution (alongStrand_alongStrand P)
    have : IsEmpty {d // alongStrand P d = d} := ⟨fun d => alongStrand_ne P d.1 d.2⟩
    rw [Nat.card_of_isEmpty (α := {d // alongStrand P d = d}), ← Nat.card_congr E, card_slot] at h₁
    rw [bigonSwap_permCongr, card_cycles_permCongr] at key
    rw [← key]
    have h₂ : Nat.card (Quotient (SameCycle.setoid (alongStrand P))) = P.numCrossings := by
      have : (slotCode P o).numCrossings = P.numCrossings := rfl
      omega
    rw [h₂]
    congr 1
    -- the pairs of upper faces
    let Φ : Quotient (SameCycle.setoid (alongStrand P * w)) →
        (upperGraph (slotCode P o)).ConnectedComponent :=
      Quotient.lift (fun d => upperFace _ (σ (E.symm d))) fun a b hab =>
        (hvert _ _).1 (by rwa [apply_symm_apply, apply_symm_apply])
    have hΦ : Function.Injective Φ := by
      intro q q'
      induction q using Quotient.inductionOn with | _ a
      induction q' using Quotient.inductionOn with | _ b
      intro hab
      have := (hvert (E.symm a) (E.symm b)).2 hab
      rw [apply_symm_apply, apply_symm_apply] at this
      exact Quotient.sound this
    rw [← Set.ncard_image_of_injective _ (Sym2.map.injective hΦ), ← Set.range_comp]
    congr 1
    rw [← E.surjective.range_comp]
    congr 1
    funext x
    show s(upperFace _ x, upperFace _ (faceWalk _ x)) = s(upperFace _ (σ (E.symm (E x))),
      upperFace _ (σ (E.symm (alongStrand P (E x)))))
    rw [hflip, symm_apply_apply, symm_apply_apply, hback, hstep, Sym2.eq_swap]
  · obtain ⟨x, hx⟩ := hbig
    refine ⟨E x, fun e => hx (E.injective ?_)⟩
    have hw : ∀ y, w (E y) = E (σ y) := fun y => by
      show E.permCongr σ (E y) = _
      rw [permCongr_apply, symm_apply_apply]
    rwa [hw, hw] at e

end FurtherTheory

end
