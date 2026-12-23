/-
Diagrams without complex discs.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Proofs.CompressedFaces

/-!
# Diagrams without complex discs

If the strips on the same upper faces of a code are joined, the white bigons of the upper polyhedron
join the ideal vertices of every product disc.  So the simple discs span, and no complex disc is
needed.

## Main results

* `FurtherTheory.complexDiscNumber_eq_zero`
-/

noncomputable section

open Equiv Equiv.Perm Relation Canon Canon.UnorientedDiagram Diagram
open SkeinStructure.Guts SkeinStructure.Guts.StateMap

namespace FurtherTheory

/-- White faces can be cut until each meets a circle once. -/
theorem exists_fully_cut {S γ : Type*} [Finite S] [DecidableEq S] (lo : S → γ) (σ : Perm S) :
    ∃ σ', ReflTransGen (IsWalkCut lo) σ σ' ∧ ∀ a b, σ'.SameCycle a b → lo a = lo b → a = b := by
  have hle : ∀ π : Perm S, Nat.card (Quotient (SameCycle.setoid π)) ≤ Nat.card S := fun π =>
    Nat.card_le_card_of_surjective (Quotient.mk _) Quotient.mk_surjective
  induction hn : Nat.card S - Nat.card (Quotient (SameCycle.setoid σ)) using
    Nat.strong_induction_on generalizing σ with
  | _ n ih =>
  subst hn
  by_cases hσ : ∀ a b, σ.SameCycle a b → lo a = lo b → a = b
  · exact ⟨σ, .refl, hσ⟩
  push Not at hσ
  obtain ⟨p, q, hpq, hlo, hne⟩ := hσ
  have := card_cycles_swap_mul_of_sameCycle σ hpq hne
  obtain ⟨σ', h₁, h₂⟩ := ih _ (by have := hle (swap p q * σ); omega) (swap p q * σ) rfl
  exact ⟨σ', .head ⟨p, q, hne, hpq, hlo, rfl⟩ h₁, h₂⟩

/-- **No complex disc is needed** when the strips of the code are joined. -/
theorem complexDiscNumber_eq_zero {P : PD} {o : P.Orientation} (hU : (slotCode P o).IsPlanar)
    (hA : (slotCode P o).IsAAdequate) (hJ : HasJoinedStrips (slotCode P o)) :
    complexDiscNumber P = 0 := by
  obtain ⟨σ, h, hinj⟩ := exists_fully_cut (lo (slotCode P o)) (faceWalk _)
  have hσ := isPrimed_of_cuts (isPrimed hU) h
  set E := slotEnd P o
  have hflip : ∀ x, alongStrand P (E x) = E (upperPartner _ x) := fun x =>
    (slotEnd_upperPartner P o x).symm
  have hvert : ∀ x y, (alongStrand P * E.permCongr σ).SameCycle (E x) (E y) ↔
      (σ * upperPartner _).SameCycle (σ x) (σ y) := by
    intro x y
    rw [← permCongr_upperPartner P o, ← permCongr_mul, sameCycle_permCongr]
    have h := sameCycle_conj (f := upperPartner _ * σ) (g := σ) (x := σ x) (y := σ y)
    rw [← mul_apply, ← mul_apply, inv_mul_cancel, one_apply, one_apply, ← mul_assoc,
      mul_inv_cancel_right] at h
    exact h.symm
  refine complexDiscNumber_eq_zero_of_bigons (isWhiteFaceWalk_permCongr hU h hinj)
    (fun d hd => ?_) fun d e h₁ h₂ => ?_
  · obtain ⟨x, rfl⟩ := E.surjective d
    rw [hflip, hvert] at hd
    have := upperFace_eq_of_sameCycle hU hA hσ hd
    rw [upperFace_primeWalk hU hA hσ, upperFace_primeWalk hU hA hσ,
      (upperFace_upperPartner x).2] at this
    exact upperFace_faceWalk_ne hU hA hσ hinj x this.symm
  obtain ⟨x, rfl⟩ := E.surjective d
  obtain ⟨y, rfl⟩ := E.surjective e
  rw [hflip, hflip, hvert] at h₂
  have key := eqvGen_of_hasJoinedStrips hU hA hJ hσ hinj (Or.inl
    ⟨sameCycle_apply_left.1 (sameCycle_apply_right.1 h₂), (hvert x y).1 h₁⟩)
  have hw : ∀ z, E.permCongr σ (E z) = E (σ z) := fun z => by
    rw [permCongr_apply, symm_apply_apply]
  clear h₁ h₂
  induction key with
  | rel x y hxy =>
    refine .rel _ _ ?_
    rw [hflip, hw, hw]
    exact hxy.imp (congrArg E) (And.imp (congrArg E) (congrArg E))
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end FurtherTheory

end
