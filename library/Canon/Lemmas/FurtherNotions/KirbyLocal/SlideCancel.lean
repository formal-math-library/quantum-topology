/-
Cancelling pairs and slides along marked strands from local moves.
-/
import Canon.Lemmas.FurtherNotions.KirbyLocal.MarkedStrand

/-!
# Cancelling pairs and slides from local moves

The closure of a marked strand with a dotted unknot of its own cancels, and strands slide over the
closure, by the local moves of Kirby tangles.

## Main results

* `FurtherNotions.KirbyLocal.Local.classOf_ringedClosure`: cancelling pairs.
* `FurtherNotions.KirbyLocal.Local.classOf_slid`: slides.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyLocal.Local

open Kirby PROB PROB.Presented KirbyDiagram

attribute [local instance] strandPairing

/-- The parallels of a marked strand at the right edge. -/
abbrev parallels {l m : ℕ} (T : MarkedStrand l 0 m 0) (A : Local) : (mk l : Local) ⊗ A ⟶ mk m ⊗ A :=
  classOf (T.realize A.rank)

/-- The loop of a marked strand, acting on a bundle by a dotted unknot around both, gives the
parallels of the marked strand. -/
theorem loopAct_parallels {l m : ℕ} (T : MarkedStrand l 0 m 0) (A : Local) :
    LoopTurn.loopAct (parallels T strand) (ringAt (strand ⊗ A)) = parallels T A := by
  have h := IsFree.of_unit (L := (mk l : Local)) (M := mk m) (r := ringAt) (e := capBeside)
    (Ψ := parallels T) ((isFree_realize T).congr fun A => by
      rw [rightUnitor_eq, rightUnitor_eq]
      simp only [eqToIso.hom, eqToIso.inv]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm)
  refine loopAct_eq (r := ringAt) (Ψ := parallels T) cupOne_comp_act (fun A => h.1 strand A) h.2
    (fun A => ?_) A
  have e : ∀ {A B : Local} (h : A = B), mk l ◁ eqToHom h ≫ parallels T B =
      parallels T A ≫ mk m ◁ eqToHom h := by
    rintro A B rfl
    simp
  rw [associator_eq, eqToIso.inv]
  exact e _

/-- The class of the closure of a marked strand is the closure of its class. -/
theorem classOf_closure {l m : ℕ} (T : MarkedStrand l 0 m 0) :
    classOf T.closure = LoopTurn.closing (parallels T strand) := by
  simp only [LoopTurn.closing, LoopTurn.bendAt, associator_eq, rightUnitor_eq, eqToIso.hom,
    eqToIso.inv]
  change mk l ◁ cupOne ≫ parallels T strand ▷ strand ≫ mk m ◁ capOne = _
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  simp only [Category.assoc]
  rfl

/-- Adding strands on the left and on the right of a morphism in either order gives the same, up to
rebracketing. -/
theorem whisker_assoc_heq (A B : Local) {V W : Local} (f : V ⟶ W) :
    HEq ((A ◁ f) ▷ B) (A ◁ (f ▷ B)) := by
  rw [whisker_assoc, associator_eq, associator_eq, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]

/-- The minimum of a pair of strands, made from those of its two members, consists of nested
minima. -/
theorem tensor_strand_coevaluation :
    @ExactPairing.coevaluation _ _ _ (strand ⊗ strand) (strand ⊗ strand) ExactPairing.tensor =
      cupAt (strand ⊗ strand) := by
  rw [ExactPairing.tensor_coevaluation]
  simp only [monoidalComp, MonoidalCoherence.iso]
  simp [associator_eq, rightUnitor_eq]
  refine Eq.symm ?_
  change cupAt (mk (1 + 1)) = _
  rw [cupAt_succ, cupAt_strand]
  simp only [eqToHom_refl, Category.comp_id]
  repeat erw [MonoidalCategory.whiskerLeft_id]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  exact congrArg (cupOne ≫ ·) (eq_of_heq (whisker_assoc_heq strand strand cupOne))

/-- The maximum of a pair of strands, made from those of its two members, consists of nested
maxima. -/
theorem tensor_strand_evaluation :
    @ExactPairing.evaluation _ _ _ (strand ⊗ strand) (strand ⊗ strand) ExactPairing.tensor =
      capAt (strand ⊗ strand) := by
  rw [ExactPairing.tensor_evaluation]
  simp only [monoidalComp, MonoidalCoherence.iso]
  simp [associator_eq, leftUnitor_eq]
  refine Eq.symm ?_
  change capAt (mk (1 + 1)) = _
  rw [capAt_succ, capAt_strand]
  simp only [eqToHom_refl, Category.id_comp]
  repeat erw [MonoidalCategory.whiskerLeft_id]
  repeat erw [Category.id_comp]
  exact congrArg (· ≫ capOne) (eq_of_heq (whisker_assoc_heq strand strand capOne))

/-- A closed marked strand with a dotted unknot of its own cancels. -/
theorem classOf_ringedClosure {l m : ℕ} (T : MarkedStrand l 0 m 0) :
    classOf T.ringedClosure = classOf (T.realize 0) := by
  have h := LoopTurn.loopAct_unit (parallels T strand) (ringAt strand)
    (ringAt (strand ⊗ 𝟙_ Local)) (by
      rw [rightUnitor_eq]
      change ringAt strand = 𝟙 strand ≫ ringAt strand ≫ 𝟙 strand
      rw [Category.id_comp, Category.comp_id])
  rw [loopAct_parallels] at h
  refine Eq.trans ?_ h.symm
  rw [associator_eq, associator_eq, rightUnitor_eq, rightUnitor_eq]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  rfl

/-- A dotted unknot around the left halves of three nested maxima moves to their right halves. -/
theorem ringAt_turn_pair :
    letI : ExactPairing (strand ⊗ strand) (strand ⊗ strand) := ExactPairing.tensor
    ringAt ((strand ⊗ strand) ⊗ strand) ▷ (strand ⊗ (strand ⊗ strand)) ≫
      nestedEvaluation strand (strand ⊗ strand) =
      ((strand ⊗ strand) ⊗ strand) ◁ ringAt (strand ⊗ (strand ⊗ strand)) ≫
        nestedEvaluation strand (strand ⊗ strand) := by
  let : ExactPairing (strand ⊗ strand) (strand ⊗ strand) := ExactPairing.tensor
  have e : nestedEvaluation strand (strand ⊗ strand) = capAt (mk 3) := by
    rw [nestedEvaluation, tensor_strand_evaluation]
    refine Eq.symm ?_
    change capAt (mk (2 + 1)) = _
    rw [capAt_succ]
    simp only [associator_eq, leftUnitor_eq, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom]
    change 𝟙 _ ≫ (mk 2 ◁ capOne) ▷ mk 2 ≫ capAt (mk 2) =
      𝟙 _ ≫ 𝟙 _ ≫ mk 2 ◁ (capOne ▷ mk 2) ≫ 𝟙 _ ≫ capAt (mk 2)
    rw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp]
    exact congrArg (· ≫ capAt (mk 2)) (eq_of_heq (whisker_assoc_heq (mk 2) (mk 2) capOne))
  rw [e]
  exact classOf_sound (.ring_turn 3)

/-- The class of the slide over a closed marked strand is the band sum of the neighbouring strand
with a parallel of the closed one. -/
theorem classOf_slid_eq_slidForm {l m : ℕ} (T : MarkedStrand l 0 m 0) :
    classOf T.slid = LoopTurn.slidForm (parallels T (strand ⊗ strand)) := by
  simp only [LoopTurn.slidForm, tensor_strand_coevaluation, tensor_strand_evaluation]
  simp only [associator_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv]
  simp only [eqToHom_whiskerRight, whiskerLeft_eqToHom]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  rw [MarkedStrand.slid, classOf_comp, classOf_comp, classOf_comp, classOf_comp, classOf_strands,
    classOf_strands]
  repeat erw [Category.id_comp]
  rfl

/-- The slide over a closed marked strand. -/
theorem classOf_slid {l m : ℕ} (T : MarkedStrand l 0 m 0) :
    classOf (T.closure.tensor (.id 1)) = classOf T.slid := by
  rw [classOf_slid_eq_slidForm]
  refine Eq.trans ?_ (closing_whiskerRight_eq (Ψ := parallels T) (r := ringAt)
    (loopAct_parallels T (strand ⊗ strand)) ?_ ?_)
  · rw [← classOf_closure]
    rfl
  · exact ringAt_conj (α_ strand strand strand).symm rfl (by rw [associator_eq]; rfl)
  · let : ExactPairing (strand ⊗ strand) (strand ⊗ strand) := ExactPairing.tensor
    exact circle_right (cupOne_comp_act _) ringAt_turn_pair

end FurtherNotions.KirbyLocal.Local
