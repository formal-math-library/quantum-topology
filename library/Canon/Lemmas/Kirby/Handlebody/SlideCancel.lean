import Canon.Lemmas.Kirby.Handlebody.ArcFamily

/-!
# Slide and cancel

A pair of strands bent from a marked strand acts on a bundle as the parallels of the marked
strand: the bundle slides over the loop, one strand after the other, and the loop cancels with
the dotted unknot.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.KirbyTangleCat

open KirbyDiagram

/-- The action of a bent family on a bundle. -/
def familyLoop {L M : KirbyTangleCat} (F : L ⊗ strand ⟶ M ⊗ strand) (A : KirbyTangleCat) :
    L ⊗ A ⟶ M ⊗ A :=
  letI := strandPairing
  LoopTurn.loopAct F (ringAt (strand ⊗ A))

/-- The realisation of a marked arc with one strand. -/
abbrev arcOne {L N : KirbyTangleCat} (T : MarkedStrand L.ends 0 N.ends 0) :
    L ⊗ strand ⟶ N ⊗ strand :=
  homMk (T.realize 1)

/-- The realisation of a marked arc with two strands. -/
abbrev arcTwo {L N : KirbyTangleCat} (T : MarkedStrand L.ends 0 N.ends 0) :
    L ⊗ (strand ⊗ strand) ⟶ N ⊗ (strand ⊗ strand) :=
  homMk (T.realize 2)

theorem homMk_closure {L N : KirbyTangleCat} (T : MarkedStrand L.ends 0 N.ends 0) :
    (homMk T.closure : L ⟶ N) = @LoopTurn.closing _ _ _ strand strandPairing _ _ (arcOne T) := by
  let := strandPairing
  simp only [LoopTurn.closing, LoopTurn.bendAt, associator_eq, rightUnitor_eq, eqToIso.hom,
    eqToIso.inv]
  change L ◁ cupOne ≫ arcOne T ▷ strand ≫ N ◁ capOne = _
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  simp only [Category.assoc]
  rfl

theorem tensor_strand_coevaluation :
    @ExactPairing.coevaluation _ _ _ (strand ⊗ strand) (strand ⊗ strand)
      (@ExactPairing.tensor _ _ _ strand strand strand strand strandPairing strandPairing) =
      cupAt (strand ⊗ strand) := by
  let := strandPairing
  rw [ExactPairing.tensor_coevaluation]
  simp only [monoidalComp, MonoidalCoherence.iso]
  simp [associator_eq, rightUnitor_eq]
  refine Eq.symm ?_
  change cupAt ⟨1 + 1⟩ = _
  rw [cupAt_succ, cupAt_succ, show cupAt (KirbyTangleCat.mk 0) = 𝟙 (𝟙_ KirbyTangleCat) from rfl]
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  erw [eq_of_heq ((whiskerRight_unit_heq _).trans (unit_whiskerLeft_heq cupOne))]
  repeat erw [MonoidalCategory.whiskerLeft_id]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  exact congrArg (cupOne ≫ ·) (eq_of_heq (whisker_assoc_heq strand strand cupOne))

theorem tensor_strand_evaluation :
    @ExactPairing.evaluation _ _ _ (strand ⊗ strand) (strand ⊗ strand)
      (@ExactPairing.tensor _ _ _ strand strand strand strand strandPairing strandPairing) =
      capAt (strand ⊗ strand) := by
  let := strandPairing
  rw [ExactPairing.tensor_evaluation]
  simp only [monoidalComp, MonoidalCoherence.iso]
  simp [associator_eq, leftUnitor_eq]
  refine Eq.symm ?_
  change capAt ⟨1 + 1⟩ = _
  rw [capAt_succ, capAt_succ, show capAt (KirbyTangleCat.mk 0) = 𝟙 (𝟙_ KirbyTangleCat) from rfl]
  simp only [eqToHom_refl, Category.id_comp]
  erw [eq_of_heq ((whiskerRight_unit_heq _).trans (unit_whiskerLeft_heq capOne))]
  repeat erw [MonoidalCategory.whiskerLeft_id]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  exact congrArg (· ≫ capOne) (eq_of_heq (whisker_assoc_heq strand strand capOne))

theorem nestedCup_strand : cupAt strand = cupOne := by
  refine (cupAt_succ 0).trans ?_
  rw [show cupAt (KirbyTangleCat.mk 0) = 𝟙 (𝟙_ KirbyTangleCat) from rfl]
  erw [Category.id_comp, Category.comp_id]
  exact eq_of_heq ((whiskerRight_unit_heq _).trans (unit_whiskerLeft_heq cupOne))

/-- A closed marked strand with a dotted unknot of its own cancels, as classes. -/
theorem ringedClosure_eq {L N : KirbyTangleCat} (T : MarkedStrand L.ends 0 N.ends 0) :
    letI := strandPairing
    (ρ_ L).inv ≫ L ◁ η_ strand strand ≫ (α_ L strand strand).inv ≫
      (arcOne T ⊗ₘ ringAt strand) ≫
      (α_ N strand strand).hom ≫ N ◁ ε_ strand strand ≫ (ρ_ N).hom =
      (ρ_ L).inv ≫ homMk (T.realize 0) ≫ (ρ_ N).hom := by
  rw [associator_eq, associator_eq, rightUnitor_eq, rightUnitor_eq]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  exact homMk_sound (KirbyDiagram.TwoDeformation.cancel_pair T)

/-- The slide over a closed marked strand, as classes. -/
theorem closing_whiskerRight_eq_slidForm {L N : KirbyTangleCat}
    (T : MarkedStrand L.ends 0 N.ends 0) :
    @LoopTurn.closing _ _ _ strand strandPairing _ _ (arcOne T) ▷ strand =
      @LoopTurn.slidForm _ _ _ strand strandPairing _ _ (arcTwo T) := by
  let := strandPairing
  rw [← homMk_closure]
  refine (homMk_sound (KirbyDiagram.TwoDeformation.slide T)).trans ?_
  simp only [LoopTurn.slidForm, tensor_strand_coevaluation, tensor_strand_evaluation]
  simp only [associator_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv]
  simp only [eqToHom_whiskerRight, whiskerLeft_eqToHom]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  rw [MarkedStrand.slid, homMk_comp, homMk_comp, homMk_comp, homMk_comp, homMk_strands, homMk_strands]
  repeat erw [Category.id_comp]
  rfl

theorem tensor_evaluation_heq {A : KirbyTangleCat} {n : ℕ} (hA : A = ⟨n⟩)
    [ExactPairing A (KirbyTangleCat.mk n)] [p : ExactPairing strand strand]
    (hp : ε_ strand strand = capOne)
    (hε : HEq (ε_ A (KirbyTangleCat.mk n)) (capAt ⟨n⟩)) :
    HEq (ε_ (strand ⊗ A) ((KirbyTangleCat.mk n) ⊗ strand)) (capAt ⟨n + 1⟩) := by
  subst hA
  rw [ExactPairing.tensor_evaluation, capAt_succ, eq_of_heq hε, hp]
  simp only [monoidalComp, MonoidalCoherence.iso]
  simp [associator_eq, leftUnitor_eq, whiskerLeft_eqToHom]

theorem turn_of_heq {B : KirbyTangleCat} {n : ℕ} (hB : B = ⟨n⟩)
    [ExactPairing B (KirbyTangleCat.mk n)]
    (hε : HEq (ε_ B (KirbyTangleCat.mk n)) (capAt ⟨n⟩)) :
    ringAt ⟨n⟩ ▷ B ≫ ε_ B (KirbyTangleCat.mk n) =
      (KirbyTangleCat.mk n) ◁ ringAt B ≫ ε_ B (KirbyTangleCat.mk n) := by
  subst hB
  rw [eq_of_heq hε]
  exact ringAt_turn _

theorem IsRingNatural.ringAt_comm {A B : KirbyTangleCat} {f : A ⟶ B} (hf : IsRingNatural f) :
    ringAt A ≫ f = f ≫ ringAt B := by
  have h := hf (𝟙_ KirbyTangleCat) (𝟙_ KirbyTangleCat)
  exact ringAt_comm_conj (congrArg mk (Nat.zero_add _)) (congrArg mk (Nat.zero_add _))
    ((whiskerRight_unit_heq _).trans (unit_whiskerLeft_heq f)) h

/-- A bent family acts on a bundle as its parallels. -/
theorem IsArcFamily.familyLoop_eq : ∀ (n : ℕ) {L M : KirbyTangleCat}
    {Φ : ∀ A : KirbyTangleCat, L ⊗ A ⟶ M ⊗ A}, IsArcFamily Φ →
      familyLoop (Φ strand) ⟨n⟩ = Φ ⟨n⟩ := by
  intro n
  induction n with
  | zero =>
    intro L M Φ hΦ
    obtain ⟨T, hT⟩ := hΦ.exists_markedStrand
    have h₁ : arcOne T = Φ strand := eq_of_heq (hT strand)
    have h₀ : (homMk (T.realize 0) : L ⊗ 𝟙_ KirbyTangleCat ⟶ M ⊗ 𝟙_ KirbyTangleCat) =
        Φ (𝟙_ KirbyTangleCat) := eq_of_heq (hT (𝟙_ KirbyTangleCat))
    have hc := homMk_sound (KirbyDiagram.TwoDeformation.cancel_pair T)
    let := strandPairing
    change LoopTurn.loopAct (Φ strand) (ringAt (strand ⊗ 𝟙_ KirbyTangleCat)) = Φ (𝟙_ KirbyTangleCat)
    rw [LoopTurn.loopAct_unit (Φ strand) (ringAt strand) _ ?_, ← h₀, ← h₁]
    · refine Eq.trans ?_ hc
      rw [associator_eq, associator_eq, rightUnitor_eq, rightUnitor_eq]
      repeat erw [Category.id_comp]
      repeat erw [Category.comp_id]
      rfl
    · change ringAt strand = 𝟙 strand ≫ ringAt strand ≫ 𝟙 strand
      rw [Category.id_comp, Category.comp_id]
  | succ n ih =>
    intro L M Φ hΦ
    have hn : (KirbyTangleCat.mk (n + 1)) = strand ⊗ ⟨n⟩ := congrArg mk (Nat.add_comm n 1)
    change familyLoop (Φ strand) (KirbyTangleCat.mk (n + 1)) = Φ (KirbyTangleCat.mk (n + 1))
    rw [hn]
    let := strandPairing
    let := bundlePairing (KirbyTangleCat.mk n)
    have hp : ε_ strand strand = capOne := rfl
    have hε : HEq (ε_ (KirbyTangleCat.mk n) (KirbyTangleCat.mk n)) (capAt ⟨n⟩) :=
      heq_of_eq (bundlePairing_evaluation _)
    have h1 := tensor_evaluation_heq rfl hp hε
    let : ExactPairing (strand ⊗ (KirbyTangleCat.mk n)) (KirbyTangleCat.mk (n + 1)) :=
      inferInstanceAs (ExactPairing (strand ⊗ (KirbyTangleCat.mk n))
        ((KirbyTangleCat.mk n) ⊗ strand))
    have hB : strand ⊗ (KirbyTangleCat.mk n) = ⟨n + 1⟩ := hn.symm
    have h2 := tensor_evaluation_heq (A := strand ⊗ (KirbyTangleCat.mk n)) (n := n + 1) hB hp h1
    have hA := turn_of_heq hB h1
    let : ExactPairing (strand ⊗ (strand ⊗ (KirbyTangleCat.mk n)))
        (KirbyTangleCat.mk (n + 1 + 1)) :=
      inferInstanceAs (ExactPairing (strand ⊗ (strand ⊗ (KirbyTangleCat.mk n)))
        ((KirbyTangleCat.mk (n + 1)) ⊗ strand))
    have hE := turn_of_heq (B := strand ⊗ (strand ⊗ (KirbyTangleCat.mk n))) (n := n + 1 + 1)
      (congrArg mk (show 1 + (1 + n) = n + 1 + 1 by omega)) h2
    refine (LoopTurn.loopAct_step' (A' := (KirbyTangleCat.mk n)) (Φ strand)
      (Φ (strand ⊗ strand)) (ringAt _) _ (ringAt _) (ringAt (strand ⊗ ⟨n⟩))
      (ringAt _) hE hA ?_ ?_).trans ?_
    · have hg : IsRingNatural (((KirbyTangleCat.mk n)) ◁ (capOne ▷ strand)) :=
        (isRingNatural_capOne.whiskerRight _).whiskerLeft _
      simp only [monoidalComp, MonoidalCoherence.iso]
      simp [associator_eq, leftUnitor_eq]
      repeat erw [MonoidalCategory.whiskerLeft_id]
      repeat erw [Category.id_comp]
      repeat erw [Category.comp_id]
      exact hg.ringAt_comm
    · let g : M ⟶ (M ⊗ (strand ⊗ (KirbyTangleCat.mk n))) ⊗ ((KirbyTangleCat.mk n) ⊗ strand) :=
        (ρ_ M).inv ≫ M ◁ η_ (strand ⊗ (KirbyTangleCat.mk n)) ((KirbyTangleCat.mk n) ⊗ strand) ≫
          (α_ M (strand ⊗ (KirbyTangleCat.mk n)) ((KirbyTangleCat.mk n) ⊗ strand)).inv
      obtain ⟨T, hT⟩ :=
        (hΦ.comp ((isArcFamily_whiskerRight g).comp (isArcFamily_ring _ _))).exists_markedStrand
      have h := closing_whiskerRight_eq_slidForm T
      have e₁ : arcOne T = _ := eq_of_heq (hT strand)
      have e₂ : arcTwo T = _ := eq_of_heq (hT (strand ⊗ strand))
      rw [e₁, e₂] at h
      exact h
    · have h := ih (hΦ.shift strand)
      simp only [familyLoop] at h
      erw [h]
      simp

end Kirby.KirbyTangleCat
