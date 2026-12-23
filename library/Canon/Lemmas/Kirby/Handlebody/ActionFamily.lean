import Canon.Lemmas.Kirby.Handlebody.SlideCancel

/-!
# The action of a pair of strands on bundles

Bending a family of parallels with values in the bundle gives a morphism to a pair of strands
whose action on every bundle is that family. In particular the minimum acts as the identity, the
bent action is absorbed by the action, and the action is multiplicative.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.KirbyTangleCat

attribute [local instance] strandPairing

/-- A family to the bundle which comes from a marked strand. -/
def IsActionFamily {L : KirbyTangleCat} (Ψ : ∀ A : KirbyTangleCat, L ⊗ A ⟶ A) : Prop :=
  IsArcFamily fun A => Ψ A ≫ (λ_ A).inv

/-- Slide and cancel, for morphisms to the bundle. -/
theorem IsActionFamily.bend_action {L : KirbyTangleCat} {Ψ : ∀ A : KirbyTangleCat, L ⊗ A ⟶ A}
    (hΨ : IsActionFamily Ψ) (A : KirbyTangleCat) :
    LoopTurn.bend (Ψ strand) ▷ A ≫ action A = Ψ A := by
  obtain ⟨n⟩ := A
  have h := IsArcFamily.familyLoop_eq n hΨ
  rw [familyLoop, LoopTurn.loopAct_unitor] at h
  rw [← cancel_mono (λ_ (KirbyTangleCat.mk n)).inv, Category.assoc]
  exact h

/-- A bent family is fixed by the bent action. -/
theorem IsActionFamily.bend_comp_bend_action {L : KirbyTangleCat}
    {Ψ : ∀ A : KirbyTangleCat, L ⊗ A ⟶ A} (hΨ : IsActionFamily Ψ) :
    LoopTurn.bend (Ψ strand) ≫ LoopTurn.bend (action strand) = LoopTurn.bend (Ψ strand) := by
  rw [LoopTurn.bend_comp_bend, hΨ.bend_action]

/-- The identity is a family. -/
theorem isActionFamily_leftUnitor : IsActionFamily fun A => (λ_ A).hom :=
  (isArcFamily_whiskerRight (𝟙 (𝟙_ KirbyTangleCat))).congr fun A => by simp

/-- A minimum acts as the identity. -/
theorem cupOne_action (A : KirbyTangleCat) : cupOne ▷ A ≫ action A = (λ_ A).hom := by
  have h := isActionFamily_leftUnitor.bend_action A
  rw [LoopTurn.bend_leftUnitor] at h
  exact h

/-- The action of a pair on a bundle, beside further strands. -/
theorem isArcFamily_whiskerLeft_action (P : KirbyTangleCat) :
    IsArcFamily fun A => (α_ P (strand ⊗ strand) A).hom ≫ P ◁ action A :=
  ((isArcFamily_whiskerRight (α_ P strand strand).inv).comp
    ((isArcFamily_ring (P ⊗ strand) strand).comp
      (isArcFamily_whiskerRight
        ((α_ P strand strand).hom ≫ P ◁ ε_ strand strand ≫ (ρ_ P).hom)))).congr fun A =>
          (LoopTurn.whiskerLeft_act_eq P (ringAt (strand ⊗ A))).symm

/-- The action is a family. -/
theorem isActionFamily_action : IsActionFamily action :=
  ((isArcFamily_whiskerRight (λ_ (strand ⊗ strand)).inv).comp
    (isArcFamily_whiskerLeft_action (𝟙_ KirbyTangleCat))).congr fun A => by simp

/-- The bent action is absorbed by the action. -/
theorem bend_action_comp_action (A : KirbyTangleCat) :
    LoopTurn.bend (action strand) ▷ A ≫ action A = action A :=
  isActionFamily_action.bend_action A

/-- Acting twice is a family. -/
theorem isActionFamily_action_action : IsActionFamily fun A =>
    (α_ (strand ⊗ strand) (strand ⊗ strand) A).hom ≫ (strand ⊗ strand) ◁ action A ≫ action A :=
  ((isArcFamily_whiskerLeft_action (strand ⊗ strand)).comp isActionFamily_action).congr
    fun A => by simp

theorem ringAt_conj {A B : KirbyTangleCat} (e : A ≅ B) (h : A = B) (he : e = eqToIso h) :
    ringAt A = e.hom ≫ ringAt B ≫ e.inv := by
  subst he h
  simp

theorem ringAt_leftUnitor (A : KirbyTangleCat) :
    ringAt (𝟙_ KirbyTangleCat ⊗ A) = (λ_ A).hom ≫ ringAt A ≫ (λ_ A).inv :=
  ringAt_conj _ _ (leftUnitor_eq A)

/-- A dotted unknot around the bundle alone is a family. -/
theorem isActionFamily_ringAt : IsActionFamily fun A => (λ_ A).hom ≫ ringAt A := by
  refine ((isArcFamily_whiskerRight (ρ_ (𝟙_ KirbyTangleCat)).inv).comp
    ((isArcFamily_ring (𝟙_ KirbyTangleCat) (𝟙_ KirbyTangleCat)).comp
      (isArcFamily_whiskerRight (ρ_ (𝟙_ KirbyTangleCat)).hom))).congr fun A => ?_
  rw [ringAt_leftUnitor]
  monoidal

/-- A loop with a dotted unknot of its own cancels. -/
theorem IsActionFamily.cut {L : KirbyTangleCat} {Ψ : ∀ A : KirbyTangleCat, L ⊗ A ⟶ A}
    (hΨ : IsActionFamily Ψ) (A : KirbyTangleCat) :
    LoopTurn.bend (L ◁ ringAt strand ≫ Ψ strand) ▷ A ≫ action A =
      ((ρ_ L).inv ≫ Ψ (𝟙_ KirbyTangleCat)) ▷ A ≫ (λ_ A).hom ≫ ringAt A := by
  obtain ⟨n⟩ := A
  let := bundlePairing (KirbyTangleCat.mk n)
  have hε : HEq (ε_ (KirbyTangleCat.mk n) (KirbyTangleCat.mk n)) (capAt ⟨n⟩) :=
    heq_of_eq (bundlePairing_evaluation _)
  let : ExactPairing (strand ⊗ (KirbyTangleCat.mk n)) (KirbyTangleCat.mk (n + 1)) :=
    inferInstanceAs (ExactPairing (strand ⊗ (KirbyTangleCat.mk n))
      ((KirbyTangleCat.mk n) ⊗ strand))
  have hn : strand ⊗ (KirbyTangleCat.mk n) = ⟨n + 1⟩ := congrArg mk (Nat.add_comm 1 n)
  have h := turn_of_heq hn (tensor_evaluation_heq rfl rfl hε)
  have h₀ : ringAt ⟨n⟩ ▷ (KirbyTangleCat.mk n) ≫ ε_ (KirbyTangleCat.mk n) ⟨n⟩ =
      (KirbyTangleCat.mk n) ◁ ringAt ⟨n⟩ ≫ ε_ (KirbyTangleCat.mk n) ⟨n⟩ := turn_of_heq rfl hε
  have hr : η_ strand strand ≫ ringAt strand ▷ strand =
      η_ strand strand ≫ strand ◁ ringAt strand := by
    have h1 := ringAt_turn_cup strand
    rw [show cupAt strand = η_ strand strand from nestedCup_strand] at h1
    exact h1
  have hc := LoopTurn.loopAct_cut (Ψ strand ≫ (λ_ strand).inv) (ringAt strand) _
    (ringAt (strand ⊗ ⟨n⟩)) (ringAt ⟨n⟩) (ringAt ⟨n⟩) ((ρ_ L).inv ≫ Ψ (𝟙_ KirbyTangleCat))
    hr h h₀ ?_
  · rw [← Category.assoc (L ◁ ringAt strand), LoopTurn.loopAct_unitor] at hc
    rw [← cancel_mono (λ_ (KirbyTangleCat.mk n)).inv, Category.assoc]
    refine hc.trans ?_
    simp
  · let g : 𝟙_ KirbyTangleCat ⟶ (𝟙_ KirbyTangleCat ⊗ (KirbyTangleCat.mk n)) ⊗ ⟨n⟩ :=
      (ρ_ (𝟙_ KirbyTangleCat)).inv ≫ 𝟙_ KirbyTangleCat ◁ η_ (KirbyTangleCat.mk n) ⟨n⟩ ≫
        (α_ (𝟙_ KirbyTangleCat) (KirbyTangleCat.mk n) ⟨n⟩).inv
    obtain ⟨T, hT⟩ :=
      (hΨ.comp ((isArcFamily_whiskerRight g).comp (isArcFamily_ring _ _))).exists_markedStrand
    have e₁ : arcOne T = _ := eq_of_heq (hT strand)
    have e₀ : (homMk (T.realize 0) : L ⊗ 𝟙_ KirbyTangleCat ⟶ _ ⊗ 𝟙_ KirbyTangleCat) = _ :=
      eq_of_heq (hT (𝟙_ KirbyTangleCat))
    have hcp := ringedClosure_eq T
    rw [e₁, e₀] at hcp
    simp only [Category.assoc] at hcp ⊢
    refine Eq.trans hcp ?_
    rw [ringAt_conj (ρ_ (KirbyTangleCat.mk n)) _ (rightUnitor_eq _)]
    simp only [g]
    monoidal

end Kirby.KirbyTangleCat
