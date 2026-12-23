/-
The twist of the bimodules with crossings of a commutative algebra is that of local modules.
-/
import Canon.Lemmas.FurtherNotions.CommutativeDatum.LocalBraiding
import Canon.Lemmas.TensorCat.CondensationDim.LocalTwist

/-!
# The twist over a commutative algebra

For the orbifold datum of a commutative algebra `A` the twist of the bimodules with crossings is
the twist of the underlying objects, as the two caps of an object agree up to that twist.

## Main results

* `FurtherNotions.CommutativeDatum.twist_app`: the twist of an object.
-/

universe w v u

noncomputable section

namespace FurtherNotions.CommutativeDatum

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT TensorCat
  SpecialOrbifoldDatum Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C}
  [FrobeniusObj A] {θ : 𝟭 C ≅ 𝟭 C}

/-- The twist commutes with the coaction on a local module. -/
theorem twist_coactRight (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A) (M : LocalMod A) :
    θ.hom.app M.X ≫ coactRight M = coactRight M ≫ θ.hom.app M.X ▷ A :=
  coRight_natural (LocalMod.act_comp_twist_app hθ hA M).symm

omit [FrobeniusObj A] in
/-- A factor passes a pairing. -/
theorem braiding_inv_pairing {X Y : C} (f : X ⊗ Y ⟶ 𝟙_ C) :
    (β_ A X).inv ▷ Y ≫ (α_ A X Y).hom ≫ A ◁ f ≫ (ρ_ A).hom =
      (α_ X A Y).hom ≫ X ◁ (β_ A Y).hom ≫ (α_ X Y A).inv ≫ f ▷ A ≫ (λ_ A).hom := by
  have h : A ◁ f ≫ (ρ_ A).hom = (β_ A (X ⊗ Y)).hom ≫ f ▷ A ≫ (λ_ A).hom := by
    rw [← braiding_naturality_right_assoc]
    simp
  rw [h, braiding_tensor_right_hom]
  simp

variable [RightRigidCategory C] [IsCommMonObj A]

/-- The caps with the algebra leaving on either side agree up to the twist. -/
theorem coactLeft_evaluationTwisted (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A) (M : LocalMod A) :
    coactLeft M ▷ (M.Xᘁ : C) ≫ (α_ A M.X (M.Xᘁ : C)).hom ≫ A ◁ evaluationTwisted θ M.X ≫
        (ρ_ A).hom =
      θ.hom.app M.X ▷ (M.Xᘁ : C) ≫ (β_ M.X (M.Xᘁ : C)).hom ≫ (M.Xᘁ : C) ◁ coactRight M ≫
        (α_ (M.Xᘁ : C) M.X A).inv ≫ ε_ M.X (M.Xᘁ : C) ▷ A ≫ (λ_ A).hom := by
  rw [← coactRight_crossLeftwards M true, comp_whiskerRight_assoc]
  change _ ≫ (β_ A M.X).inv ▷ (M.Xᘁ : C) ≫ _ = _
  rw [braiding_inv_pairing, ← braiding_naturality_left_assoc, ← comp_whiskerRight_assoc,
    twist_coactRight hθ hA, braiding_tensor_left_hom, evaluationTwisted]
  let t : M.X ⟶ M.X := θ.hom.app M.X
  change coactRight M ▷ (M.Xᘁ : C) ≫ _ ≫ _ ≫ _ ≫ (t ▷ _ ≫ _ ≫ _) ▷ A ≫ _ =
    (coactRight M ≫ t ▷ A) ▷ (M.Xᘁ : C) ≫ _
  simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc]

omit [IsCommMonObj A] in
/-- The cap with the algebra leaving on the right. -/
theorem cap_coactRight (M : LocalMod A) :
    (ρ_ _).inv ≫ ((M.Xᘁ : C) ⊗ M.X) ◁ (η[A] ≫ Δ[A]) ⊗≫ (M.Xᘁ : C) ◁ (𝟙 M.X ▷ A ≫ M.act) ▷ A ⊗≫
        ε_ M.X (M.Xᘁ : C) ▷ A ≫ (λ_ A).hom ≫ 𝟙 A =
      (M.Xᘁ : C) ◁ coactRight M ≫ (α_ (M.Xᘁ : C) M.X A).inv ≫ ε_ M.X (M.Xᘁ : C) ▷ A ≫
        (λ_ A).hom := by
  rw [coactRight, coRight, id_whiskerRight, Category.id_comp, Category.comp_id]
  monoidal

omit [IsCommMonObj A] in
/-- The cap with the algebra leaving on the left. -/
theorem cap_coactLeft (M : LocalMod A) :
    (λ_ _).inv ≫ (η[A] ≫ Δ[A]) ▷ (M.X ⊗ (M.Xᘁ : C)) ⊗≫
        A ◁ (A ◁ 𝟙 M.X ≫ leftAct M) ▷ (M.Xᘁ : C) ⊗≫ A ◁ evaluationTwisted θ M.X ≫ (ρ_ A).hom ≫
          𝟙 A =
      coactLeft M ▷ (M.Xᘁ : C) ≫ (α_ A M.X (M.Xᘁ : C)).hom ≫ A ◁ evaluationTwisted θ M.X ≫
        (ρ_ A).hom := by
  rw [coactLeft, coLeft, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  monoidal

section Datum

variable {k : Type w} [Field k] [Preadditive C] [Linear k C]
  {hk : ∃ e : k ≃* End (𝟙_ C), ∀ c, e c = c • 1} {hθ : IsRibbon θ}
  {hs : IsSymmetricAlgebra A θ ε[A]} {hA : Δ[A] ≫ μ[A] = 𝟙 A}
  (X : (datum A hk hθ hs hA).CrossingObject)

/-- The weights of an object act trivially from the left. -/
theorem actLeftBy_psi : actLeftBy X.bimodule.actLeft (datum A hk hθ hs hA).psi.hom = 𝟙 X.X :=
  actLeftBy_id (bimoduleOf X).one_actLeft

/-- The cap of an object, with the algebra leaving on the right. -/
theorem capLeft_eq : X.capLeft = (X.Xᘁ : C) ◁ coactRight (toLocal X) ≫
    (α_ (X.Xᘁ : C) X.X A).inv ≫ ε_ X.X (X.Xᘁ : C) ▷ A ≫ (λ_ A).hom := by
  have h := cap_coactRight (toLocal X)
  rw [CrossingObject.capLeft, actLeftBy_psi]
  exact h

/-- The cap of an object, with the algebra leaving on the left. -/
theorem capRight_eq : X.capRight = coactLeft (toLocal X) ▷ (X.Xᘁ : C) ≫
    (α_ A X.X (X.Xᘁ : C)).hom ≫ A ◁ evaluationTwisted θ X.X ≫ (ρ_ A).hom := by
  have h := cap_coactLeft (θ := θ) (toLocal X)
  rw [leftAct_toLocal] at h
  rw [CrossingObject.capRight, actRightBy_psi]
  exact h

/-- The two caps of an object agree up to the twist. -/
theorem capRight_eq_twist (hθA : θ.hom.app A = 𝟙 A) : X.capRight =
    θ.hom.app X.X ▷ (X.Xᘁ : C) ≫ (β_ X.X (X.Xᘁ : C)).hom ≫ X.capLeft := by
  rw [capRight_eq, capLeft_eq]
  exact coactLeft_evaluationTwisted hθ.1 hθA (toLocal X)

end Datum

section Canonical

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {hk : ∃ e : k ≃* End (𝟙_ C), ∀ c, e c = c • 1} {hθ : IsRibbon θ}
  {hs : IsSymmetricAlgebra A θ ε[A]} {hA : Δ[A] ≫ μ[A] = 𝟙 A}
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [MonoidalCategory (datum A hk hθ hs hA).CrossingObject]
  [BraidedCategory (datum A hk hθ hs hA).CrossingObject]
  [RightRigidCategory (datum A hk hθ hs hA).CrossingObject]
  {θ' : 𝟭 (datum A hk hθ hs hA).CrossingObject ≅ 𝟭 (datum A hk hθ hs hA).CrossingObject}
  {L : (CrossingObject.forget (datum A hk hθ hs hA)).LaxMonoidal}
  (hL : (datum A hk hθ hs hA).IsCanonicalStructure θ' L)
  (X : (datum A hk hθ hs hA).CrossingObject)

include hL

/-- **The twist of an object is the twist of the underlying object.** -/
theorem twist_app (hθA : θ.hom.app A = 𝟙 A) : (θ'.hom.app X).1 = θ.hom.app X.X := by
  let T := (LocalMod.twistIso hθ.1 hθA).hom.app (toLocal X)
  let t : X ⟶ X := (localFunctor hk hθ hs hA).preimage T
  have ht : t.1 = θ.hom.app X.X :=
    congrArg Subtype.val ((localFunctor hk hθ hs hA).map_preimage T)
  have h : θ'.hom.app X = t := by
    refine FurtherTheory.Orbifold.eq_of_braiding_evaluation ?_
    obtain ⟨d, -, -, h₁, -, h₂, -⟩ := hL.duality X
    obtain ⟨s, hs', -⟩ := FurtherTheory.Orbifold.exists_section
      (hL.isTensorOver X (Xᘁ : (datum A hk hθ hs hA).CrossingObject))
    let V : (datum A hk hθ hs hA).CrossingObject := Xᘁ
    replace hs' : s ≫ tensorProj L X V = 𝟙 _ := hs'
    replace h₁ : tensorProj L V X ≫ (ε_ X V).1 =
      d.hom ▷ X.X ≫ X.capLeft ≫ (datum A hk hθ hs hA).unitComparison L := h₁
    replace h₂ : tensorProj L X V ≫ (θ'.hom.app X ▷ V ≫ (β_ X V).hom ≫ ε_ X V).1 =
      X.X ◁ d.hom ≫ X.capRight ≫ (datum A hk hθ hs hA).unitComparison L := h₂
    have hβ : tensorProj L X V ≫ (β_ X V).hom.1 = CrossingObject.bubbleBraiding X V ≫
      tensorProj L V X := hL.braiding X V
    have hn : t.1 ▷ V.X ≫ tensorProj L X V = tensorProj L X V ≫ (t ▷ V).1 := L.μ_natural_left t V
    refine Subtype.ext ?_
    have key : tensorProj L X V ≫ (t ▷ V ≫ (β_ X V).hom ≫ ε_ X V).1 =
        X.X ◁ d.hom ≫ X.capRight ≫ (datum A hk hθ hs hA).unitComparison L := by
      rw [CrossingObject.comp_fst, CrossingObject.comp_fst, ← reassoc_of% hn, reassoc_of% hβ,
        reassoc_of% bubbleBraiding_tensorProj hL X V, h₁, capRight_eq_twist X hθA, ← ht,
        ← braiding_naturality_right_assoc, ← whisker_exchange_assoc]
      simp only [Category.assoc]
    have e := congrArg (s ≫ ·) (h₂.trans key.symm)
    simpa [← Category.assoc, hs'] using e
  exact (congrArg Subtype.val h).trans ht

end Canonical

end FurtherNotions.CommutativeDatum
