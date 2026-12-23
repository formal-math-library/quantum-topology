import Canon.Lemmas.FurtherTheory.SphereLinkValue.CutNumber
import Canon.Lemmas.FurtherTheory.SphereLinkValue.TurnedCap
import Canon.Lemmas.FurtherTheory.SphereLinkValue.TurnedValues
import Canon.Lemmas.Tangle.Coloured.ValueTwist
import Canon.TensorCat.CoendTwist

/-!
# The number of an unknot with a framing

A cap whose first strand makes `l` full twists has as value the power `l` of the twist followed by
the evaluation, so its number is the counit of the coend after the power `l` of the twist.

## Main results

* `FurtherTheory.hasValue_turnedCap`: the value of the cap.
* `FurtherTheory.cutNumber_turnedCap`: its number at a morphism from the unit object.
* `FurtherTheory.isCoendTwist_zpow`: the powers of a twist act on the coend by powers.
-/

universe v u

open Lyubashenko CategoryTheory MonoidalCategory TangleB Autonomous TangleB.RibbonCat

namespace FurtherTheory

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

/-- The twist of a word with one letter is the twist of the strand. -/
theorem twistWordAut_singleton (s : Bool) : twistWordAut [s] = twistAut s :=
  Iso.ext ((twist_hom_app _).trans (twistApp_pt s))

/-- The composite of the rules for a twisted strand beside another one, below a cap. -/
theorem turnedCap_coherence {D : Type u} [Category.{v} D] [MonoidalCategory D] {P A : D} {t : P ⟶ P}
    {t' : P ⊗ 𝟙_ D ⟶ P ⊗ 𝟙_ D} (h : t' ≫ (ρ_ P).hom = (ρ_ P).hom ≫ t) (e : P ⊗ A ⟶ 𝟙_ D) :
    ((P ◁ (λ_ (A ⊗ 𝟙_ D)).inv ≫ (α_ P (𝟙_ D) (A ⊗ 𝟙_ D)).inv) ≫ (t' ⊗ₘ 𝟙 (A ⊗ 𝟙_ D)) ≫
        (α_ P (𝟙_ D) (A ⊗ 𝟙_ D)).hom ≫ P ◁ (λ_ (A ⊗ 𝟙_ D)).hom) ≫ P ◁ (ρ_ A).hom ≫ e =
      P ◁ (ρ_ A).hom ≫ t ▷ A ≫ e := by
  obtain rfl : t' = (ρ_ P).hom ≫ t ≫ (ρ_ P).inv := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C]

/-- A strand with `l` full twists has as value the power `l` of the twist. -/
theorem hasValue_real_twistAut_zpow {φ : Aut (𝟭 C)} (hφ : TensorCat.IsRibbon φ) (l : ℤ) (A : C) :
    FramedHom.HasValue φ (FramedHom.stacking.real (twistAut false ^ l).hom) [(A, false)]
      [(A, false)] ((φ ^ l).hom.app (listObj signedObj [(A, false)])) := by
  have hn : Nonempty C := ⟨𝟙_ C⟩
  have hA : (FramedHom.stacking.real (twistWordAut [false] ^ l).hom :
      FramedHom [false] [false]).Admits [A] [A] := by
    rw [twistWordAut_singleton]
    exact (FramedHom.stacking.isClassOf_real_twistAut_zpow_twistArcs false l
      (k := fun _ => l) rfl).admits_iff.2 ((TangleB.admits_strands_iff [false]).2 ⟨rfl, rfl⟩)
  have h := FramedHom.hasValue_cval (vb := [(A, false)]) (vt := [(A, false)]) hφ
    (FramedHom.noCircles_real_twistWordAut_zpow [false] l) hA rfl rfl
  rw [← twistWordAut_singleton]
  exact (congrArg _ (FramedHom.cval_real_twistWordAut_zpow hφ l [(A, false)] hA)).mp h

/-- The value of a cap with `l` twists by the rules. -/
theorem hasValue_turnedCap {φ : Aut (𝟭 C)} (hφ : TensorCat.IsRibbon φ) (l : ℤ) (A : C) :
    FramedHom.HasValue φ (turnedCap l) [(A, false), (A, true)] []
      ((Aᘁ : C) ◁ (ρ_ A).hom ≫ (φ ^ l).hom.app (Aᘁ : C) ▷ A ≫ ε_ A (Aᘁ : C)) := by
  have hcap : FramedHom.HasValue φ (FramedHom.cap true) [(A, false), (A, true)] [] _ :=
    fun P hP => hP.2.2.2.2.2.1 A
  have h := ((hasValue_real_twistAut_zpow hφ l A).tensor
    (FramedHom.hasValue_strands φ [(A, true)] rfl)).comp hcap
  exact (congrArg (FramedHom.HasValue φ (v := cutWord 1) (w := []) (turnedCap l)
    [(A, false), (A, true)] []) (turnedCap_coherence ((φ ^ l).hom.naturality (ρ_ (Aᘁ : C)).hom).symm
      (ε_ A (Aᘁ : C)))).mp h

/-- The morphism to the coend from the objects of one pair of ends, without the unit objects. -/
theorem lineLegs_one_coherence {D : Type u} [Category.{v} D] [MonoidalCategory D] {P A F Z : D}
    (a : P ⊗ A ⟶ F) (g : F ⟶ Z) :
    ((α_ P A (𝟙_ D)).inv ≫ (a ⊗ₘ 𝟙 (𝟙_ D))) ≫ (ρ_ F).hom ≫ g = P ◁ (ρ_ A).hom ≫ a ≫ g := by
  simp [MonoidalCategory.tensorHom_def]

variable {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The counit of the coend after a twist, on the objects of one pair of ends. -/
theorem endLeg_comp_twist_comp_counit {ψ : 𝟭 C ≅ 𝟭 C} {hF : TensorCat.IsDualCoend (𝟭 C) F i}
    {T : F ⟶ F} (hT : TensorCat.IsCoendTwist ψ hF T) {e : F ⟶ 𝟙_ C}
    (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) (X : C) :
    endLeg i X ≫ T ≫ e =
      ψ.hom.app ((ᘁX : C)ᘁ : C) ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) ((ᘁX : C)ᘁ : C) := by
  have h : (leftDualIso X).hom ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) ((ᘁX : C)ᘁ : C) = ε_ (ᘁX : C) X :=
    rightDualIso_comp_evaluation _ _
  have nat : (leftDualIso X).inv ≫ ψ.hom.app X = ψ.hom.app ((ᘁX : C)ᘁ : C) ≫ (leftDualIso X).inv :=
    ψ.hom.naturality (leftDualIso X).inv
  rw [endLeg, Category.assoc, reassoc_of% hT X, he, ← comp_whiskerRight_assoc, nat,
    comp_whiskerRight_assoc, ← h, inv_hom_whiskerRight_assoc]

/-- The number at `Λ` of a cap with `l` twists is the counit of the coend at the image of `Λ` under
the power `l` of the twist. -/
theorem cutNumber_turnedCap {φ : Aut (𝟭 C)} (hφ : TensorCat.IsRibbon φ)
    (hF : TensorCat.IsDualCoend (𝟭 C) F i) (l : ℤ) {T : F ⟶ F}
    (hT : TensorCat.IsCoendTwist (φ ^ l) hF T) {e : F ⟶ 𝟙_ C}
    (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) (Λ : 𝟙_ C ⟶ F) :
    cutNumber hφ i Λ 1 (turnedCap l) = Λ ≫ T ≫ e := by
  have hf := noCircles_admits_turnedCap l
  refine (cutNumber_eq hφ hF hf Λ (Φ := (ρ_ F).hom ≫ T ≫ e) fun X => ?_).trans ?_
  · have h0 : lineLegs i 1 X = (α_ ((ᘁ(X 0) : C)ᘁ : C) (ᘁ(X 0) : C) (𝟙_ C)).inv ≫
        (endLeg i (X 0) ⊗ₘ 𝟙 (𝟙_ C)) :=
      (lineLegs_succ i 0 X).trans (congrArg (fun j => _ ≫ (_ ⊗ₘ j)) (Category.comp_id _))
    refine Eq.trans ?_ ((hasValue_turnedCap hφ l (ᘁ(X 0) : C)).eq_cval hφ hf.1)
    exact (congrArg (· ≫ (ρ_ F).hom ≫ T ≫ e) h0).trans
      ((lineLegs_one_coherence (endLeg i (X 0)) (T ≫ e)).trans
        (congrArg (_ ≫ ·) (endLeg_comp_twist_comp_counit hT he (X 0))))
  · have h : ((λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ F).hom ≫ T ≫ e = Λ ≫ T ≫ e := by
      simp [tensorHom_id, unitors_inv_equal]
    exact h

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The powers of an automorphism of the identity functor act on the coend by the powers of its
action. -/
theorem isCoendTwist_zpow {φ : Aut (𝟭 C)} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {T : Aut F}
    (hT : TensorCat.IsCoendTwist φ hF T.hom) (l : ℤ) :
    TensorCat.IsCoendTwist (φ ^ l) hF (T ^ l).hom := by
  have mul : ∀ {ψ χ : Aut (𝟭 C)} {S R : Aut F}, TensorCat.IsCoendTwist ψ hF S.hom →
      TensorCat.IsCoendTwist χ hF R.hom → TensorCat.IsCoendTwist (ψ * χ) hF (S * R).hom :=
    fun {ψ χ S R} h h' X => by
      show i X ≫ R.hom ≫ S.hom = (χ.hom.app X ≫ ψ.hom.app X) ▷ (ᘁX : C) ≫ i X
      rw [reassoc_of% h' X, h X, comp_whiskerRight_assoc]
  have inv : ∀ {ψ : 𝟭 C ≅ 𝟭 C} {S : F ≅ F}, TensorCat.IsCoendTwist ψ hF S.hom →
      TensorCat.IsCoendTwist ψ.symm hF S.inv := fun {ψ S} h X => by
    rw [Iso.comp_inv_eq, Category.assoc, h X, ← comp_whiskerRight_assoc]
    exact ((congrArg (· ≫ i X) ((congrArg (· ▷ (ᘁX : C)) (ψ.inv_hom_id_app X)).trans
      (id_whiskerRight _ _))).trans (Category.id_comp _)).symm
  induction l using Int.induction_on with
  | zero =>
    intro X
    exact (Category.comp_id _).trans
      ((congrArg (· ≫ i X) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm
  | succ l ih =>
    rw [zpow_add_one, zpow_add_one]
    exact mul ih hT
  | pred l ih =>
    rw [zpow_sub_one, zpow_sub_one]
    exact mul ih (inv hT)

end FurtherTheory
