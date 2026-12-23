import Canon.Lemmas.FurtherTheory.SphereLinkValue.CutExistence
import Canon.Lemmas.Tangle.Coloured.ValueRules
import Canon.Lyubashenko.LinkNumber
import Canon.TensorCat.CoendHopfPairing

/-!
# The tangle of a Hopf link

Two caps whose neighbouring feet are linked by two crossings are a tangle of a link with two
components, each of which passes once through the other.

## Main definitions and results

* `FurtherTheory.clasp`: the tangle.
* `FurtherTheory.exists_isCutTangle_clasp`: it is cut out of a link with two components.
* `FurtherTheory.cTangleMorphism_clasp`: its morphism is the Hopf pairing of two colours.
-/

universe v u

open Lyubashenko CategoryTheory MonoidalCategory Autonomous TangleB

namespace FurtherTheory

/-- The two crossings by which an upward and a downward strand are linked once. -/
noncomputable def linkedStrands : FramedHom [true, false] [true, false] :=
  FramedHom.stacking.comp (FramedHom.crossing true true false) (FramedHom.crossing true false true)

/-- Two caps side by side, the right foot of the first linked with the left foot of the second. -/
noncomputable def clasp : FT.of (cutWord 2) ⟶ FT.of [] :=
  FramedHom.stacking.comp
    (FramedHom.stacking.tensor (FramedHom.strands [false])
      (FramedHom.stacking.tensor linkedStrands (FramedHom.strands [true])))
    (FramedHom.stacking.tensor (FramedHom.cap true) (FramedHom.cap true))

/-- The linked strands admit two colours, each at both ends of its strand. -/
theorem admits_linkedStrands {S : Type*} {α β : List S} :
    linkedStrands.Admits α β ↔ ∃ x y, α = [x, y] ∧ β = [x, y] := by
  have hc : ∀ (s t : Bool) {α β : List S}, (FramedHom.crossing true s t).Admits α β ↔
      ∃ x y, α = [x, y] ∧ β = [y, x] := fun s t α β =>
    (FramedHom.isClassOf_mk _ _).admits_iff.trans (TangleB.admits_crossing_iff true (!s) (!t))
  rw [linkedStrands, FramedHom.stacking.admits_comp_iff]
  constructor
  · rintro ⟨γ, h₁, h₂⟩
    obtain ⟨x, y, rfl, rfl⟩ := (hc _ _).1 h₁
    obtain ⟨x', y', e, rfl⟩ := (hc _ _).1 h₂
    obtain ⟨rfl, rfl⟩ : y = x' ∧ x = y' := by simpa using e
    exact ⟨x, y, rfl, rfl⟩
  · rintro ⟨x, y, rfl, rfl⟩
    exact ⟨[y, x], (hc _ _).2 ⟨x, y, rfl, rfl⟩, (hc _ _).2 ⟨y, x, rfl, rfl⟩⟩

/-- The linked strands have no closed component. -/
theorem noCircles_linkedStrands : linkedStrands.NoCircles := by
  refine FramedHom.stacking.noCircles_comp_of_mid_unique
    ⟨_, FramedTangleB.crossing true _ _, FramedHom.isClassOf_mk _ _⟩
    ⟨_, FramedTangleB.crossing true _ _, FramedHom.isClassOf_mk _ _⟩ fun α γ β β' h₁ _ h₂ _ => ?_
  obtain ⟨x, y, rfl, rfl⟩ := (TangleB.admits_crossing_iff true _ _).1
    ((FramedHom.isClassOf_mk _ _).admits_iff.1 h₁)
  obtain ⟨x', y', e, rfl⟩ := (TangleB.admits_crossing_iff true _ _).1
    ((FramedHom.isClassOf_mk _ _).admits_iff.1 h₂)
  obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by simpa using e
  rfl

/-- The linked strands between two more strands admit four colours. -/
theorem admits_lower {S : Type*} [Nonempty S] {α β : List S} :
    (FramedHom.stacking.tensor (FramedHom.strands [false])
      (FramedHom.stacking.tensor linkedStrands (FramedHom.strands [true]))).Admits α β ↔
      α = β ∧ α.length = 4 := by
  rw [FramedHom.stacking.admits_tensor_iff]
  constructor
  · rintro ⟨α₁, α₂, β₁, β₂, rfl, rfl, h₁, h₂⟩
    obtain ⟨α₃, α₄, β₃, β₄, rfl, rfl, h₃, h₄⟩ := (FramedHom.stacking.admits_tensor_iff _ _).1 h₂
    obtain ⟨rfl, e₁⟩ := (FramedHom.admits_strands_iff _).1 h₁
    obtain ⟨rfl, e₄⟩ := (FramedHom.admits_strands_iff _).1 h₄
    obtain ⟨x, y, rfl, rfl⟩ := admits_linkedStrands.1 h₃
    exact ⟨rfl, by simp [e₁, e₄]⟩
  · rintro ⟨rfl, h⟩
    obtain ⟨x, y, z, w, rfl⟩ := List.length_eq_four.1 h
    exact ⟨[x], [y, z, w], [x], [y, z, w], rfl, rfl, (FramedHom.admits_strands_iff _).2 ⟨rfl, rfl⟩,
      (FramedHom.stacking.admits_tensor_iff _ _).2 ⟨[y, z], [w], [y, z], [w], rfl, rfl,
        admits_linkedStrands.2 ⟨y, z, rfl, rfl⟩, (FramedHom.admits_strands_iff _).2 ⟨rfl, rfl⟩⟩⟩

/-- Two caps admit two colours, each at both feet of one cap. -/
theorem admits_caps {S : Type*} {α β : List S} :
    (FramedHom.stacking.tensor (FramedHom.cap true) (FramedHom.cap true)).Admits α β ↔
      ∃ x y, α = [x, x, y, y] ∧ β = [] := by
  have hc : ∀ {α β : List S}, (FramedHom.cap true).Admits α β ↔ ∃ x, α = [x, x] ∧ β = [] :=
    (FramedHom.isClassOf_mk _ _).admits_iff.trans (TangleB.admits_cap_iff true)
  rw [FramedHom.stacking.admits_tensor_iff]
  constructor
  · rintro ⟨α₁, α₂, β₁, β₂, rfl, rfl, h₁, h₂⟩
    obtain ⟨x, rfl, rfl⟩ := hc.1 h₁
    obtain ⟨y, rfl, rfl⟩ := hc.1 h₂
    exact ⟨x, y, rfl, rfl⟩
  · rintro ⟨x, y, rfl, rfl⟩
    exact ⟨[x, x], [y, y], [], [], rfl, rfl, hc.2 ⟨x, rfl, rfl⟩, hc.2 ⟨y, rfl, rfl⟩⟩

/-- The clasp has no closed component. -/
theorem noCircles_clasp : FramedHom.NoCircles clasp := by
  refine FramedHom.stacking.noCircles_comp_of_mid_unique
    (noCircles_tensor ⟨_, FramedTangleB.strands _, FramedHom.isClassOf_mk _ _⟩
      (noCircles_tensor noCircles_linkedStrands
        ⟨_, FramedTangleB.strands _, FramedHom.isClassOf_mk _ _⟩))
    (noCircles_tensor ⟨_, FramedTangleB.cap true, FramedHom.isClassOf_mk _ _⟩
      ⟨_, FramedTangleB.cap true, FramedHom.isClassOf_mk _ _⟩) fun α γ β β' h₁ _ h₂ _ => ?_
  exact (admits_lower.1 h₁).1.symm.trans (admits_lower.1 h₂).1

/-- The clasp joins the ends of each of its two pairs. -/
theorem admits_clasp {S : Type*} [Nonempty S] (x y : S) :
    FramedHom.Admits clasp [x, x, y, y] ([] : List S) :=
  (FramedHom.stacking.admits_comp_iff _ _).2
    ⟨[x, x, y, y], admits_lower.2 ⟨rfl, rfl⟩, admits_caps.2 ⟨x, y, rfl, rfl⟩⟩

/-- The clasp is a tangle of a link with two components. -/
theorem exists_isCutTangle_clasp : ∃ L, IsCutTangle clasp L :=
  exists_isCutTangle_of_admits noCircles_clasp (admits_clasp 0 1)

section Coherence

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- The composite of the rules for the clasp, without the unit objects that end the lines. -/
theorem clasp_coherence {P A Q B : D} (c : A ⊗ Q ⟶ Q ⊗ A) (d : Q ⊗ A ⟶ A ⊗ Q)
    (e : P ⊗ A ⟶ 𝟙_ D) (e' : Q ⊗ B ⟶ 𝟙_ D) :
    ((P ◁ (λ_ _).inv ≫ (α_ P (𝟙_ D) _).inv) ≫
      (𝟙 (P ⊗ 𝟙_ D) ⊗ₘ
        ((A ◁ (Q ◁ (λ_ (B ⊗ 𝟙_ D)).inv ≫ (α_ Q (𝟙_ D) (B ⊗ 𝟙_ D)).inv) ≫ (α_ A _ _).inv) ≫
          (((A ◁ (ρ_ Q).hom ≫ c ≫ Q ◁ (ρ_ A).inv) ≫ Q ◁ (ρ_ A).hom ≫ d ≫ A ◁ (ρ_ Q).inv) ⊗ₘ
            𝟙 (B ⊗ 𝟙_ D)) ≫
          (α_ A _ _).hom ≫ A ◁ ((α_ Q (𝟙_ D) (B ⊗ 𝟙_ D)).hom ≫ Q ◁ (λ_ (B ⊗ 𝟙_ D)).hom))) ≫
      (α_ P (𝟙_ D) _).hom ≫ P ◁ (λ_ _).hom) ≫
    (P ◁ (A ◁ (λ_ (Q ⊗ B ⊗ 𝟙_ D)).inv ≫ (α_ A (𝟙_ D) (Q ⊗ B ⊗ 𝟙_ D)).inv) ≫ (α_ P _ _).inv) ≫
      ((P ◁ (ρ_ A).hom ≫ e) ⊗ₘ (Q ◁ (ρ_ B).hom ≫ e')) ≫ (λ_ (𝟙_ D)).hom =
    P ◁ A ◁ Q ◁ (ρ_ B).hom ≫ P ◁ ((α_ A Q B).inv ≫ (c ≫ d) ▷ B ≫ (α_ A Q B).hom) ≫
      (α_ P A (Q ⊗ B)).inv ≫ (e ⊗ₘ e') ≫ (λ_ (𝟙_ D)).hom := by
  monoidal

end Coherence

section Value

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

open TangleB.RibbonCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C]

/-- The value of the clasp by the rules. -/
theorem hasValue_clasp (θ : 𝟭 C ≅ 𝟭 C) (A B : C) : FramedHom.HasValue θ clasp
    [(A, false), (A, true), (B, false), (B, true)] [] (
      (Aᘁ : C) ◁ A ◁ (Bᘁ : C) ◁ (ρ_ B).hom ≫ (Aᘁ : C) ◁ ((α_ A (Bᘁ : C) B).inv ≫
        ((β_ A (Bᘁ : C)).hom ≫ (β_ (Bᘁ : C) A).hom) ▷ B ≫ (α_ A (Bᘁ : C) B).hom) ≫
      (α_ (Aᘁ : C) A ((Bᘁ : C) ⊗ B)).inv ≫ (ε_ A (Aᘁ : C) ⊗ₘ ε_ B (Bᘁ : C)) ≫
        (λ_ (𝟙_ C)).hom) := by
  have h₁ : FramedHom.HasValue θ (FramedHom.crossing true true false) [(A, true), (B, false)]
      [(B, false), (A, true)] _ := fun P hP => hP.2.1 true false A B
  have h₂ : FramedHom.HasValue θ (FramedHom.crossing true false true) [(B, false), (A, true)]
      [(A, true), (B, false)] _ := fun P hP => hP.2.1 false true B A
  have h₃ := ((FramedHom.hasValue_strands θ [(A, false)] rfl).tensor
    ((h₁.comp h₂).tensor (FramedHom.hasValue_strands θ [(B, true)] rfl)))
  have hcap : ∀ X : C, FramedHom.HasValue θ (FramedHom.cap true) [(X, false), (X, true)] [] _ :=
    fun X P hP => hP.2.2.2.2.2.1 X
  have h := h₃.comp ((hcap A).tensor (hcap B))
  exact (congrArg (FramedHom.HasValue θ (v := cutWord 2) (w := []) clasp
    [(A, false), (A, true), (B, false), (B, true)] [])
      (clasp_coherence (β_ A (Bᘁ : C)).hom (β_ (Bᘁ : C) A).hom (ε_ A (Aᘁ : C))
        (ε_ B (Bᘁ : C)))).mp h

omit [RigidCategory C] in
/-- The identifications of the colours with the double duals, in front of the value. -/
theorem dual_coherence {X A P Y B Q : C} (r : X ⟶ P) (s : Y ⟶ Q) {e : P ⊗ A ⟶ 𝟙_ C}
    {e' : Q ⊗ B ⟶ 𝟙_ C} {f : X ⊗ A ⟶ 𝟙_ C} {f' : Y ⊗ B ⟶ 𝟙_ C} (h : r ▷ A ≫ e = f)
    (h' : s ▷ B ≫ e' = f') :
    ((r ▷ A ⊗ₘ ((s ▷ B ⊗ₘ 𝟙 (𝟙_ C)) ≫ (α_ Q B (𝟙_ C)).hom)) ≫ (α_ P A _).hom) ≫
      P ◁ A ◁ Q ◁ (ρ_ B).hom ≫
        P ◁ ((α_ A Q B).inv ≫ ((β_ A Q).hom ≫ (β_ Q A).hom) ▷ B ≫ (α_ A Q B).hom) ≫
          (α_ P A (Q ⊗ B)).inv ≫ (e ⊗ₘ e') ≫ (λ_ (𝟙_ C)).hom =
      (X ⊗ A) ◁ (ρ_ (Y ⊗ B)).hom ≫ (α_ X A (Y ⊗ B)).hom ≫ X ◁ (α_ A Y B).inv ≫
        X ◁ (((β_ A Y).hom ≫ (β_ Y A).hom) ▷ B) ≫ X ◁ (α_ A Y B).hom ≫ (α_ X A (Y ⊗ B)).inv ≫
          (f ⊗ₘ f') ≫ (λ_ (𝟙_ C)).hom := by
  subst h h'
  have nat : (A ◁ s ≫ (β_ A Q).hom ≫ (β_ Q A).hom) = ((β_ A Y).hom ≫ (β_ Y A).hom) ≫ A ◁ s := by
    simp
  generalize (β_ A Y).hom ≫ (β_ Y A).hom = M at nat ⊢
  generalize (β_ A Q).hom ≫ (β_ Q A).hom = N at nat ⊢
  simp only [MonoidalCategory.tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ r ▷ (A ⊗ Y ⊗ B) ⊗≫ P ◁ (A ◁ s ≫ N) ▷ B ⊗≫ e ▷ (Q ⊗ B) ⊗≫ e' := by
        monoidal
    _ = 𝟙 _ ⊗≫ (r ▷ ((A ⊗ Y) ⊗ B) ≫ P ◁ (M ▷ B)) ⊗≫ ((P ⊗ A) ◁ (s ▷ B) ≫ e ▷ (Q ⊗ B)) ⊗≫
          e' := by
        rw [nat]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (M ▷ B) ⊗≫ r ▷ A ▷ (Y ⊗ B) ⊗≫
          ((P ⊗ A) ◁ (s ▷ B) ≫ e ▷ (Q ⊗ B)) ⊗≫ e' := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [whisker_exchange]; monoidal

/-- The morphism of a Hopf link at the colours `X` and `Y`: the evaluations of `X` and `Y`, the
dual of `X` linked with `Y` by a double braiding. -/
theorem cTangleMorphism_clasp [Preadditive C] [MonoidalPreadditive C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) {L : Knot.FramedLink (ℝ × ℝ × ℝ) 2} (h : IsCutTangle clasp L)
    (X : Fin 2 → C) :
    cTangleMorphism hθ h X = (X 0 ⊗ (ᘁ(X 0) : C)) ◁ (ρ_ (X 1 ⊗ (ᘁ(X 1) : C))).hom ≫
      TensorCat.coendPairingTangle (X 0) (X 1) := by
  have key : ∀ Y : C, (rightDualIso (X := (ᘁY : C)) (Y₁ := Y) inferInstance
      (RightRigidCategory.rightDual (ᘁY : C)).exact).hom ▷ (ᘁY : C) ≫
        ε_ (ᘁY : C) ((ᘁY : C)ᘁ : C) = ε_ (ᘁY : C) Y := by
    intro Y
    have := @rightAdjointMate_comp_evaluation C _ _ (ᘁY : C) (ᘁY : C)
      (RightRigidCategory.rightDual _) ⟨Y⟩ (𝟙 _)
    simpa [rightDualIso] using this
  refine (cTangleMorphism_eq_cval hθ h X).trans ?_
  refine (congrArg ((cutObjIso 2 X).hom ≫ ·)
    ((hasValue_clasp θ (ᘁ(X 0) : C) (ᘁ(X 1) : C)).eq_cval hθ h.1).symm).trans ?_
  exact dual_coherence _ _ (key (X 0)) (key (X 1))

variable [Preadditive C] [MonoidalPreadditive C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C}
  (hω : TensorCat.IsLeftCoendPairing F i ω) {L : Knot.FramedLink (ℝ × ℝ × ℝ) 2}
  (hf : IsCutTangle clasp L)

include hω in
/-- A Hopf link induces the Hopf pairing of the coend. -/
theorem isInducedMorphism_clasp :
    IsInducedMorphism hθ (𝟭 C) hω.1 hf (F ◁ (ρ_ F).hom ≫ ω) := by
  intro X
  rw [cTangleMorphism_clasp]
  have h : (i (X 0) ⊗ₘ (i (X 1) ⊗ₘ 𝟙 (𝟙_ C))) ≫ F ◁ (ρ_ F).hom ≫ ω =
      (X 0 ⊗ (ᘁ(X 0) : C)) ◁ (ρ_ (X 1 ⊗ (ᘁ(X 1) : C))).hom ≫
        TensorCat.coendPairingTangle (X 0) (X 1) := by
    rw [← hω.2]
    simp [MonoidalCategory.tensorHom_def]
  refine Eq.trans ?_ (h.trans (Category.comp_id _).symm)
  change (𝟙 _ ≫ (i (X 0) ⊗ₘ (𝟙 _ ≫ (i (X 1) ⊗ₘ 𝟙 (𝟙_ C))))) ≫ _ = _
  rw [Category.id_comp, Category.id_comp]
  rfl

/-- The number of a Hopf link at `Λ` is the Hopf pairing of `Λ` with itself. -/
theorem linkNumber_clasp (Λ : 𝟙_ C ⟶ F) :
    linkNumber hθ (𝟭 C) (isInducedMorphism_clasp hθ hω hf) Λ =
      (λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ Λ) ≫ ω := by
  apply (𝟭 C).map_injective
  rw [linkNumber, Functor.map_preimage]
  have e : ((λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ F).hom = Λ := by
    simp [unitors_inv_equal]
  have h : (λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ 𝟙 (𝟙_ C)))) ≫ F ◁ (ρ_ F).hom =
      (λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ Λ) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, e]
  have h' := congrArg (· ≫ ω) h
  simp only [Category.assoc] at h'
  refine (Category.id_comp _).trans ((congrArg (powPoint Λ 2 ≫ ·) (Category.comp_id _)).trans ?_)
  exact (Category.assoc _ _ _).trans h'

end Value

end FurtherTheory
