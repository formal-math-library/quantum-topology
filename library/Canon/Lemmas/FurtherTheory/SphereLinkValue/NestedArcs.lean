import Canon.Lemmas.FurtherTheory.SphereLinkValue.ClosingPlace
import Canon.Lemmas.FurtherTheory.SphereLinkValue.OpenedWord
import Canon.Lemmas.FurtherTheory.SphereLinkValue.PairAction

/-!
# Two pairs of ends of one component

When two pairs of ends lie on one component of the closed tangle, they are the ends of two nested
arcs. Closing the one or the other pair gives the same number, since the two ways to close nested
arcs agree on the points of the coend.

## Main definitions and results

* `FurtherTheory.unnest`: the ends of two nested arcs are brought beside each other.
* `FurtherTheory.exists_isCut_unnest`: two pairs of one component are such ends.
* `FurtherTheory.isExchangeable_cutNumber`: the number of a tangle takes the same value at two pairs
  of one component.
-/

universe v u

open Lyubashenko CategoryTheory MonoidalCategory TangleB Autonomous TangleB.RibbonCat

namespace FurtherTheory

/-! ### Invertible tangles -/

/-- The tangle has a right inverse. -/
def IsSplit {u v : List Bool} (f : FramedHom u v) : Prop :=
  ∃ g : FramedHom v u, FramedHom.stacking.comp f g = FramedHom.strands u

theorem isSplit_strands (w : List Bool) : IsSplit (FramedHom.strands w) :=
  ⟨_, FramedHom.stacking.strands_comp _⟩

theorem isSplit_crossing (p s t : Bool) : IsSplit (FramedHom.crossing p s t) :=
  ⟨_, FramedHom.stacking.crossing_inv p s t⟩

theorem IsSplit.comp {u v w : List Bool} {f : FramedHom u v} {g : FramedHom v w} (hf : IsSplit f)
    (hg : IsSplit g) : IsSplit (FramedHom.stacking.comp f g) := by
  obtain ⟨f', hf⟩ := hf
  obtain ⟨g', hg⟩ := hg
  refine ⟨FramedHom.stacking.comp g' f', ?_⟩
  rw [FramedHom.stacking.comp_assoc, ← FramedHom.stacking.comp_assoc g, hg,
    FramedHom.stacking.strands_comp, hf]

theorem IsSplit.tensor {u v w z : List Bool} {f : FramedHom u v} {g : FramedHom w z}
    (hf : IsSplit f) (hg : IsSplit g) : IsSplit (FramedHom.stacking.tensor f g) := by
  obtain ⟨f', hf⟩ := hf
  obtain ⟨g', hg⟩ := hg
  refine ⟨FramedHom.stacking.tensor f' g', ?_⟩
  rw [← FramedHom.stacking.tensor_comp, hf, hg, FramedHom.stacking.tensor_strands]

/-! ### Two nested arcs beside each other -/

/-- The second of three strands passes behind the other two. -/
noncomputable def turnBack : FramedHom [true, false, true] [true, false, true] :=
  FramedHom.stacking.comp (v := [false, true, true])
    (FramedHom.stacking.tensor (FramedHom.crossing true true false) (FramedHom.strands [true]))
    (pairPass true)

/-- The ends of two nested arcs, of which the outer one begins on the left, are brought beside each
other. -/
noncomputable def unnest : FramedHom (cutWord 2) (cutWord 2) :=
  FramedHom.stacking.tensor (u := [false]) (v := [false]) (FramedHom.strands [false]) turnBack

theorem isSplit_unnest : IsSplit unnest :=
  (isSplit_strands [false]).tensor (((isSplit_crossing true true false).tensor
    (isSplit_strands [true])).comp (v := [false, true, true])
      (((isSplit_strands [false]).tensor (isSplit_crossing true true true)).comp
        (v := [false, true, true]) ((isSplit_crossing true false true).tensor
          (isSplit_strands [true]))))

theorem admits_pairPass_cons {S : Type*} [Nonempty S] (s : Bool) (x y z : S) :
    (pairPass s).Admits [x, y, z] [z, x, y] :=
  (FramedHom.stacking.admits_comp_iff _ _).2 ⟨[x, z, y],
    (FramedHom.stacking.admits_tensor_iff _ _).2 ⟨[x], [y, z], [x], [z, y], rfl, rfl,
      (FramedHom.admits_strands_iff _).2 ⟨rfl, rfl⟩, admits_crossing.2 ⟨y, z, rfl, rfl⟩⟩,
    (FramedHom.stacking.admits_tensor_iff _ _).2 ⟨[x, z], [y], [z, x], [y], rfl, rfl,
      admits_crossing.2 ⟨x, z, rfl, rfl⟩, (FramedHom.admits_strands_iff _).2 ⟨rfl, rfl⟩⟩⟩

theorem admits_unnest {S : Type*} [Nonempty S] (x y z w : S) :
    unnest.Admits [x, y, z, w] [x, w, z, y] :=
  (FramedHom.stacking.admits_tensor_iff _ _).2 ⟨[x], [y, z, w], [x], [w, z, y], rfl, rfl,
    (FramedHom.admits_strands_iff _).2 ⟨rfl, rfl⟩,
    (FramedHom.stacking.admits_comp_iff _ _).2 ⟨[z, y, w],
      (FramedHom.stacking.admits_tensor_iff _ _).2 ⟨[y, z], [w], [z, y], [w], rfl, rfl,
        admits_crossing.2 ⟨y, z, rfl, rfl⟩, (FramedHom.admits_strands_iff _).2 ⟨rfl, rfl⟩⟩,
      admits_pairPass_cons true z y w⟩⟩

section Values

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]

theorem turnBack_coherence (Q R S : D) :
    ((Q ◁ (R ◁ (λ_ (S ⊗ 𝟙_ D)).inv ≫ (α_ R (𝟙_ D) (S ⊗ 𝟙_ D)).inv) ≫
          (α_ Q (R ⊗ 𝟙_ D) (S ⊗ 𝟙_ D)).inv) ≫
        ((Q ◁ (ρ_ R).hom ≫ (β_ Q R).hom ≫ R ◁ (ρ_ Q).inv) ⊗ₘ 𝟙 (S ⊗ 𝟙_ D)) ≫
          (α_ R (Q ⊗ 𝟙_ D) (S ⊗ 𝟙_ D)).hom ≫
            R ◁ ((α_ Q (𝟙_ D) (S ⊗ 𝟙_ D)).hom ≫ Q ◁ (λ_ (S ⊗ 𝟙_ D)).hom)) ≫
      (𝟙 (R ⊗ Q ⊗ S ⊗ 𝟙_ D) ⊗≫ (β_ (R ⊗ Q) S).hom ⊗≫ 𝟙 (S ⊗ R ⊗ Q ⊗ 𝟙_ D)) =
    𝟙 (Q ⊗ R ⊗ S ⊗ 𝟙_ D) ⊗≫ ((β_ Q R).hom ▷ S ≫ (β_ (R ⊗ Q) S).hom) ⊗≫
      𝟙 (S ⊗ R ⊗ Q ⊗ 𝟙_ D) := by
  generalize (β_ Q R).hom = c
  generalize (β_ (R ⊗ Q) S).hom = d
  monoidal

omit [BraidedCategory D] in
theorem unnest_coherence (P : D) {V W : D} (φ : V ⟶ W) :
    (P ◁ (λ_ V).inv ≫ (α_ P (𝟙_ D) V).inv) ≫ (𝟙 (P ⊗ 𝟙_ D) ⊗ₘ φ) ≫
      (α_ P (𝟙_ D) W).hom ≫ P ◁ (λ_ W).hom = P ◁ φ := by
  monoidal

variable {F : D}

/-- The ends of two nested arcs, brought beside each other and to the coend. -/
theorem unnest_legs_coherence {P Q R S : D} (j : P ⊗ S ⟶ F) (j' : R ⊗ Q ⟶ F) :
    P ◁ (𝟙 (Q ⊗ R ⊗ S ⊗ 𝟙_ D) ⊗≫ ((β_ Q R).hom ▷ S ≫ (β_ (R ⊗ Q) S).hom) ⊗≫
        𝟙 (S ⊗ R ⊗ Q ⊗ 𝟙_ D)) ≫
      (α_ P S _).inv ≫ (j ⊗ₘ ((α_ R Q _).inv ≫ (j' ⊗ₘ 𝟙 (𝟙_ D)))) =
    𝟙 (P ⊗ Q ⊗ R ⊗ S ⊗ 𝟙_ D) ⊗≫ crossedLegs j j' ⊗≫ 𝟙 (F ⊗ F ⊗ 𝟙_ D) := by
  rw [crossedLegs]
  generalize (β_ Q R).hom ▷ S ≫ (β_ (R ⊗ Q) S).hom = c
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- Two nested arcs after a morphism at the upward ends. -/
theorem crossedLegs_whiskerRight {P A X : D} (l : P ⟶ X) (j : X ⊗ A ⟶ F) :
    crossedLegs (l ▷ A ≫ j) (l ▷ A ≫ j) =
      l ▷ (A ⊗ (P ⊗ A)) ≫ X ◁ A ◁ l ▷ A ≫ crossedLegs j j := by
  have h := comp_crossedLegs l (𝟙 A) l (𝟙 A) j j
  simp only [tensorHom_id] at h
  rw [← h, MonoidalCategory.tensorHom_def, id_tensorHom, Category.assoc]

/-- The first pair is closed. -/
theorem closeFirst_coherence {P A X : D} (η : 𝟙_ D ⟶ P ⊗ A) (l : P ⟶ X) (j : X ⊗ A ⟶ F)
    {h : F ⟶ F ⊗ F}
    (e : j ≫ h = 𝟙 _ ⊗≫ (η ≫ l ▷ A) ▷ (X ⊗ A) ⊗≫ crossedLegs j j) :
    ((λ_ (P ⊗ A ⊗ 𝟙_ D)).inv ≫ ((η ≫ P ◁ (ρ_ A).inv) ⊗ₘ 𝟙 (P ⊗ A ⊗ 𝟙_ D)) ≫
        (α_ P (A ⊗ 𝟙_ D) _).hom ≫ P ◁ ((α_ A (𝟙_ D) _).hom ≫ A ◁ (λ_ _).hom)) ≫
      (𝟙 (P ⊗ A ⊗ P ⊗ A ⊗ 𝟙_ D) ⊗≫ crossedLegs (l ▷ A ≫ j) (l ▷ A ≫ j) ⊗≫ 𝟙 (F ⊗ F ⊗ 𝟙_ D)) =
    ((α_ P A _).inv ≫ ((l ▷ A ≫ j) ⊗ₘ 𝟙 (𝟙_ D))) ≫ (ρ_ F).hom ≫ h ≫ F ◁ (ρ_ F).inv := by
  rw [crossedLegs_whiskerRight]
  simp only [tensorHom_id]
  calc _ = 𝟙 _ ⊗≫ (η ▷ (P ⊗ A) ≫ (P ⊗ A) ◁ (l ▷ A)) ⊗≫ l ▷ (A ⊗ (X ⊗ A)) ⊗≫
          crossedLegs j j ⊗≫ 𝟙 _ := by
        have h : l ▷ (A ⊗ (P ⊗ A)) ≫ X ◁ A ◁ l ▷ A = P ◁ A ◁ l ▷ A ≫ l ▷ (A ⊗ (X ⊗ A)) :=
          (whisker_exchange _ _).symm
        rw [reassoc_of% h]
        generalize crossedLegs j j = k
        monoidal
    _ = 𝟙 _ ⊗≫ l ▷ A ⊗≫ (𝟙 (X ⊗ A) ⊗≫ (η ≫ l ▷ A) ▷ (X ⊗ A) ⊗≫ crossedLegs j j) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        generalize crossedLegs j j = k
        monoidal
    _ = _ := by
        rw [← e]
        monoidal

/-- The second pair is closed. -/
theorem closeSecond_coherence {P A X : D} (η : 𝟙_ D ⟶ P ⊗ A) (l : P ⟶ X) (j : X ⊗ A ⟶ F)
    {h : F ⟶ F ⊗ F}
    (e : j ≫ h = 𝟙 _ ⊗≫ (X ⊗ A) ◁ (η ≫ l ▷ A) ⊗≫ crossedLegs j j) :
    ((P ◁ (A ◁ (λ_ (𝟙_ D)).inv ≫ (α_ A (𝟙_ D) (𝟙_ D)).inv) ≫ (α_ P (A ⊗ 𝟙_ D) (𝟙_ D)).inv) ≫
        (𝟙 (P ⊗ A ⊗ 𝟙_ D) ⊗ₘ (η ≫ P ◁ (ρ_ A).inv)) ≫
        (α_ P (A ⊗ 𝟙_ D) _).hom ≫ P ◁ ((α_ A (𝟙_ D) _).hom ≫ A ◁ (λ_ _).hom)) ≫
      (𝟙 (P ⊗ A ⊗ P ⊗ A ⊗ 𝟙_ D) ⊗≫ crossedLegs (l ▷ A ≫ j) (l ▷ A ≫ j) ⊗≫ 𝟙 (F ⊗ F ⊗ 𝟙_ D)) =
    ((α_ P A _).inv ≫ ((l ▷ A ≫ j) ⊗ₘ 𝟙 (𝟙_ D))) ≫ (ρ_ F).hom ≫ h ≫ F ◁ (ρ_ F).inv := by
  rw [crossedLegs_whiskerRight]
  simp only [tensorHom_id, id_tensorHom]
  calc _ = 𝟙 _ ⊗≫ ((P ⊗ A) ◁ η ≫ l ▷ A ▷ (P ⊗ A)) ⊗≫ X ◁ A ◁ l ▷ A ⊗≫
          crossedLegs j j ⊗≫ 𝟙 _ := by
        generalize crossedLegs j j = k
        monoidal
    _ = 𝟙 _ ⊗≫ l ▷ A ⊗≫ (𝟙 (X ⊗ A) ⊗≫ (X ⊗ A) ◁ (η ≫ l ▷ A) ⊗≫ crossedLegs j j) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        generalize crossedLegs j j = k
        monoidal
    _ = _ := by
        rw [← e]
        monoidal

end Values

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]

/-- The value of three strands of which the second passes behind the other two. -/
theorem hasValue_turnBack (θ : 𝟭 C ≅ 𝟭 C) (A B B' : C) :
    FramedHom.HasValue θ turnBack [(B, true), (B', false), (A, true)]
      [(A, true), (B', false), (B, true)]
      (𝟙 (B ⊗ (B'ᘁ : C) ⊗ A ⊗ 𝟙_ C) ⊗≫
        ((β_ B (B'ᘁ : C)).hom ▷ A ≫ (β_ ((B'ᘁ : C) ⊗ B) A).hom) ⊗≫
          𝟙 (A ⊗ (B'ᘁ : C) ⊗ B ⊗ 𝟙_ C)) := by
  have h₁ : FramedHom.HasValue θ (FramedHom.crossing true true false) [(B, true), (B', false)]
      [(B', false), (B, true)] _ := fun P hP => hP.2.1 true false B B'
  have h := (h₁.tensor (FramedHom.hasValue_strands θ [(A, true)] rfl)).comp
    (hasValue_pairPass θ B' B A true)
  exact (congrArg (FramedHom.HasValue θ turnBack [(B, true), (B', false), (A, true)]
      [(A, true), (B', false), (B, true)]) (turnBack_coherence B (B'ᘁ : C) A)).mp h

/-- The value of the tangle that brings two nested arcs beside each other. -/
theorem hasValue_unnest (θ : 𝟭 C ≅ 𝟭 C) (A B B' A' : C) :
    FramedHom.HasValue θ unnest [(A, false), (B, true), (B', false), (A', true)]
      [(A, false), (A', true), (B', false), (B, true)]
      ((Aᘁ : C) ◁ (𝟙 (B ⊗ (B'ᘁ : C) ⊗ A' ⊗ 𝟙_ C) ⊗≫
        ((β_ B (B'ᘁ : C)).hom ▷ A' ≫ (β_ ((B'ᘁ : C) ⊗ B) A').hom) ⊗≫
          𝟙 (A' ⊗ (B'ᘁ : C) ⊗ B ⊗ 𝟙_ C))) := by
  have h := (FramedHom.hasValue_strands θ [(A, false)] rfl).tensor (hasValue_turnBack θ A' B B')
  exact (congrArg (FramedHom.HasValue θ unnest [(A, false), (B, true), (B', false), (A', true)]
      [(A, false), (A', true), (B', false), (B, true)]) (unnest_coherence (Aᘁ : C) _)).mp h

/-- The first of the pairs of two nested arcs is closed. -/
noncomputable def closeFirst : FramedHom (cutWord 1) (cutWord 2) :=
  FramedHom.stacking.comp (v := cutWord 2) (FramedHom.stacking.tensor (u := [])
    (FramedHom.cup false) (FramedHom.strands [false, true])) unnest

/-- The second of the pairs of two nested arcs is closed. -/
noncomputable def closeSecond : FramedHom (cutWord 1) (cutWord 2) :=
  FramedHom.stacking.comp (v := cutWord 2) (FramedHom.stacking.tensor (w := [])
    (FramedHom.strands [false, true]) (FramedHom.cup false)) unnest

variable {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- The two ways to close two nested arcs act on the coend by morphisms that agree on points. -/
theorem exists_carries_close (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F) :
    ∃ h₁ h₂ : F ⟶ F ⊗ F,
      Carries θ i closeFirst ((ρ_ F).hom ≫ h₁ ≫ F ◁ (ρ_ F).inv : F ⊗ 𝟙_ C ⟶ F ⊗ F ⊗ 𝟙_ C) ∧
      Carries θ i closeSecond ((ρ_ F).hom ≫ h₂ ≫ F ◁ (ρ_ F).inv : F ⊗ 𝟙_ C ⟶ F ⊗ F ⊗ 𝟙_ C) ∧
      Λ ≫ h₁ = Λ ≫ h₂ := by
  obtain ⟨h₂, h₁, e₂, e₁, e⟩ := exists_closings θ hF Λ
  have hcup : ∀ A : C, FramedHom.HasValue θ (FramedHom.cup false) [] [(A, false), (A, true)]
      ((TensorCat.twistedPairing θ A).coevaluation' ≫ (Aᘁ : C) ◁ (ρ_ A).inv) :=
    fun A P hP => hP.2.2.2.2.1 A
  refine ⟨h₁, h₂, fun X => ?_, fun X => ?_, e.symm⟩
  · let A : C := (ᘁ(X 0) : C)
    have h := ((hcup A).tensor (FramedHom.hasValue_strands θ [(A, false), (A, true)] rfl)).comp
      (hasValue_unnest θ A A A A)
    refine ⟨![X 0, X 0], _, h, ?_⟩
    rw [lineLegs_succ, lineLegs_succ, lineLegs_succ, lineLegs_zero, lineLegs_zero]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (unnest_legs_coherence (endLeg i (X 0)) (endLeg i (X 0)))).trans ?_
    exact closeFirst_coherence (TensorCat.twistedPairing θ A).coevaluation'
      (leftDualIso (X 0)).inv (i (X 0)) (e₁ (X 0))
  · let A : C := (ᘁ(X 0) : C)
    have h := ((FramedHom.hasValue_strands θ [(A, false), (A, true)] rfl).tensor (hcup A)).comp
      (hasValue_unnest θ A A A A)
    refine ⟨![X 0, X 0], _, h, ?_⟩
    rw [lineLegs_succ, lineLegs_succ, lineLegs_succ, lineLegs_zero, lineLegs_zero]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (unnest_legs_coherence (endLeg i (X 0)) (endLeg i (X 0)))).trans ?_
    exact closeSecond_coherence (TensorCat.twistedPairing θ A).coevaluation'
      (leftDualIso (X 0)).inv (i (X 0)) (e₂ (X 0))

theorem closeAt_zero_comp_unnest (m : ℕ) :
    FramedHom.stacking.comp (closeAt 0 (m + 1)) (FramedHom.stacking.tensor unnest
      (FramedHom.strands (cutWord m)) : FramedHom (cutWord (m + 2)) (cutWord (m + 2))) =
        (FramedHom.stacking.tensor closeFirst (FramedHom.strands (cutWord m)) :
          FramedHom (cutWord (m + 1)) (cutWord (m + 2))) := by
  have h₁ : closeAt 0 (m + 1) = FramedHom.stacking.tensor (u := [false, true])
      (FramedHom.stacking.tensor (u := []) (FramedHom.cup false)
        (FramedHom.strands [false, true])) (FramedHom.strands (cutWord m)) :=
    ((eq_of_heq (FramedHom.stacking.tensor_assoc (u := []) (FramedHom.cup false)
      (FramedHom.strands [false, true]) (FramedHom.strands (cutWord m)))).trans
        (congrArg (FramedHom.stacking.tensor (u := []) (FramedHom.cup false))
          (FramedHom.stacking.tensor_strands [false, true] (cutWord m)))).symm
  refine (congrArg (FramedHom.stacking.comp · _) h₁).trans
    ((FramedHom.stacking.tensor_comp (u := [false, true]) _ unnest
      (FramedHom.strands (cutWord m)) (FramedHom.strands (cutWord m))).symm.trans ?_)
  rw [FramedHom.stacking.strands_comp]
  rfl

theorem closeAt_one_comp_unnest (m : ℕ) :
    FramedHom.stacking.comp (closeAt 1 (m + 1)) (FramedHom.stacking.tensor unnest
      (FramedHom.strands (cutWord m)) : FramedHom (cutWord (m + 2)) (cutWord (m + 2))) =
        (FramedHom.stacking.tensor closeSecond (FramedHom.strands (cutWord m)) :
          FramedHom (cutWord (m + 1)) (cutWord (m + 2))) := by
  have h₁ : closeAt 1 (m + 1) = FramedHom.stacking.tensor (u := [false, true])
      (FramedHom.stacking.tensor (w := []) (FramedHom.strands [false, true])
        (FramedHom.cup false)) (FramedHom.strands (cutWord m)) :=
    (eq_of_heq (FramedHom.stacking.tensor_assoc (w := []) (FramedHom.strands [false, true])
      (FramedHom.cup false) (FramedHom.strands (cutWord m)))).symm
  refine (congrArg (FramedHom.stacking.comp · _) h₁).trans
    ((FramedHom.stacking.tensor_comp (u := [false, true]) _ unnest
      (FramedHom.strands (cutWord m)) (FramedHom.strands (cutWord m))).symm.trans ?_)
  rw [FramedHom.stacking.strands_comp]
  rfl

/-- When the pair `i` is closed, the ends of the pair `j` are joined to each other or to the ends of
the pair `i`. -/
theorem opposite_of_follows {m : ℕ} {T : FramedHom (cutWord m) []} {o : ℕ × Bool → ℕ × Bool}
    (ho : ∀ e, e.1 < m → (o e).1 < m ∧ (o e).2 = !e.2 ∧ o (o e) = e)
    (hA : ∀ c : ℕ → Bool → Bool, T.Admits (pairColours m c) ([] : List Bool) ↔
      ∀ e : ℕ × Bool, e.1 < m → c (o e).1 (o e).2 = c e.1 e.2) {i j : ℕ} (hj : j < m)
    (hij : j ≠ i) (h : Follows T i j) : o (j, false) = (j, true) ∨ o (j, false) = (i, true) := by
  classical
  by_contra hne
  rw [not_or] at hne
  have h₂ := (ho (j, false) hj).2
  have := h (fun k b => decide ((k, b) = (j, false) ∨ (k, b) = o (j, false))) ((hA _).2 ?_) ?_
  · rw [eq_comm, decide_eq_true (Or.inl rfl), decide_eq_true_iff] at this
    exact hne.1 (this.resolve_left fun h => Bool.noConfusion (congrArg Prod.snd h)).symm
  · intro e he
    have h₁ := (ho e he).2.2
    simp only [Prod.mk.eta, decide_eq_decide]
    constructor
    · rintro (h | h)
      · exact Or.inr (by rw [← h, h₁])
      · exact Or.inl (by rw [← h₁, h, h₂.2])
    · rintro (rfl | h)
      · exact Or.inr rfl
      · exact Or.inl (by rw [h, h₂.2])
  · rw [decide_eq_decide]
    constructor
    · rintro (h | h)
      · exact absurd (congrArg Prod.fst h).symm hij
      · exact absurd ((congrArg Prod.snd h).trans h₂.1) (by simp)
    · rintro (h | h)
      · exact absurd (congrArg Prod.snd h) (by simp)
      · exact absurd h.symm hne.2

/-- **Two pairs of one component are nested arcs** after which every pair is joined. -/
theorem exists_isCut_unnest {m : ℕ} {T : FramedHom (cutWord (m + 2)) []}
    (h₀ : IsCut (FramedHom.stacking.comp (closeAt 0 (m + 1)) T))
    (h₁ : IsCut (FramedHom.stacking.comp (closeAt 1 (m + 1)) T)) :
    ∃ T' : FramedHom (cutWord (m + 2)) [], IsCut T' ∧
      FramedHom.stacking.comp (FramedHom.stacking.tensor unnest (FramedHom.strands (cutWord m)) :
        FramedHom (cutWord (m + 2)) (cutWord (m + 2))) T' = T := by
  have hc : T.NoCircles := (FramedHom.stacking.noCircles_comp h₀.1).2
  obtain ⟨o, ho, hA⟩ := exists_opposite T
  rw [isCut_iff] at h₀ h₁
  have hl₀ := (noCircles_closeAt_comp_iff hc (by omega)).1 h₀.1
  have hl₁ := (noCircles_closeAt_comp_iff hc (by omega)).1 h₁.1
  rw [isLoop_iff ho (hA (S := Bool)) (by omega)] at hl₀ hl₁
  have ho₁ : o (1, false) = (0, true) := by
    have := (isLoop_closeAt_comp_iff (by omega)).1 (h₀.2 0 (by omega))
    exact (opposite_of_follows ho (hA (S := Bool)) (by simp) (by simp) this).resolve_left hl₁
  have ho₀ : o (0, false) = (1, true) := by
    have := (isLoop_closeAt_comp_iff (by omega)).1 (h₁.2 0 (by omega))
    exact (opposite_of_follows ho (hA (S := Bool)) (by simp) (by simp) this).resolve_left hl₀
  have hoj : ∀ j < m, o (j + 2, false) = (j + 2, true) := by
    intro j hj
    have := (isLoop_closeAt_comp_iff (by omega)).1 (h₀.2 (j + 1) (by omega))
    refine (opposite_of_follows ho (hA (S := Bool)) (by simpa using hj) (by simp)
      this).resolve_right fun h => ?_
    have h₂ := (ho (j + 2, false) (by simpa using hj)).2.2
    have h₃ := (ho (1, false) (by simp)).2.2
    rw [show o (j + 2, false) = (0, true) from h] at h₂
    rw [ho₁, h₂] at h₃
    simp at h₃
  obtain ⟨g, hg⟩ := isSplit_unnest.tensor (isSplit_strands (cutWord m))
  have e : FramedHom.stacking.comp (FramedHom.stacking.tensor unnest
      (FramedHom.strands (cutWord m)) : FramedHom (cutWord (m + 2)) (cutWord (m + 2)))
        (FramedHom.stacking.comp (v := cutWord (m + 2)) g T) = T :=
    (FramedHom.stacking.comp_assoc _ _ _).symm.trans
      ((congrArg (FramedHom.stacking.comp · T) hg).trans (FramedHom.stacking.strands_comp T))
  refine ⟨FramedHom.stacking.comp (v := cutWord (m + 2)) g T, isCut_iff.2
    ⟨(FramedHom.stacking.noCircles_comp (e ▸ hc)).2, fun j hj c h => ?_⟩, e⟩
  have h' : T.Admits (pairColours (m + 2) fun k b => match k, b with
      | 0, true => c 1 true
      | 1, true => c 0 true
      | k, b => c k b) ([] : List Bool) := by
    rw [← e]
    exact (FramedHom.stacking.admits_comp_iff _ _).2 ⟨_,
      (FramedHom.stacking.admits_tensor_iff unnest (FramedHom.strands (cutWord m))).2
        ⟨[c 0 false, c 1 true, c 1 false, c 0 true], pairColours m fun j => c (j + 2),
          [c 0 false, c 0 true, c 1 false, c 1 true], pairColours m fun j => c (j + 2), rfl, rfl,
          admits_unnest _ _ _ _, (FramedHom.admits_strands_iff _).2 ⟨rfl, length_pairColours _ _⟩⟩,
      h⟩
  rw [hA] at h'
  rcases j with _ | _ | j
  · have := h' (0, false) (by simp)
    rw [ho₀] at this
    exact this.symm
  · have := h' (1, false) (by simp)
    rw [ho₁] at this
    exact this.symm
  · have := h' (j + 2, false) hj
    rw [hoj j (by omega)] at this
    exact this.symm

omit [RigidCategory C] [BraidedCategory C] in
/-- A point that is split in two. -/
theorem point_split_coherence (Λ : 𝟙_ C ⟶ F) {W : C} (p : 𝟙_ C ⟶ W) (h : F ⟶ F ⊗ F) :
    ((λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ p)) ≫ (𝟙 (F ⊗ W) ⊗≫ ((ρ_ F).hom ≫ h ≫ F ◁ (ρ_ F).inv) ▷ W ⊗≫
      𝟙 (F ⊗ F ⊗ W)) = 𝟙 _ ⊗≫ p ⊗≫ (Λ ≫ h) ▷ W ⊗≫ 𝟙 (F ⊗ F ⊗ W) := by
  rw [MonoidalCategory.tensorHom_def']
  monoidal

variable [Preadditive C] [MonoidalPreadditive C] (hθ : TensorCat.IsRibbon θ)

/-- **The number of a tangle** takes the same value at two pairs of one component. -/
theorem isExchangeable_cutNumber (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F) :
    IsExchangeable (cutNumber hθ i Λ) := by
  intro m a b T ha hb hca hcb
  refine eq_of_isCut_closeAt (N := cutNumber hθ i Λ) ?_ ?_ T ha hb hca hcb
  · intro k m f hk hf
    obtain ⟨G, hG, e⟩ := exists_carries_swapAt θ i Λ hk
    obtain ⟨Φ, hΦ, -⟩ := hf.existsUnique hθ hF
    rw [cutNumber_comp hθ hF hG hf (hf.swap hk) Λ hΦ, cutNumber_eq hθ hF hf Λ hΦ,
      ← Category.assoc, e]
  · intro m T h₀ h₁
    obtain ⟨T', hT', eT⟩ := exists_isCut_unnest h₀ h₁
    obtain ⟨g₁, g₂, c₁, c₂, e⟩ := exists_carries_close (θ := θ) hF Λ
    obtain ⟨Φ, hΦ, -⟩ := hT'.existsUnique hθ hF
    obtain ⟨p, hp⟩ : ∃ p : FramedHom (cutWord (m + 1)) (cutWord (m + 2)), p =
      FramedHom.stacking.tensor closeFirst (FramedHom.strands (cutWord m)) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : FramedHom (cutWord (m + 1)) (cutWord (m + 2)), q =
      FramedHom.stacking.tensor closeSecond (FramedHom.strands (cutWord m)) := ⟨_, rfl⟩
    have e₁ : FramedHom.stacking.comp (closeAt 0 (m + 1)) T = FramedHom.stacking.comp p T' :=
      (congrArg (FramedHom.stacking.comp (closeAt 0 (m + 1))) eT.symm).trans
        ((FramedHom.stacking.comp_assoc _ _ _).symm.trans
          (congrArg (FramedHom.stacking.comp · T') ((closeAt_zero_comp_unnest m).trans hp.symm)))
    have e₂ : FramedHom.stacking.comp (closeAt 1 (m + 1)) T = FramedHom.stacking.comp q T' :=
      (congrArg (FramedHom.stacking.comp (closeAt 1 (m + 1))) eT.symm).trans
        ((FramedHom.stacking.comp_assoc _ _ _).symm.trans
          (congrArg (FramedHom.stacking.comp · T') ((closeAt_one_comp_unnest m).trans hq.symm)))
    rw [e₁] at h₀ ⊢
    rw [e₂] at h₁ ⊢
    rw [cutNumber_comp hθ hF (hp ▸ c₁.split m) hT' h₀ Λ hΦ,
      cutNumber_comp hθ hF (hq ▸ c₂.split m) hT' h₁ Λ hΦ]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ) ?_).trans (Category.assoc _ _ _))
    exact (point_split_coherence Λ (powPoint Λ m) g₁).trans ((congrArg (fun h => 𝟙 _ ⊗≫
      powPoint Λ m ⊗≫ h ▷ BraidRep.tensorPow F m ⊗≫ 𝟙 (F ⊗ F ⊗ BraidRep.tensorPow F m)) e).trans
        (point_split_coherence Λ (powPoint Λ m) g₂).symm)

end FurtherTheory
