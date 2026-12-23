import Canon.Lemmas.FurtherTheory.SphereLinkValue.NestedArcs
import Canon.Lemmas.FurtherTheory.SphereLinkValue.TurnedValues

/-!
# Turning a pair of ends

The two strands of a pair change places in such a way that a cup below them becomes the cup of the
other direction.

## Main definitions and results

* `FurtherTheory.pairTurn`: the tangle.
* `FurtherTheory.cup_comp_pairTurn`: a cup below it.
* `FurtherTheory.hasValue_pairTurn`: its value in a ribbon category.
-/

universe v u

open Lyubashenko CategoryTheory MonoidalCategory TangleB Autonomous TangleB.RibbonCat

namespace FurtherTheory

/-- The two strands of a pair `↑↓` change places in such a way that a cup below them becomes the
other cup. -/
noncomputable def pairTurn : FramedHom [false, true] [true, false] :=
  FramedHom.stacking.comp (v := [false, true, true, false])
    (FramedHom.stacking.tensor (w := []) (FramedHom.strands [false, true]) (FramedHom.cup true))
    (FramedHom.stacking.comp (v := [true, false, true, false])
      (FramedHom.stacking.tensor (pairPass true) (FramedHom.strands [false]))
      (FramedHom.stacking.tensor (z := []) (FramedHom.strands [true, false])
        (FramedHom.cap false)))

/-- Two tangles without lower ends side by side, one above the other. -/
theorem comp_strands_tensor_eq (k : FramedHom [] [false, true]) (l : FramedHom [] [true, false]) :
    FramedHom.stacking.comp (u := []) (v := [false, true]) (w := [false, true, true, false]) k
        (FramedHom.stacking.tensor (w := []) (FramedHom.strands [false, true]) l) =
      FramedHom.stacking.comp (u := []) (v := [true, false]) (w := [false, true, true, false]) l
        (FramedHom.stacking.tensor (u := []) k (FramedHom.strands [true, false])) := by
  have h := FramedHom.stacking.tensor_comp (u := []) (x := []) k (FramedHom.strands [false, true])
    (FramedHom.strands []) l
  have h' := FramedHom.stacking.tensor_comp (u := []) (x := []) (FramedHom.strands []) k l
    (FramedHom.strands [true, false])
  rw [FramedHom.stacking.strands_comp, FramedHom.stacking.comp_strands] at h h'
  rw [FramedHom.stacking.strands_nil_tensor] at h'
  refine Eq.trans ?_ (h.symm.trans h')
  exact congrArg (FramedHom.stacking.comp (v := [false, true]) · _)
    (eq_of_heq (FramedHom.stacking.tensor_strands_nil k)).symm

/-- A cup below a pair that is turned. -/
theorem cup_comp_pairTurn : FramedHom.stacking.comp (u := []) (v := [false, true])
    (FramedHom.cup false) pairTurn = FramedHom.cup true := by
  have h₁ := comp_strands_tensor_eq (FramedHom.cup false) (FramedHom.cup true)
  have h₂ : FramedHom.stacking.tensor (u := []) (v := [false, true]) (FramedHom.cup false)
      (FramedHom.strands [true, false]) = FramedHom.stacking.tensor (u := [true])
        (v := [false, true, true]) (FramedHom.stacking.tensor (u := []) (FramedHom.cup false)
          (FramedHom.strands [true])) (FramedHom.strands [false]) :=
    ((eq_of_heq (FramedHom.stacking.tensor_assoc (u := []) (FramedHom.cup false)
      (FramedHom.strands [true]) (FramedHom.strands [false]))).trans
        (congrArg (FramedHom.stacking.tensor (u := []) (FramedHom.cup false))
          (FramedHom.stacking.tensor_strands [true] [false]))).symm
  have h₃ := FramedHom.stacking.tensor_comp (u := [true]) (v := [false, true, true])
    (FramedHom.stacking.tensor (u := []) (FramedHom.cup false) (FramedHom.strands [true]))
    (pairPass true) (FramedHom.strands [false]) (FramedHom.strands [false])
  rw [FramedHom.stacking.strands_comp, cup_comp_pairPass] at h₃
  have h₄ : FramedHom.stacking.tensor (u := [true]) (v := [true, false, true])
      (FramedHom.stacking.tensor (w := []) (FramedHom.strands [true]) (FramedHom.cup false))
        (FramedHom.strands [false]) = FramedHom.stacking.tensor (FramedHom.strands [true])
          (FramedHom.stacking.tensor (u := []) (FramedHom.cup false) (FramedHom.strands [false])) :=
    eq_of_heq (FramedHom.stacking.tensor_assoc (w := []) (FramedHom.strands [true])
      (FramedHom.cup false) (FramedHom.strands [false]))
  have h₅ : FramedHom.stacking.tensor (z := []) (FramedHom.strands [true, false])
      (FramedHom.cap false) = FramedHom.stacking.tensor (FramedHom.strands [true])
        (FramedHom.stacking.tensor (z := []) (FramedHom.strands [false]) (FramedHom.cap false)) :=
    (congrArg (fun k => FramedHom.stacking.tensor (z := []) k (FramedHom.cap false))
      (FramedHom.stacking.tensor_strands [true] [false])).symm.trans
        (eq_of_heq (FramedHom.stacking.tensor_assoc (y := []) (FramedHom.strands [true])
          (FramedHom.strands [false]) (FramedHom.cap false)))
  have h₆ := FramedHom.stacking.tensor_comp (FramedHom.strands [true]) (FramedHom.strands [true])
    (FramedHom.stacking.tensor (u := []) (v := [false, true]) (FramedHom.cup false)
      (FramedHom.strands [false]))
    (FramedHom.stacking.tensor (w := [true, false]) (z := []) (FramedHom.strands [false])
      (FramedHom.cap false))
  have h₇ := FramedHom.stacking.zig false
  have h₈ : FramedHom.stacking.comp (u := [true, false]) (v := [true, false, true, false])
      (FramedHom.stacking.comp (v := [false, true, true, false])
        (FramedHom.stacking.tensor (u := []) (FramedHom.cup false)
          (FramedHom.strands [true, false]))
        (FramedHom.stacking.tensor (pairPass true) (FramedHom.strands [false])))
      (FramedHom.stacking.tensor (z := []) (FramedHom.strands [true, false])
        (FramedHom.cap false)) = FramedHom.strands [true, false] := by
    refine (congrArg₂ (FramedHom.stacking.comp (u := [true, false])
      (v := [true, false, true, false])) ((congrArg (FramedHom.stacking.comp · _) h₂).trans
        (h₃.symm.trans h₄)) h₅).trans (h₆.symm.trans ?_)
    rw [FramedHom.stacking.strands_comp]
    exact (congrArg (FramedHom.stacking.tensor (FramedHom.strands [true])) h₇).trans
      (FramedHom.stacking.tensor_strands [true] [false])
  refine (FramedHom.stacking.comp_assoc _ _ _).symm.trans ((congrArg
    (FramedHom.stacking.comp · _) h₁).trans ((FramedHom.stacking.comp_assoc _ _ _).trans ?_))
  refine (congrArg (FramedHom.stacking.comp (u := []) (v := [true, false]) (FramedHom.cup true))
    ((FramedHom.stacking.comp_assoc _ _ _).symm.trans h₈)).trans ?_
  exact FramedHom.stacking.comp_strands (v := [true, false]) (FramedHom.cup true)

theorem noCircles_pairTurn : pairTurn.NoCircles := by
  have h : (FramedHom.stacking.comp (u := []) (v := [false, true]) (FramedHom.cup false)
      pairTurn).NoCircles := by
    rw [cup_comp_pairTurn]
    exact ⟨_, FramedTangleB.cup true, FramedHom.isClassOf_mk _ _⟩
  exact (FramedHom.stacking.noCircles_comp h).2

theorem admits_pairTurn {S : Type*} [Nonempty S] (x y : S) : pairTurn.Admits [x, y] [y, x] := by
  refine (FramedHom.stacking.admits_comp_iff _ _).2 ⟨[x, y, y, y],
    (FramedHom.stacking.admits_tensor_iff _ _).2 ⟨[x, y], [], [x, y], [y, y], rfl, rfl,
      (FramedHom.admits_strands_iff _).2 ⟨rfl, rfl⟩,
      (admits_genClass_iff (.cup true)).2 ⟨y, rfl, rfl⟩⟩,
    (FramedHom.stacking.admits_comp_iff _ _).2 ⟨[y, x, y, y],
      (FramedHom.stacking.admits_tensor_iff _ _).2 ⟨[x, y, y], [y], [y, x, y], [y], rfl, rfl,
        admits_pairPass_cons true x y y, (FramedHom.admits_strands_iff _).2 ⟨rfl, rfl⟩⟩,
      (FramedHom.stacking.admits_tensor_iff _ _).2 ⟨[y, x], [y, y], [y, x], [], rfl, rfl,
        (FramedHom.admits_strands_iff _).2 ⟨rfl, rfl⟩,
        (admits_genClass_iff (.cap false)).2 ⟨y, rfl, rfl⟩⟩⟩⟩

theorem isDet_pairTurn : IsDet pairTurn := by
  have key : ∀ {α β : List Bool}, pairTurn.Admits α β → ∃ x y, α = [x, y] ∧ β = [y, x] := by
    intro α β h
    obtain ⟨_, h₁, h⟩ := (FramedHom.stacking.admits_comp_iff _ _).1 h
    obtain ⟨_, h₂, h₃⟩ := (FramedHom.stacking.admits_comp_iff _ _).1 h
    obtain ⟨a, _, _, _, rfl, rfl, ha, hc⟩ := (FramedHom.stacking.admits_tensor_iff _ _).1 h₁
    obtain ⟨z, rfl, rfl⟩ := (admits_genClass_iff (.cup true)).1 hc
    obtain ⟨rfl, hl⟩ := (FramedHom.admits_strands_iff _).1 ha
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hl
    obtain ⟨_, _, _, _, e, rfl, hp, hs⟩ := (FramedHom.stacking.admits_tensor_iff _ _).1 h₂
    obtain ⟨p, q, r, rfl, rfl⟩ := admits_pairPass hp
    obtain ⟨rfl, hl'⟩ := (FramedHom.admits_strands_iff _).1 hs
    obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 hl'
    obtain ⟨_, _, _, _, e', rfl, ht, hc'⟩ := (FramedHom.stacking.admits_tensor_iff _ _).1 h₃
    obtain ⟨w, rfl, rfl⟩ := (admits_genClass_iff (.cap false)).1 hc'
    obtain ⟨rfl, hl''⟩ := (FramedHom.admits_strands_iff _).1 ht
    obtain ⟨c, d, rfl⟩ := List.length_eq_two.1 hl''
    refine ⟨x, y, rfl, ?_⟩
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e e'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e'
    rfl
  intro α β β' h h'
  obtain ⟨x, y, rfl, rfl⟩ := key h
  obtain ⟨x', y', e, rfl⟩ := key h'
  obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by simpa using e
  rfl

section Values

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]

/-- The composite of the rules for a pair that is turned. -/
theorem pairTurn_coherence {P Q R : D} {n : 𝟙_ D ⟶ Q ⊗ R} {c : Q ⊗ R ⟶ 𝟙_ D} {t : Q ⟶ Q}
    (ht : (ρ_ Q).inv ≫ Q ◁ n ≫ (α_ Q Q R).inv ≫ (β_ Q Q).hom ▷ R ≫ (α_ Q Q R).hom ≫ Q ◁ c ≫
      (ρ_ Q).hom = t) :
    ((P ◁ (Q ◁ (λ_ (𝟙_ D)).inv ≫ (α_ Q (𝟙_ D) (𝟙_ D)).inv) ≫ (α_ P (Q ⊗ 𝟙_ D) (𝟙_ D)).inv) ≫
        (𝟙 (P ⊗ Q ⊗ 𝟙_ D) ⊗ₘ (n ≫ Q ◁ (ρ_ R).inv)) ≫ (α_ P (Q ⊗ 𝟙_ D) (Q ⊗ R ⊗ 𝟙_ D)).hom ≫
          P ◁ ((α_ Q (𝟙_ D) (Q ⊗ R ⊗ 𝟙_ D)).hom ≫ Q ◁ (λ_ (Q ⊗ R ⊗ 𝟙_ D)).hom)) ≫
      ((P ◁ (Q ◁ (Q ◁ (λ_ (R ⊗ 𝟙_ D)).inv ≫ (α_ Q (𝟙_ D) (R ⊗ 𝟙_ D)).inv) ≫
          (α_ Q (Q ⊗ 𝟙_ D) (R ⊗ 𝟙_ D)).inv) ≫ (α_ P (Q ⊗ Q ⊗ 𝟙_ D) (R ⊗ 𝟙_ D)).inv) ≫
        ((𝟙 (P ⊗ Q ⊗ Q ⊗ 𝟙_ D) ⊗≫ (β_ (P ⊗ Q) Q).hom ⊗≫ 𝟙 (Q ⊗ P ⊗ Q ⊗ 𝟙_ D)) ⊗ₘ
          𝟙 (R ⊗ 𝟙_ D)) ≫
        (α_ Q (P ⊗ Q ⊗ 𝟙_ D) (R ⊗ 𝟙_ D)).hom ≫ Q ◁ ((α_ P (Q ⊗ 𝟙_ D) (R ⊗ 𝟙_ D)).hom ≫
          P ◁ ((α_ Q (𝟙_ D) (R ⊗ 𝟙_ D)).hom ≫ Q ◁ (λ_ (R ⊗ 𝟙_ D)).hom))) ≫
      (Q ◁ (P ◁ (λ_ (Q ⊗ R ⊗ 𝟙_ D)).inv ≫ (α_ P (𝟙_ D) (Q ⊗ R ⊗ 𝟙_ D)).inv) ≫
          (α_ Q (P ⊗ 𝟙_ D) (Q ⊗ R ⊗ 𝟙_ D)).inv) ≫
        (𝟙 (Q ⊗ P ⊗ 𝟙_ D) ⊗ₘ (Q ◁ (ρ_ R).hom ≫ c)) ≫ (α_ Q (P ⊗ 𝟙_ D) (𝟙_ D)).hom ≫
          Q ◁ ((α_ P (𝟙_ D) (𝟙_ D)).hom ≫ P ◁ (λ_ (𝟙_ D)).hom) =
    𝟙 (P ⊗ Q ⊗ 𝟙_ D) ⊗≫ (P ◁ t ≫ (β_ P Q).hom) ⊗≫ 𝟙 (Q ⊗ P ⊗ 𝟙_ D) := by
  rw [BraidedCategory.braiding_tensor_left_hom, ← ht]
  generalize (β_ Q Q).hom = d
  generalize (β_ P Q).hom = e
  calc _ = 𝟙 _ ⊗≫ P ◁ Q ◁ n ⊗≫ P ◁ d ▷ R ⊗≫ (e ▷ (Q ⊗ R) ≫ (Q ⊗ P) ◁ c) ⊗≫ 𝟙 _ := by
        simp only [MonoidalCategory.tensorHom_def]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

end Values

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]

/-- The value of a pair that is turned. -/
theorem hasValue_pairTurn {θ : 𝟭 C ≅ 𝟭 C} (A : C) {B : C} {t : B ⟶ B} (ht : θ.hom.app B = t) :
    FramedHom.HasValue θ pairTurn [(A, false), (B, true)] [(B, true), (A, false)]
      (𝟙 ((Aᘁ : C) ⊗ B ⊗ 𝟙_ C) ⊗≫ ((Aᘁ : C) ◁ t ≫ (β_ (Aᘁ : C) B).hom) ⊗≫
        𝟙 (B ⊗ (Aᘁ : C) ⊗ 𝟙_ C)) := by
  have hcup : FramedHom.HasValue θ (FramedHom.cup true) [] [(B, true), (B, false)]
      (η_ B (Bᘁ : C) ≫ B ◁ (ρ_ (Bᘁ : C)).inv) := fun P hP => hP.2.2.2.1 B
  have hcap : FramedHom.HasValue θ (FramedHom.cap false) [(B, true), (B, false)] []
      (B ◁ (ρ_ (Bᘁ : C)).hom ≫ (TensorCat.twistedPairing θ B).evaluation') :=
    fun P hP => hP.2.2.2.2.2.2.1 B
  have h := ((FramedHom.hasValue_strands θ [(A, false), (B, true)] rfl).tensor hcup).comp
    (((hasValue_pairPass θ A B B true).tensor (FramedHom.hasValue_strands θ [(B, false)] rfl)).comp
      ((FramedHom.hasValue_strands θ [(B, true), (A, false)] rfl).tensor hcap))
  exact (congrArg (FramedHom.HasValue θ pairTurn [(A, false), (B, true)] [(B, true), (A, false)])
    (pairTurn_coherence (P := (Aᘁ : C)) (n := η_ B (Bᘁ : C))
      (c := (TensorCat.twistedPairing θ B).evaluation')
      ((Pivotal.rightPartialTrace_braiding_self B (Bᘁ : C) (θ.app B)).trans ht))).mp h

end FurtherTheory
