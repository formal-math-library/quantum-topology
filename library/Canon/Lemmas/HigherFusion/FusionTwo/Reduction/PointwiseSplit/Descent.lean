/-
Descent of 1-morphisms and 2-morphisms along the free 1-morphism of a split monad.
-/
import Canon.Lemmas.Bicategory.SquareCalculus

/-!
# Descent along a split monad

Let `p` be a monad on `a` split through `c` by `l : a ⟶ c` and `r : c ⟶ a`, the counit having a
section. Whiskering with `l` is faithful, and a square `l ≫ v ≅ u ≫ l'` over a square of monads
`π` is linear when it commutes with the actions. Between linear squares every 2-morphism of the
tops that commutes with the monad squares descends to exactly one of the bottoms.

## Main definitions and results

* `HigherFusion.Reduction.Codescent`: a split monad with a section of the counit.
* `HigherFusion.Reduction.IsLinearSquare`: linear squares.
* `HigherFusion.Reduction.IsMonadSquare`: squares of monads.
* `HigherFusion.Reduction.Codescent.exists_squareComm`: descent of 2-morphisms.
* `HigherFusion.Reduction.Codescent.exists_iso`: descent of invertible 2-morphisms.
* `HigherFusion.Reduction.IsLinearSquare.pasteNat`: linear squares paste.
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion.Reduction

variable {D : Type u} [Bicategory.{w, v} D] {a c : D}

/-- A monad split through `c`, with a section of the counit. -/
structure Codescent {p : a ⟶ a} (μ : p ≫ p ⟶ p) (η : 𝟙 a ⟶ p) (l : a ⟶ c) where
  /-- The forgetful 1-morphism. -/
  r : c ⟶ a
  /-- The counit. -/
  ε : r ≫ l ⟶ 𝟙 c
  /-- The section of the counit. -/
  s : 𝟙 c ⟶ r ≫ l
  /-- The identification with the monad. -/
  ψ : l ≫ r ≅ p
  s_ε : s ≫ ε = 𝟙 _
  one_ψ : η ▷ l ≫ ψ.inv ▷ l ≫ (α_ l r l).hom ≫ l ◁ ε ≫ (ρ_ l).hom = (λ_ l).hom
  mul_ψ : (α_ l r (l ≫ r)).hom ≫ l ◁ (α_ r l r).inv ≫ l ◁ ε ▷ r ≫ l ◁ (λ_ r).hom ≫ ψ.hom =
    ψ.hom ▷ (l ≫ r) ≫ p ◁ ψ.hom ≫ μ

namespace Codescent

variable {p : a ⟶ a} {μ : p ≫ p ⟶ p} {η : 𝟙 a ⟶ p} {l : a ⟶ c} (S : Codescent μ η l)

/-- The action of the monad on the free 1-morphism. -/
def act : p ≫ l ⟶ l :=
  S.ψ.inv ▷ l ≫ (α_ l S.r l).hom ≫ l ◁ S.ε ≫ (ρ_ l).hom

/-- The action is unital. -/
theorem act_one : η ▷ l ≫ S.act = (λ_ l).hom :=
  S.one_ψ

/-- Whiskering with the free 1-morphism is faithful. -/
theorem whiskerLeft_injective (S : Codescent μ η l) {d : D} {f g : c ⟶ d} {x y : f ⟶ g}
    (h : l ◁ x = l ◁ y) : x = y := by
  have key : ∀ z : f ⟶ g, z = (λ_ f).inv ≫ S.s ▷ f ≫ (α_ _ _ _).hom ≫ S.r ◁ (l ◁ z) ≫
      (α_ _ _ _).inv ≫ S.ε ▷ g ≫ (λ_ g).hom := by
    intro z
    symm
    calc _ = (λ_ f).inv ≫ (S.s ▷ f ≫ (S.r ≫ l) ◁ z) ≫ S.ε ▷ g ≫ (λ_ g).hom := by bicategory
      _ = (λ_ f).inv ≫ 𝟙 c ◁ z ≫ (S.s ≫ S.ε) ▷ g ≫ (λ_ g).hom := by
          rw [← whisker_exchange]; simp only [comp_whiskerRight, Category.assoc]
      _ = _ := by rw [S.s_ε]; simp
  rw [key x, key y, h]

/-- An equivariant 2-morphism between composites with the free 1-morphism is whiskered. -/
theorem exists_whiskerLeft_eq {d : D} {f g : c ⟶ d} (φ : l ≫ f ⟶ l ≫ g)
    (hφ : S.act ▷ f ≫ φ = (α_ p l f).hom ≫ p ◁ φ ≫ (α_ p l g).inv ≫ S.act ▷ g) :
    ∃ x : f ⟶ g, l ◁ x = φ := by
  refine ⟨(λ_ f).inv ≫ S.s ▷ f ⊗≫ S.r ◁ φ ⊗≫ S.ε ▷ g ≫ (λ_ g).hom, ?_⟩
  have e : 𝟙 ((l ≫ S.r) ≫ l ≫ f) ⊗≫ (l ≫ S.r) ◁ φ ⊗≫ l ◁ S.ε ▷ g ⊗≫ 𝟙 (l ≫ g) =
      𝟙 _ ⊗≫ l ◁ S.ε ▷ f ⊗≫ φ := by
    have h₁ : S.ψ.hom ▷ l ≫ S.act = 𝟙 ((l ≫ S.r) ≫ l) ⊗≫ l ◁ S.ε ≫ (ρ_ l).hom := by
      unfold act
      simp [bicategoricalComp]
    calc _ = 𝟙 _ ⊗≫ (l ≫ S.r) ◁ φ ⊗≫
          (𝟙 ((l ≫ S.r) ≫ l) ⊗≫ l ◁ S.ε ≫ (ρ_ l).hom) ▷ g := by bicategory
      _ = 𝟙 _ ⊗≫ ((l ≫ S.r) ◁ φ ≫ S.ψ.hom ▷ (l ≫ g)) ⊗≫ S.act ▷ g := by
          rw [← h₁]; bicategory
      _ = 𝟙 _ ⊗≫ S.ψ.hom ▷ l ▷ f ⊗≫ ((α_ p l f).hom ≫ p ◁ φ ≫ (α_ p l g).inv ≫ S.act ▷ g) := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (S.ψ.hom ▷ l ≫ S.act) ▷ f ≫ φ := by rw [← hφ]; bicategory
      _ = _ := by rw [h₁]; bicategory
  calc _ = 𝟙 _ ⊗≫ l ◁ S.s ▷ f ⊗≫
        (𝟙 ((l ≫ S.r) ≫ l ≫ f) ⊗≫ (l ≫ S.r) ◁ φ ⊗≫ l ◁ S.ε ▷ g ⊗≫ 𝟙 (l ≫ g)) := by bicategory
    _ = 𝟙 _ ⊗≫ l ◁ (S.s ≫ S.ε) ▷ f ⊗≫ φ := by rw [e]; bicategory
    _ = _ := by rw [S.s_ε]; bicategory

end Codescent

/-- A square over a square of monads commuting with the actions. -/
def IsLinearSquare {a' c' : D} {p : a ⟶ a} {p' : a' ⟶ a'} {l : a ⟶ c} {l' : a' ⟶ c'} (act : p ≫ l ⟶ l)
    (act' : p' ≫ l' ⟶ l') {u : a ⟶ a'} {v : c ⟶ c'} (π : p ≫ u ≅ u ≫ p')
    (σ : l ≫ v ≅ u ≫ l') : Prop :=
  LegsComm (sqVPaste π σ) σ act act'

/-- A square of monads commutes with the units and with the multiplications. -/
structure IsMonadSquare {a' : D} {p : a ⟶ a} (μ : p ≫ p ⟶ p) (η : 𝟙 a ⟶ p) {p' : a' ⟶ a'}
    (μ' : p' ≫ p' ⟶ p') (η' : 𝟙 a' ⟶ p') {u : a ⟶ a'} (π : p ≫ u ≅ u ≫ p') : Prop where
  /-- It commutes with the units. -/
  one : LegsComm (idNat u).symm π η η'
  /-- It commutes with the multiplications. -/
  mul : LegsComm (sqVPaste π π) π μ μ'

/-- Linear squares paste. -/
theorem IsLinearSquare.pasteNat {a' c' a'' c'' : D} {p : a ⟶ a} {p' : a' ⟶ a'} {p'' : a'' ⟶ a''}
    {l : a ⟶ c} {l' : a' ⟶ c'} {l'' : a'' ⟶ c''} {act : p ≫ l ⟶ l} {act' : p' ≫ l' ⟶ l'}
    {act'' : p'' ≫ l'' ⟶ l''} {u : a ⟶ a'} {v : c ⟶ c'} {u' : a' ⟶ a''} {v' : c' ⟶ c''}
    {π : p ≫ u ≅ u ≫ p'} {σ : l ≫ v ≅ u ≫ l'} {π' : p' ≫ u' ≅ u' ≫ p''}
    {σ' : l' ≫ v' ≅ u' ≫ l''} (h : IsLinearSquare act act' π σ) (h' : IsLinearSquare act' act'' π' σ') :
    IsLinearSquare act act'' (Bicategory.pasteNat π π') (Bicategory.pasteNat σ σ') := by
  unfold IsLinearSquare LegsComm at h h' ⊢
  rw [← pasteNat_sqVPaste]
  exact sqPaste2_legs h h'

/-- The identity square is linear. -/
theorem linear_id {p : a ⟶ a} {l : a ⟶ c} (act : p ≫ l ⟶ l) :
    IsLinearSquare act act (idNat p) (idNat l) := by
  simp only [IsLinearSquare, LegsComm, sqVPaste, idNat, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

namespace Codescent

variable {p : a ⟶ a} {μ : p ≫ p ⟶ p} {η : 𝟙 a ⟶ p} {l : a ⟶ c} (S : Codescent μ η l)
  {a' c' : D} {p' : a' ⟶ a'} {l' : a' ⟶ c'} {act' : p' ≫ l' ⟶ l'}
  {u u₂ : a ⟶ a'} {v v₂ : c ⟶ c'} {π : p ≫ u ≅ u ≫ p'} {π₂ : p ≫ u₂ ≅ u₂ ≫ p'}
  {σ : l ≫ v ≅ u ≫ l'} {σ₂ : l ≫ v₂ ≅ u₂ ≫ l'}

/-- Descended 2-morphisms are unique. -/
theorem squareComm_unique (S : Codescent μ η l) {s : u ⟶ u₂} {t t' : v ⟶ v₂}
    (h : SquareComm σ σ₂ s t) (h' : SquareComm σ σ₂ s t') : t = t' :=
  S.whiskerLeft_injective ((cancel_mono σ₂.hom).1 (h.trans h'.symm))

/-- A 2-morphism commuting with the monad squares descends along linear squares. -/
theorem exists_squareComm (hσ : IsLinearSquare S.act act' π σ) (hσ₂ : IsLinearSquare S.act act' π₂ σ₂)
    {s : u ⟶ u₂} (hs : SquareComm π π₂ s s) : ∃ t : v ⟶ v₂, SquareComm σ σ₂ s t := by
  obtain ⟨t, ht⟩ := S.exists_whiskerLeft_eq (σ.hom ≫ s ▷ l' ≫ σ₂.inv) (by
    unfold IsLinearSquare LegsComm at hσ hσ₂
    unfold SquareComm at hs
    simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom] at hσ hσ₂
    rw [← cancel_mono σ₂.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% hσ, hσ₂]
    calc _ = 𝟙 _ ⊗≫ p ◁ σ.hom ⊗≫ π.hom ▷ l' ⊗≫ (u ◁ act' ≫ s ▷ l') := by bicategory
      _ = 𝟙 _ ⊗≫ p ◁ σ.hom ⊗≫ (π.hom ≫ s ▷ p') ▷ l' ⊗≫ u₂ ◁ act' := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ p ◁ (σ.hom ≫ s ▷ l') ⊗≫ π₂.hom ▷ l' ⊗≫ u₂ ◁ act' := by
          rw [← hs]; bicategory
      _ = 𝟙 _ ⊗≫ p ◁ (σ.hom ≫ s ▷ l' ≫ σ₂.inv ≫ σ₂.hom) ⊗≫ π₂.hom ▷ l' ⊗≫
            u₂ ◁ act' := by rw [σ₂.inv_hom_id, Category.comp_id]
      _ = _ := by bicategory)
  exact ⟨t, by unfold SquareComm; rw [ht]; simp⟩

/-- An isomorphism commuting with the monad squares descends to an isomorphism. -/
theorem exists_iso (hσ : IsLinearSquare S.act act' π σ) (hσ₂ : IsLinearSquare S.act act' π₂ σ₂)
    (e : u ≅ u₂) (he : SquareComm π π₂ e.hom e.hom) :
    ∃ f : v ≅ v₂, SquareComm σ σ₂ e.hom f.hom := by
  obtain ⟨t, ht⟩ := S.exists_squareComm hσ hσ₂ he
  obtain ⟨t', ht'⟩ := S.exists_squareComm hσ₂ hσ (SquareComm.inv e e he)
  refine ⟨⟨t, t', S.squareComm_unique (σ := σ) (σ₂ := σ) (ht.comp ht') ?_,
    S.squareComm_unique (σ := σ₂) (σ₂ := σ₂) (ht'.comp ht) ?_⟩, ht⟩
  · rw [e.hom_inv_id]; exact SquareComm.refl σ
  · rw [e.inv_hom_id]; exact SquareComm.refl σ₂

end Codescent

end HigherFusion.Reduction
