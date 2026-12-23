/-
Descended 1-morphisms.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Descent
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Descent of 1-morphisms along split monads

A 1-morphism with a square of monads descends to the split objects once idempotent 2-morphisms
split: there is a 1-morphism between them with a linear square over it.

* `HigherFusion.Reduction.Codescent.exists_linear`: descent of 1-morphisms.
* `HigherFusion.Reduction.Codescent.act_mul`: the action is associative.
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion.Reduction.Codescent

variable {D : Type u} [Bicategory.{w, v} D] {a c : D} {p : a ⟶ a} {μ : p ≫ p ⟶ p} {η : 𝟙 a ⟶ p}
  {l : a ⟶ c} (S : Codescent μ η l)

/-- The action after the identification with the monad is the counit. -/
theorem ψ_act : S.ψ.hom ▷ l ≫ S.act = (α_ l S.r l).hom ≫ l ◁ S.ε ≫ (ρ_ l).hom := by
  simp [act]

/-- The action is associative. -/
theorem act_mul : μ ▷ l ≫ S.act = (α_ p p l).hom ≫ p ◁ S.act ≫ S.act := by
  rw [← cancel_epi ((S.ψ.hom ▷ (l ≫ S.r) ≫ p ◁ S.ψ.hom) ▷ l), ← Category.assoc, ← comp_whiskerRight,
    Category.assoc, ← S.mul_ψ]
  calc _ = 𝟙 _ ⊗≫ l ◁ S.ε ▷ (S.r ≫ l) ⊗≫ (S.ψ.hom ▷ l ≫ S.act) := by bicategory
    _ = 𝟙 _ ⊗≫ l ◁ (S.ε ▷ (S.r ≫ l) ≫ 𝟙 c ◁ S.ε) ⊗≫ 𝟙 _ := by rw [S.ψ_act]; bicategory
    _ = 𝟙 _ ⊗≫ (l ≫ S.r) ◁ ((α_ l S.r l).hom ≫ l ◁ S.ε ≫ (ρ_ l).hom) ⊗≫ l ◁ S.ε ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (l ≫ S.r) ◁ (S.ψ.hom ▷ l ≫ S.act) ⊗≫ (S.ψ.hom ▷ l ≫ S.act) := by
        rw [S.ψ_act]; bicategory
    _ = 𝟙 _ ⊗≫ (l ≫ S.r) ◁ S.ψ.hom ▷ l ⊗≫ ((l ≫ S.r) ◁ S.act ≫ S.ψ.hom ▷ l) ⊗≫ S.act := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((l ≫ S.r) ◁ S.ψ.hom ≫ S.ψ.hom ▷ p) ▷ l ⊗≫ p ◁ S.act ⊗≫ S.act := by
        rw [whisker_exchange]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

variable {d : D} {h : a ⟶ d} (A : p ≫ h ⟶ h)

/-- The action of a module after the identification. -/
def moduleCounit : l ≫ S.r ≫ h ⟶ h :=
  (α_ l S.r h).inv ≫ S.ψ.hom ▷ h ≫ A

/-- A module descends along the free 1-morphism once idempotents split. -/
theorem exists_descended [IsIdempotentComplete (c ⟶ d)] (h₁ : η ▷ h ≫ A = (λ_ h).hom)
    (h₂ : μ ▷ h ≫ A = (α_ p p h).hom ≫ p ◁ A ≫ A) :
    ∃ (v : c ⟶ d) (σ : l ≫ v ≅ h),
      S.act ▷ v ≫ σ.hom = (α_ p l v).hom ≫ p ◁ σ.hom ≫ A := by
  let A' := S.moduleCounit A
  have hA' : S.ψ.hom ▷ h ≫ A = (α_ l S.r h).hom ≫ A' := by simp [A', moduleCounit]
  have assoc' : l ◁ S.r ◁ A' ≫ A' =
      𝟙 _ ⊗≫ l ◁ S.ε ▷ (S.r ≫ h) ⊗≫ A' := by
    calc _ = 𝟙 _ ⊗≫ ((l ≫ S.r) ◁ A' ≫ S.ψ.hom ▷ h) ⊗≫ A := by
          simp only [A', moduleCounit]; bicategory
      _ = 𝟙 _ ⊗≫ (S.ψ.hom ▷ (l ≫ S.r) ≫ p ◁ S.ψ.hom) ▷ h ⊗≫ (p ◁ A ≫ A) := by
          rw [whisker_exchange]; simp only [A', moduleCounit]; bicategory
      _ = 𝟙 _ ⊗≫ (S.ψ.hom ▷ (l ≫ S.r) ≫ p ◁ S.ψ.hom ≫ μ) ▷ h ≫ A := by
          rw [← Iso.inv_hom_id_assoc (α_ p p h) (p ◁ A ≫ A), ← h₂]; bicategory
      _ = 𝟙 _ ⊗≫ l ◁ S.ε ▷ (S.r ≫ h) ⊗≫ (S.ψ.hom ▷ h ≫ A) := by
          rw [← S.mul_ψ]; bicategory
      _ = _ := by rw [hA']; bicategory
  let e : S.r ≫ h ⟶ S.r ≫ h := (λ_ _).inv ≫ S.s ▷ (S.r ≫ h) ≫ (α_ S.r l _).hom ≫ S.r ◁ A'
  have eA : ∀ {x : c ⟶ d} (q : S.r ≫ h ⟶ x), S.r ◁ A' ≫ e ≫ q =
      (α_ S.r l _).inv ≫ S.ε ▷ (S.r ≫ h) ≫ (λ_ _).hom ≫ e ≫ q := fun q => by
    calc _ = 𝟙 _ ⊗≫ ((𝟙 c) ◁ S.r ◁ A' ≫ S.s ▷ (S.r ≫ h)) ⊗≫ S.r ◁ A' ≫ q := by
          simp only [e]; bicategory
      _ = 𝟙 _ ⊗≫ S.s ▷ (S.r ≫ l ≫ S.r ≫ h) ⊗≫ S.r ◁ (l ◁ S.r ◁ A' ≫ A') ≫ q := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (S.s ▷ (S.r ≫ l) ≫ (S.r ≫ l) ◁ S.ε) ▷ (S.r ≫ h) ⊗≫ S.r ◁ A' ≫ q := by
          rw [assoc']; bicategory
      _ = _ := by
          rw [← whisker_exchange]; simp only [e]; bicategory
  have ee : e ≫ e = e := by
    calc e ≫ e = (λ_ _).inv ≫ S.s ▷ (S.r ≫ h) ≫ (α_ S.r l _).hom ≫ (S.r ◁ A' ≫ e ≫ 𝟙 _) := by
          simp only [e, Category.comp_id, Category.assoc]
      _ = (λ_ _).inv ≫ (S.s ≫ S.ε) ▷ (S.r ≫ h) ≫ (λ_ _).hom ≫ e := by
          rw [eA]; simp
      _ = e := by rw [S.s_ε]; simp
  obtain ⟨v, i, q, hiq, hqi⟩ := IsIdempotentComplete.idempotents_split (S.r ≫ h) e ee
  have hq : e ≫ q = q := by rw [← hqi, Category.assoc, hiq, Category.comp_id]
  have u₁ : (λ_ _).inv ≫ (η ≫ S.ψ.inv) ▷ h ≫ (α_ l S.r h).hom ≫ A' = 𝟙 h := by
    rw [← hA', ← comp_whiskerRight_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, h₁,
      Iso.inv_hom_id]
  let τ : l ≫ v ≅ h :=
    { hom := l ◁ i ≫ A'
      inv := (λ_ _).inv ≫ (η ≫ S.ψ.inv) ▷ h ≫ (α_ l S.r h).hom ≫ l ◁ q
      hom_inv_id := by
        have hz : (η ≫ S.ψ.inv) ▷ l ⊗≫ l ◁ S.ε = (λ_ l).hom ≫ (ρ_ l).inv := by
          rw [Iso.eq_comp_inv, ← S.act_one]
          simp [act, bicategoricalComp]
        calc _ = 𝟙 _ ⊗≫ (𝟙 a ◁ (l ◁ i ≫ A') ≫ (η ≫ S.ψ.inv) ▷ h) ⊗≫ l ◁ q := by bicategory
          _ = 𝟙 _ ⊗≫ (η ≫ S.ψ.inv) ▷ (l ≫ v) ⊗≫ l ◁ S.r ◁ l ◁ i ⊗≫
              l ◁ (S.r ◁ A' ≫ e ≫ q) := by rw [whisker_exchange, hq]; bicategory
          _ = 𝟙 _ ⊗≫ (η ≫ S.ψ.inv) ▷ (l ≫ v) ⊗≫
              l ◁ ((S.r ≫ l) ◁ i ≫ S.ε ▷ (S.r ≫ h)) ⊗≫ l ◁ (e ≫ q) := by
              rw [eA]; bicategory
          _ = 𝟙 _ ⊗≫ ((η ≫ S.ψ.inv) ▷ l ⊗≫ l ◁ S.ε) ▷ v ⊗≫ l ◁ (i ≫ q) := by
              rw [whisker_exchange, hq]; bicategory
          _ = _ := by rw [hz, hiq]; bicategory
      inv_hom_id := by
        calc _ = (λ_ _).inv ≫ (η ≫ S.ψ.inv) ▷ h ≫ (α_ l S.r h).hom ≫ l ◁ e ≫ A' := by
              rw [← hqi]; simp
          _ = (λ_ _).inv ≫ (η ≫ S.ψ.inv) ▷ h ≫ (α_ l S.r h).hom ≫ (𝟙 _ ⊗≫
              l ◁ S.s ▷ (S.r ≫ h) ⊗≫ (l ◁ S.r ◁ A' ≫ A')) := by simp only [e]; bicategory
          _ = (λ_ _).inv ≫ (η ≫ S.ψ.inv) ▷ h ≫ (α_ l S.r h).hom ≫ (𝟙 _ ⊗≫
              l ◁ (S.s ≫ S.ε) ▷ (S.r ≫ h) ⊗≫ A') := by rw [assoc']; bicategory
          _ = _ := by
              rw [S.s_ε]
              calc _ = (λ_ _).inv ≫ (η ≫ S.ψ.inv) ▷ h ≫ (α_ l S.r h).hom ≫ A' := by bicategory
                _ = _ := u₁ }
  refine ⟨v, τ, ?_⟩
  have key : S.act ▷ (S.r ≫ h) ≫ A' = (α_ p l _).hom ≫ p ◁ A' ≫ A := by
    rw [← cancel_epi (S.ψ.hom ▷ l ▷ (S.r ≫ h)), ← comp_whiskerRight_assoc, S.ψ_act]
    calc _ = 𝟙 _ ⊗≫ l ◁ S.ε ▷ (S.r ≫ h) ⊗≫ A' := by bicategory
      _ = (α_ _ _ _).hom ≫ (α_ _ _ _).hom ≫ l ◁ S.r ◁ A' ≫ A' := by rw [assoc']; bicategory
      _ = 𝟙 _ ⊗≫ ((l ≫ S.r) ◁ A' ≫ S.ψ.hom ▷ h) ⊗≫ A := by
          simp only [A', moduleCounit]; bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  calc S.act ▷ v ≫ l ◁ i ≫ A' = (α_ p l v).hom ≫ p ◁ l ◁ i ≫
        (α_ p l _).inv ≫ (S.act ▷ (S.r ≫ h) ≫ A') := by
        rw [← whisker_exchange_assoc]; simp
    _ = _ := by rw [key]; simp [τ]

variable {a' c' : D} {p' : a' ⟶ a'} {μ' : p' ≫ p' ⟶ p'} {η' : 𝟙 a' ⟶ p'} {l' : a' ⟶ c'}

/-- **A 1-morphism with a square of monads descends along linear squares.** -/
theorem exists_linear (S' : Codescent μ' η' l') [IsIdempotentComplete (c ⟶ c')] {u : a ⟶ a'}
    (π : p ≫ u ≅ u ≫ p') (hπ : IsMonadSquare μ η μ' η' π) :
    ∃ (v : c ⟶ c') (σ : l ≫ v ≅ u ≫ l'), IsLinearSquare S.act S'.act π σ := by
  let A : p ≫ u ≫ l' ⟶ u ≫ l' :=
    (α_ p u l').inv ≫ π.hom ▷ l' ≫ (α_ u p' l').hom ≫ u ◁ S'.act
  have hone : η ▷ u ≫ π.hom = (λ_ u).hom ≫ (ρ_ u).inv ≫ u ◁ η' := by
    simpa [LegsComm, idNat] using hπ.one
  have hmul : μ ▷ u ≫ π.hom = (α_ p p u).hom ≫ p ◁ π.hom ≫ (α_ p u p').inv ≫
      π.hom ▷ p' ≫ (α_ u p' p').hom ≫ u ◁ μ' := by
    simpa [LegsComm, sqVPaste] using hπ.mul
  obtain ⟨v, σ, hσ⟩ := S.exists_descended A
    (by
      calc _ = 𝟙 _ ⊗≫ (η ▷ u ≫ π.hom) ▷ l' ⊗≫ u ◁ S'.act := by simp only [A]; bicategory
        _ = 𝟙 _ ⊗≫ u ◁ (η' ▷ l' ≫ S'.act) := by rw [hone]; bicategory
        _ = _ := by rw [S'.act_one]; bicategory)
    (by
      calc _ = 𝟙 _ ⊗≫ (μ ▷ u ≫ π.hom) ▷ l' ⊗≫ u ◁ S'.act := by simp only [A]; bicategory
        _ = 𝟙 _ ⊗≫ p ◁ π.hom ▷ l' ⊗≫ π.hom ▷ (p' ≫ l') ⊗≫ u ◁ (μ' ▷ l' ≫ S'.act) := by
            rw [hmul]; bicategory
        _ = 𝟙 _ ⊗≫ p ◁ π.hom ▷ l' ⊗≫ (π.hom ▷ (p' ≫ l') ≫ (u ≫ p') ◁ S'.act) ⊗≫
            u ◁ S'.act := by rw [S'.act_mul]; bicategory
        _ = _ := by rw [← whisker_exchange]; simp only [A]; bicategory)
  refine ⟨v, σ, ?_⟩
  unfold IsLinearSquare LegsComm
  rw [hσ]
  simp only [A, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end HigherFusion.Reduction.Codescent
