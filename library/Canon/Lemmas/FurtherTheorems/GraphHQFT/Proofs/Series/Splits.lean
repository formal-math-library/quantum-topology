/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.PageWeight

/-!
# Slits and splittings for all strands but one

## Main definitions

* `FurtherTheorems.GraphHQFT.splitAt`: families of values by the value at one place and the others.

## Main results

* `FurtherTheorems.GraphHQFT.exists_slits`, `exists_summands`: slits for colours, and summands of
  colours.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open FurtherProofs.HQFTComparison HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre
open CenterInduction CategoryTheory.PivotalCategoryB

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Extend

variable {I I₁ : Type*} {σ : I₁ → I} {x : I} (hσ : Injective σ) (hx : range σ = {x}ᶜ)

/-- Values at one place and at all others. -/
def splitAt (A : I → Type*) : (∀ r, A r) ≃ A x × ∀ r, A (σ r) :=
  Equiv.ofBijective (fun a => (a x, fun r => a (σ r))) <| by
    have hne : ∀ r, σ r ≠ x := fun r => hx.le (mem_range_self r)
    constructor
    · intro a a' h
      funext r
      by_cases hr : r = x
      · subst hr
        exact congrArg Prod.fst h
      · obtain ⟨r, rfl⟩ := hx.ge hr
        exact congrFun (congrArg Prod.snd h) r
    · rintro ⟨y, a⟩
      classical
      have h : ∀ r, ∃ b : A r, (∀ e : x = r, b = e ▸ y) ∧ ∀ r₁ (e : σ r₁ = r), b = e ▸ a r₁ := by
        intro r
        by_cases hr : x = r
        · subst hr
          exact ⟨y, fun _ => rfl, fun r₁ e => (hne r₁ e).elim⟩
        · obtain ⟨r, rfl⟩ := hx.ge (Ne.symm hr)
          refine ⟨a r, fun e => (hr e).elim, fun r₁ e => ?_⟩
          obtain rfl := hσ e
          rfl
      choose b hb hb' using h
      exact ⟨b, Prod.ext (hb x rfl) (funext fun r => hb' _ r rfl)⟩

end Extend

attribute [local instance] leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {I I₁ : Type} {σ : I₁ → I} {x : I} (hσ : Injective σ) (hx : range σ = {x}ᶜ)
  {V : I → γ.GCentre} {V₁ : I₁ → γ.GCentre} (hV : (fun r => V (σ r)) = V₁)

include hσ hx hV

/-- Slits for the colours of all strands but one, and one for this. -/
theorem exists_slits (m : ∀ r, SlitMap R (V₁ r)) (y : SlitMap R (V x)) :
    ∃ m' : ∀ r, SlitMap R (V r), m' x = y ∧ ∀ r, m' (σ r) ≍ m r := by
  subst hV
  refine ⟨(splitAt hσ hx _).symm (y, m), ?_, fun r => heq_of_eq ?_⟩
  · exact congrArg Prod.fst ((splitAt hσ hx fun r => SlitMap R (V r)).apply_symm_apply (y, m))
  · exact congrFun (congrArg Prod.snd
      ((splitAt hσ hx fun r => SlitMap R (V r)).apply_symm_apply (y, m))) r

/-- The summands of the colours of all strands, by those of all but one. -/
theorem exists_summands {d : I → G} {d₁ : I₁ → G} (hd : (fun r => d (σ r)) = d₁)
    (D : ∀ r, ColourSplit R (d r) (V r)) (D₁ : ∀ r, ColourSplit R (d₁ r) (V₁ r))
    (hD : ∀ r, D (σ r) ≍ D₁ r) : ∃ E : (∀ r, (D r).ι) ≃ (D x).ι × ∀ r, (D₁ r).ι,
      ∀ κ, (E κ).1 = κ x ∧ ∀ r, splitMap (D (σ r)) (κ (σ r)) ≍ splitMap (D₁ r) ((E κ).2 r) := by
  subst hV hd
  obtain rfl : (fun r => D (σ r)) = D₁ := funext fun r => eq_of_heq (hD r)
  exact ⟨splitAt hσ hx _, fun κ => ⟨rfl, fun _ => HEq.rfl⟩⟩

end FurtherTheorems.GraphHQFT

end
