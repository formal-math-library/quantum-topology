import Canon.Lemmas.InfinityCat.CoherentBoundaryLifting
import Canon.Lemmas.InfinityCat.CoherentHomotopyCoCartesian
import Mathlib.Data.Fintype.Card

/-!
# Horns of small dimension by lifting against boundaries

The chains of paths between the second and the last of `n + 3` vertices have no nondegenerate
simplices above dimension `n`.  So horns `Λ[n + 2, 0]` of a coherent nerve with first edge `e` lift
as soon as composition with `e` lifts against the boundaries of dimension at most `n`.

## Main results

* `CoherentNerve.Chains.le_of_mem_nonDegenerate`
* `CoherentNerve.liftsInitialHorn_of_boundary_lift`
-/

universe w v u w'

open CategoryTheory Simplicial SimplicialCategory Opposite SSet

namespace CoherentNerve

namespace Chains

/-- A nondegenerate simplex of chains between the second and the last of `n + 3` vertices has
dimension at most `n`. -/
theorem le_of_mem_nonDegenerate {n m : ℕ}
    (s : (Chains (ULift.up.{v} (1 : Fin (n + 3))) (ULift.up (Fin.last (n + 2)))) _⦋m⦌)
    (hs : s ∈ SSet.nonDegenerate _ m) : m ≤ n := by
  classical
  let I : Fin (m + 1) → Finset (ULift.{v} (Fin (n + 3))) := fun i => (s.obj i).I.toFinset
  have hI : ∀ i, ↑(I i) = (s.obj i).I := fun i => Set.coe_toFinset _
  have hsub : ∀ i j : Fin (m + 1), i ≤ j → (s.obj i).I ⊆ (s.obj j).I := fun i j h =>
    leOfHom (InducedCategory.Hom.hom (s.map (homOfLE h)))
  have hstrict : ∀ i : Fin m, (I i.castSucc).card < (I i.succ).card := fun i => by
    refine Finset.card_lt_card (Finset.coe_ssubset.1 ?_)
    rw [hI, hI]
    refine (hsub _ _ (Fin.castSucc_le_succ i)).ssubset_of_ne fun he => ?_
    obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by have := i.isLt; omega⟩
    refine hs ⟨m, m.lt_succ_self, SimplexCategory.σ i,
      SimplicialObject.δ (Chains _ _) i.succ s, ext fun j => ?_⟩
    show (s.obj (i.succ.succAbove (i.predAbove j))).I = (s.obj j).I
    by_cases hj : j = i.succ
    · subst hj
      rw [Fin.predAbove_succ_self, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ), he]
    · rw [Fin.succ_succAbove_predAbove hj]
  have hlow : ∀ i, 2 ≤ (I i).card := fun i => by
    refine le_trans (le_of_eq ?_) (Finset.card_le_card (s := {ULift.up 1, ULift.up (Fin.last _)})
      fun x hx => ?_)
    · rw [Finset.card_pair]
      intro h
      have := congrArg (fun x : ULift.{v} (Fin (n + 3)) => (x.down : ℕ)) h
      simp at this
    · rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Set.mem_toFinset]
      rcases hx with rfl | rfl
      exacts [(s.obj i).left, (s.obj i).right]
  have hhigh : ∀ i, (I i).card ≤ n + 2 := fun i => by
    refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card (t := Finset.univ)
      (Finset.ssubset_univ_iff.2 fun h => ?_)) (le_of_eq (by simp)))
    have h0 : (ULift.up 0 : ULift.{v} (Fin (n + 3))) ∈ (s.obj i).I := by
      rw [← hI, h]; exact Finset.mem_coe.2 (Finset.mem_univ _)
    exact absurd ((s.obj i).left_le _ h0) (by simp [← ULift.down_le])
  have hgrow : ∀ l, (h : l ≤ m) → l + 2 ≤ (I ⟨l, Nat.lt_succ_of_le h⟩).card := fun l => by
    induction l with
    | zero => exact fun _ => hlow _
    | succ l ih =>
      intro h
      have h₁ := ih (Nat.le_of_succ_le h)
      have h₂ := hstrict ⟨l, h⟩
      exact le_trans (Nat.succ_le_succ h₁) h₂
  have := (hgrow m le_rfl).trans (hhigh _)
  omega

end Chains

variable {C : Type (max u w')} [Category.{v} C] [SimplicialCategory C]
  {D : Type (max u v w')} [Category.{w'} D]

/-- Horns `Λ[n + 2, 0]` with first edge given by `e` lift when composition with `e` lifts against
the boundaries of dimension at most `n`. -/
theorem liftsInitialHorn_of_boundary_lift (G : C ⥤ D) (hG : IsConstantOnEdges G)
    (pG : SimplicialNerve C ⟶ nerve D)
    (hpG : ∀ (d : SimplexCategoryᵒᵖ) (S : (SimplicialNerve C).obj d),
      pG.app d S = toNerveApp hG d.unop.len S)
    {X Y : C} (e : X ⟶ Y) [∀ Z, KanComplex (sHom X Z)] (n : ℕ)
    (hlift : ∀ (Z : C) (β : G.obj Y ⟶ G.obj Z) (m : ℕ), m ≤ n →
      ∀ (g : (∂Δ[m] : SSet.{v}) ⟶ sHom Y Z)
      (σ : Δ[m] ⟶ sHom X Z), (∀ d s, Over G β (g.app d s)) →
      (∀ d s, Over G (G.map e ≫ β) (σ.app d s)) → g ≫ sPrecomp e Z = ∂Δ[m].ι ≫ σ →
        ∃ τ : Δ[m] ⟶ sHom Y Z, ∂Δ[m].ι ≫ τ = g ∧ τ ≫ sPrecomp e Z = σ ∧
          ∀ d s, Over G β (τ.app d s)) :
    InfinityCat.LiftsInitialHorn pG n ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ e)) :=
  liftsInitialHorn_ofNerve_app_mk₁ G hG pG hpG e n fun Z β =>
    liftsUpToHomotopy_of_boundary_lift G hG e β _ fun m ⟨b, hb⟩ =>
      hlift Z β m (Chains.le_of_mem_nonDegenerate b hb)

end CoherentNerve
