import Canon.DerivedGeometry.DG.KoszulSign
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Pointed maps are composites of maps with small fibres

A map of pointed finite sets with a fibre of three or more elements factors through the merger of
two of them, so a property closed under composition holds for all maps once it holds for those
whose fibres have at most two elements.

## Main results

* `InfinityCat.FinPtd.induction_merge`.
-/

universe u

open CategoryTheory DerivedGeometry

namespace InfinityCat.FinPtd

/-- **Induction on the fibres of pointed maps.** -/
theorem induction_merge {motive : ∀ ⦃n m : FinPtd.{u}⦄, (n ⟶ m) → Prop}
    (small : ∀ ⦃n m : FinPtd.{u}⦄ (α : n ⟶ m), (∀ j, (Koszul.fibre α j).card ≤ 2) → motive α)
    (comp : ∀ ⦃n l m : FinPtd.{u}⦄ (α : n ⟶ l) (β : l ⟶ m),
      motive α → motive β → motive (α ≫ β))
    {n m : FinPtd.{u}} (α : n ⟶ m) : motive α := by
  obtain ⟨k⟩ := n
  induction k with
  | zero => exact small α fun j => (Finset.card_le_univ _).trans (by simp)
  | succ q ih =>
    by_cases hα : ∀ j, (Koszul.fibre α j).card ≤ 2
    · exact small α hα
    obtain ⟨j, hj⟩ := not_forall.1 hα
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.1 (show 1 < (Koszul.fibre α j).card by omega)
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hab
    let μ : FinPtd.of.{u} (q + 1) ⟶ FinPtd.of q := fun x => some ((finSuccEquiv' b x).getD a')
    let α' : FinPtd.of.{u} q ⟶ m := fun y => α (b.succAbove y)
    have hfac : μ ≫ α' = α := by
      funext x
      change α (b.succAbove ((finSuccEquiv' b x).getD a')) = α x
      rcases eq_or_ne x b with rfl | hx
      · rw [finSuccEquiv'_at]
        exact (Koszul.mem_fibre.1 ha).trans (Koszul.mem_fibre.1 hb).symm
      · obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hx
        rw [finSuccEquiv'_succAbove]
        rfl
    refine hfac ▸ comp μ α' (small μ fun y => ?_) (ih α')
    refine (Finset.card_le_card (t := {b, b.succAbove y}) fun x hx => ?_).trans Finset.card_le_two
    rcases eq_or_ne x b with rfl | hx'
    · exact Finset.mem_insert_self _ _
    · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hx'
      have h : (finSuccEquiv' b (b.succAbove z)).getD a' = y :=
        Option.some_injective _ ((Koszul.mem_fibre (α := μ)).1 hx)
      rw [finSuccEquiv'_succAbove] at h
      exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (congrArg _ h))

end InfinityCat.FinPtd
