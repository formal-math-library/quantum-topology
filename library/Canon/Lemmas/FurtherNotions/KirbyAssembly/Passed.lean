/-
A strand goes from the front of a foot of a standing 1-handle to its back.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.PassedLeft
import Canon.Lemmas.FurtherNotions.KirbyHandles.PassedRight
import Canon.Lemmas.FurtherNotions.KirbySteps.PassStep

/-!
# Strands that pass a foot

A minimum stands beside the last standing 1-handle, and one of its ends passes the strands on the
next foot.  It may pass them in front or behind, without a change of the relative 2-handlebodies up
to isotopy.

## Main results

* `FurtherNotions.KirbyHandles.NormalForm.alike_passLeft`,
  `FurtherNotions.KirbyHandles.NormalForm.alike_passRight`: the steps between normal forms.
-/

open CategoryTheory MonoidalCategory
open FurtherNotions.AdjoinedStates FurtherNotions.KirbySteps FurtherNotions.RelativeHandlebody

namespace FurtherNotions.KirbyHandles.NormalForm

open Undotted

variable {s t : ℕ}

/-- The numbers of strands of the standing handles below the last one. -/
theorem rank_withStates_eq_sum (l : List ℕ) (n : ℕ) : (withStates legs (bundle (2 * s)) l).rank =
    2 * (s + ∑ i : Fin l.length, (n :: l).reverse.getD i 0) := by
  have h : ∑ i : Fin l.length, (n :: l).reverse.getD i 0 = l.sum := by
    rw [← List.sum_reverse, ← Fin.sum_univ_getElem, Fin.sum_univ_eq_sum_range
      (fun i => (n :: l).reverse.getD i 0), ← List.length_reverse,
      ← Fin.sum_univ_eq_sum_range (fun i => (n :: l).reverse.getD i 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.reverse_cons, List.getD_append _ _ _ _ i.2, List.getD_eq_getElem _ _ i.2]
  rw [rank_withStates, h, mul_add]

/-- The number of strands of the last standing handle. -/
theorem getD_reverse_cons (l : List ℕ) (n : ℕ) : (n :: l).reverse.getD l.length 0 = n := by
  simp

/-- **A strand passes the left foot of the last standing handle**, in front of it or behind it. -/
theorem alike_passLeft (l : List ℕ) (n : ℕ) (T : withStates legs (bundle (2 * s)) l ⊗
    (bundle 1 ⊗ (bundle n ⊗ bundle 1) ⊗ bundle n) ⟶ bundle (2 * t)) :
    Alike (s := s) (t := t)
      ⟨n :: l, ((ρ_ _).inv ≫ _ ◁ cupOne) ▷ legs n ≫ (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).hom ≫
        bundle 1 ◁ ((α_ _ _ _).inv ≫ (β_ (bundle 1) (bundle n)).hom ▷ bundle n)) ≫ T⟩
      ⟨n :: l, ((ρ_ _).inv ≫ _ ◁ cupOne) ▷ legs n ≫ (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).hom ≫
        bundle 1 ◁ ((α_ _ _ _).inv ≫ (β_ (bundle n) (bundle 1)).inv ▷ bundle n)) ≫ T⟩ := by
  obtain ⟨L, b, b', w, d, F, hc, hL, hb, hb', hw, h₁, h₂⟩ := exists_drawsClass_passLeft T
  obtain ⟨a, c, a', c', S, S', W, W', hS, hS', hW, hW', hWW'⟩ := exists_passLeft (m := l.length)
    (k := fun i => (n :: l).reverse.getD i 0) F hc (hL.trans (rank_withStates_eq_sum l n))
    (hb.trans (getD_reverse_cons l n).symm) (hb'.trans (getD_reverse_cons l n).symm) hw
  exact ⟨W, W', ⟨a, c, S, h₁.draws hS, hW⟩, ⟨a', c', S', h₂.draws hS', hW'⟩, .rel _ _ (.inl hWW')⟩

/-- **A strand passes the right foot of the last standing handle**, in front of it or behind it. -/
theorem alike_passRight (l : List ℕ) (n : ℕ) (T : withStates legs (bundle (2 * s)) l ⊗
    (bundle n ⊗ (bundle 1 ⊗ bundle n) ⊗ bundle 1) ⟶ bundle (2 * t)) :
    Alike (s := s) (t := t)
      ⟨n :: l, _ ◁ ((ρ_ (legs n)).inv ≫ legs n ◁ cupOne ≫ (α_ _ _ _).hom ≫
        bundle n ◁ ((α_ _ _ _).inv ≫ (β_ (bundle n) (bundle 1)).hom ▷ bundle 1)) ≫ T⟩
      ⟨n :: l, _ ◁ ((ρ_ (legs n)).inv ≫ legs n ◁ cupOne ≫ (α_ _ _ _).hom ≫
        bundle n ◁ ((α_ _ _ _).inv ≫ (β_ (bundle 1) (bundle n)).inv ▷ bundle 1)) ≫ T⟩ := by
  obtain ⟨L, b, b', w, d, F, hc, hL, hb, hb', hw, h₁, h₂⟩ := exists_drawsClass_passRight T
  obtain ⟨a, c, a', c', S, S', W, W', hS, hS', hW, hW', hWW'⟩ := exists_passRight (m := l.length)
    (k := fun i => (n :: l).reverse.getD i 0) F hc (hL.trans (rank_withStates_eq_sum l n))
    (hb.trans (getD_reverse_cons l n).symm) (hb'.trans (getD_reverse_cons l n).symm) hw
  exact ⟨W', W, ⟨a', c', S', h₁.draws hS', hW'⟩, ⟨a, c, S, h₂.draws hS, hW⟩,
    .symm _ _ (.rel _ _ (.inl hWW'))⟩

end FurtherNotions.KirbyHandles.NormalForm
