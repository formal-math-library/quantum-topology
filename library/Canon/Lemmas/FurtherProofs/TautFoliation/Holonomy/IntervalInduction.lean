/-
Induction along the intervals of a leaf order.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafOrder

/-!
# Induction along intervals

The intervals of a leaf order are real intervals.  So a property of intervals that passes to parts
and to unions holds for all of them if it holds for small intervals on both sides of every point.

## Main results

* `forall_lt_of_local`: the induction.
* `exists_of_not`: an interval without the property contains a point on one side of which no
  interval has it.
-/

open FurtherProofs.GraphManifold

namespace FurtherProofs.TautFoliation

variable {L : Type*} [PartialOrder L] [IsLeafOrder L] {P : L → L → Prop} {x y : L}

/-- A property of intervals that passes to parts and to unions holds for all of them if it holds for
small intervals on both sides of every point. -/
theorem forall_lt_of_local
    (hmono : ∀ {x x' y' y : L}, x ≤ x' → x' < y' → y' ≤ y → P x y → P x' y')
    (htrans : ∀ {x y z : L}, x < y → y < z → P x y → P y z → P x z)
    (hr : ∀ {p y : L}, p < y → ∃ v, p < v ∧ v ≤ y ∧ P p v)
    (hl : ∀ {x p : L}, x < p → ∃ u, x ≤ u ∧ u < p ∧ P u p) (h : x < y) : P x y := by
  obtain ⟨p, hp, hS⟩ := LeafOrder.exists_sup (x := x) (y := y)
    (S := {t ∈ Set.Icc x y | x < t → P x t}) ⟨x, ⟨le_rfl, h.le⟩, fun h => absurd h (lt_irrefl x)⟩
    (Set.sep_subset _ _)
  have hpS : x < p → P x p := fun hxp => by
    obtain ⟨u, hxu, hup, hu⟩ := hl hxp
    have hu' : u ∈ Set.Icc x y := ⟨hxu, hup.le.trans hp.2⟩
    have h1 := mt (hS u hu').2 hup.not_ge
    push Not at h1
    obtain ⟨a, ⟨ha, hxa⟩, hau⟩ := h1
    have hua : u < a := ((LeafOrder.cmp_of_mem_Icc ha hu').resolve_left hau).lt_of_ne
      fun e => hau e.ge
    obtain rfl | hxu := hxu.eq_or_lt
    · exact hu
    · exact htrans hxu hup (hmono le_rfl hxu hua.le (hxa (hxu.trans hua))) hu
  obtain rfl | hpy := hp.2.eq_or_lt
  · exact hpS h
  obtain ⟨v, hpv, hvy, hv⟩ := hr hpy
  refine absurd ((hS p hp).1 le_rfl v ⟨⟨hp.1.trans hpv.le, hvy⟩, fun hxv => ?_⟩) hpv.not_ge
  obtain rfl | hxp := hp.1.eq_or_lt
  · exact hv
  · exact htrans hxp hpv (hpS hxp) hv

/-- An interval without a property that passes to parts and to unions contains a point on one side
of which no interval has the property. -/
theorem exists_of_not
    (hmono : ∀ {x x' y' y : L}, x ≤ x' → x' < y' → y' ≤ y → P x y → P x' y')
    (htrans : ∀ {x y z : L}, x < y → y < z → P x y → P y z → P x z) (h : x < y) (hP : ¬ P x y) :
    (∃ p y, p < y ∧ ∀ v, p < v → v ≤ y → ¬ P p v) ∨
      ∃ x p, x < p ∧ ∀ u, x ≤ u → u < p → ¬ P u p := by
  by_contra! h'
  refine hP (forall_lt_of_local hmono htrans (fun {p y} hpy => ?_) (fun {x p} hxp => ?_) h)
  · exact h'.1 p y hpy
  · exact h'.2 x p hxp

end FurtherProofs.TautFoliation
