import Canon.Lemmas.Jacobi.TwoLeggedPart.Sheets
import Canon.Published3.Jacobi.ConnectedCabling

/-!
# Two sheets over a strand

The operation that puts the legs of an interval on two parallels and joins the parallels end to end
is the connected cabling with two sheets.

## Main results

* `Published3.Links.TwoSheets.sheetMap_eq`: the two operations are equal.
-/

namespace Published3.Links.TwoSheets

open Jacobi Jacobi.TangleSpace

/-- Sorting a list by a set is sorting it by its indicator function. -/
theorem sheetSort_eq {α : Type*} [DecidableEq α] (T : Finset α) (l : List α) :
    l.sheetSort T = lapSort (fun a => if a ∈ T then (1 : Fin 2) else 0) l := by
  have e : List.finRange 2 = [0, 1] := rfl
  rw [lapSort, e]
  simp [List.sheetSort]

/-- **The operation `ψ²` at an interval** is the connected cabling with two sheets. -/
theorem sheetMap_eq {k : Type*} [CommRing k] {S : Type} [DecidableEq S] {κ : S → SiteKind} {s : S}
    (hs : κ s = SiteKind.interval) (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) :
    sheetMap k κ s hs hno = connectedCabling k κ s (Or.inl hs) 2 := by
  refine LinearMap.ext fun x => ?_
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]
  | hof D =>
    refine (sheetMap_of hs hno D).trans (Eq.trans ?_ (lift_of _ _ _ _ _ _ D).symm)
    refine Finset.sum_nbij' (fun T a => if a ∈ T then 1 else 0)
      (fun f => Finset.univ.filter fun a => f a = 1) (fun T hT => ?_) (fun f hf => ?_)
      (fun T _ => ?_) (fun f _ => ?_)
      fun T _ => congrArg (fun l => of k κ (D.setLegs s l)) (sheetSort_eq T _)
    · rw [Finset.mem_powerset] at hT
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a ha =>
        if_neg fun h => ha (List.mem_toFinset.1 (hT h))⟩
    · rw [Finset.mem_powerset]
      intro a ha
      by_contra h
      have h0 := (Finset.mem_filter.1 hf).2 a fun h' => h (List.mem_toFinset.2 h')
      rw [(Finset.mem_filter.1 ha).2] at h0
      exact one_ne_zero h0
    · ext a
      simp
    · funext a
      rcases Fin.exists_fin_two.1 ⟨f a, rfl⟩ with h | h <;> simp [h]

end Published3.Links.TwoSheets
