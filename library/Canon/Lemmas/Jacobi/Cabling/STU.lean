import Canon.Lemmas.Jacobi.Cabling.Cable
import Canon.Lemmas.Jacobi.TangleSpace
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The sum of the cables respects the STU relation

The sum of the cables of a Jacobi diagram on the circle over all lifts of its legs to the `n`
sheets of the connected `n`-fold cover satisfies the STU relation of the circle: for two
neighbouring legs `p`, `q`, the sum for the diagram in which `q` is merged into `p` is the
difference of the sums for the diagram and for the diagram in which `p` and `q` are exchanged.
A lift that puts `p` and `q` on different sheets gives the same cable for the two diagrams; a
lift that puts them on one sheet keeps them neighbours, and there the relation is the STU
relation of the cable.
-/

namespace Jacobi

section lapSort

variable {α β : Type*} {n : ℕ}

/-- Sorting a renamed list by laps: rename the list sorted by the laps of the new names. -/
theorem lapSort_stu_map (f : α → Fin n) (σ : α → α) (l : List α) :
    lapSort f (l.map σ) = (lapSort (f ∘ σ) l).map σ := by
  unfold lapSort
  rw [List.map_flatMap]
  refine List.flatMap_congr fun j _ => ?_
  rw [List.filter_map]
  rfl

/-- Sorting by laps commutes with dropping entries, when the laps of the entries that are kept
do not change. -/
theorem lapSort_stu_filterMap (f : α → Fin n) (g : β → Fin n) (φ : α → Option β)
    (h : ∀ a b, φ a = some b → g b = f a) (l : List α) :
    lapSort g (l.filterMap φ) = (lapSort f l).filterMap φ := by
  unfold lapSort
  rw [List.filterMap_flatMap]
  refine List.flatMap_congr fun j _ => ?_
  rw [List.filter_filterMap, List.filterMap_filter]
  refine List.filterMap_congr fun a _ => ?_
  cases hφ : φ a with
  | none => simp
  | some b => simp [Option.filter, h a b hφ]

/-- Two neighbours on different laps may be exchanged before the list is sorted by laps. -/
theorem lapSort_stu_of_ne (f : α → Fin n) {p q : α} (h : f p ≠ f q) (l₁ l₂ : List α) :
    lapSort f (l₁ ++ p :: q :: l₂) = lapSort f (l₁ ++ q :: p :: l₂) := by
  unfold lapSort
  refine List.flatMap_congr fun j _ => ?_
  rw [List.filter_append, List.filter_append]
  congr 1
  by_cases hp : f p = j
  · have hq : ¬ f q = j := fun hq => h (hp.trans hq.symm)
    simp [hp, hq]
  · by_cases hq : f q = j <;> simp [hp, hq]

/-- Two neighbours on the same lap are still neighbours once the list is sorted by laps. -/
theorem lapSort_stu_of_eq (f : α → Fin n) {p q : α} (h : f p = f q) (l₁ l₂ : List α) :
    ∃ A B, lapSort f (l₁ ++ p :: q :: l₂) = A ++ p :: q :: B := by
  have key : ∀ js : List (Fin n), f p ∈ js →
      ∃ A B, js.flatMap (fun j => (l₁ ++ p :: q :: l₂).filter fun a => f a = j)
        = A ++ p :: q :: B := by
    intro js
    induction js with
    | nil => exact fun hmem => absurd hmem List.not_mem_nil
    | cons j js ih =>
      intro hmem
      by_cases hj : f p = j
      · refine ⟨l₁.filter (fun a => f a = j), l₂.filter (fun a => f a = j) ++
          js.flatMap (fun j => (l₁ ++ p :: q :: l₂).filter fun a => f a = j), ?_⟩
        rw [List.flatMap_cons, List.filter_append,
          List.filter_cons_of_pos (by simpa using hj),
          List.filter_cons_of_pos (by simpa using h ▸ hj), List.append_assoc]
        rfl
      · obtain ⟨A, B, hAB⟩ := ih ((List.mem_cons.mp hmem).resolve_left hj)
        exact ⟨_ ++ A, B, by rw [List.flatMap_cons, hAB, List.append_assoc]⟩
  exact key (List.finRange n) (List.mem_finRange _)

end lapSort

namespace TangleSpace

open TangleDiagram

/-- The sum of the cables respects the STU relation of the circle: for two neighbouring legs
`p`, `q` of a diagram on the circle, the sum of the cables of the diagram in which `q` is merged
into `p` is the sum of the cables of the diagram less the sum of the cables of the diagram in
which `p` and `q` are exchanged. -/
theorem cableSum_stu (k : Type*) [CommRing k] (n : ℕ) (D : TangleDiagram Unit)
    (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q) (hl : D.legs () = l₁ ++ p :: q :: l₂) :
    ∑ f : (D.fuse p q hpq).L → Fin n,
        TangleSpace.of k (fun _ : Unit => SiteKind.circle) ((D.fuse p q hpq).cable f) =
      ∑ f : D.L → Fin n, TangleSpace.of k (fun _ : Unit => SiteKind.circle) (D.cable f) -
        ∑ f : D.L → Fin n, TangleSpace.of k (fun _ : Unit => SiteKind.circle)
          ((D.permLegs (Equiv.swap p q)).cable f) := by
  classical
  have hnd : (l₁ ++ p :: q :: l₂).Nodup := hl ▸ D.legs_nodup ()
  -- the exchange of `p` and `q` in the list of the legs
  have hmap : (D.legs ()).map (Equiv.swap p q) = l₁ ++ q :: p :: l₂ := by
    have ha : ∀ x ∈ l₁, Equiv.swap p q x = x := by
      intro x hx
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
      · rintro rfl
        exact (List.nodup_append.mp hnd).2.2 x hx x (by simp) rfl
      · rintro rfl
        exact (List.nodup_append.mp hnd).2.2 x hx x (by simp) rfl
    have hb : ∀ x ∈ l₂, Equiv.swap p q x = x := by
      intro x hx
      have hnd' := (List.nodup_append.mp hnd).2.1
      rw [List.nodup_cons, List.nodup_cons] at hnd'
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
      · rintro rfl
        exact hnd'.1 (List.mem_cons_of_mem _ hx)
      · rintro rfl
        exact hnd'.2.1 hx
    rw [hl, List.map_append, List.map_cons, List.map_cons, Equiv.swap_apply_left,
      Equiv.swap_apply_right, map_eq_self ha, map_eq_self hb]
  -- the terms of the two sums on the right, lift by lift
  have key : ∀ f : D.L → Fin n,
      of k (fun _ : Unit => SiteKind.circle) (D.cable f)
        - of k (fun _ : Unit => SiteKind.circle) ((D.permLegs (Equiv.swap p q)).cable f)
      = if f q = f p then
          of k (fun _ : Unit => SiteKind.circle) ((D.fuse p q hpq).cable fun j => f j.1)
        else 0 := by
    intro f
    by_cases hf : f q = f p
    · rw [if_pos hf]
      -- the two legs lie on one sheet: STU for the cable
      have hσ : f ∘ ⇑(Equiv.swap p q) = f := by
        funext x
        by_cases hxp : x = p
        · rw [hxp, Function.comp_apply, Equiv.swap_apply_left, hf]
        · by_cases hxq : x = q
          · rw [hxq, Function.comp_apply, Equiv.swap_apply_right, hf]
          · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hxp hxq]
      have e1 : (D.permLegs (Equiv.swap p q)).cable f
          = (D.cable f).permLegs (Equiv.swap p q) := by
        have h1 : lapSort f ((D.permLegs (Equiv.swap p q)).legs ())
            = (lapSort f (D.legs ())).map (Equiv.swap p q) := by
          change lapSort f ((D.legs ()).map (Equiv.swap p q)) = _
          rw [lapSort_stu_map, hσ]
        exact (congrArg ((D.permLegs (Equiv.swap p q)).setLegs ()) h1).trans
          (setLegs_permLegs D () _ _)
      obtain ⟨A, B, hAB⟩ := lapSort_stu_of_eq f hf.symm l₁ l₂
      have hlegs : (D.cable f).legs () = A ++ p :: q :: B := by
        rw [cable_legs, hl, hAB]
      have e2 : (D.cable f).fuse p q hpq = (D.fuse p q hpq).cable fun j => f j.1 := by
        have h2 : lapSort (fun j : {l : D.L // l ≠ q} => f j.1)
              ((D.legs ()).filterMap (D.keepLeg q))
            = (lapSort f (D.legs ())).filterMap (D.keepLeg q) :=
          lapSort_stu_filterMap f _ (D.keepLeg q) (fun a b hab => by
            unfold keepLeg at hab
            split_ifs at hab with ha
            rw [← Option.some.inj hab]) _
        unfold cable
        rw [setLegs_fuse D () (lapSort_perm f _) p q hpq]
        exact congrArg ((D.fuse p q hpq).setLegs ()) h2.symm
      rw [e1, ← e2]
      exact (of_stu (D.cable f) hpq (Or.inr rfl) hlegs).symm
    · rw [if_neg hf]
      -- the two legs lie on different sheets: the two cables are the same diagram
      have h1 : lapSort f ((D.permLegs (Equiv.swap p q)).legs ()) = lapSort f (D.legs ()) := by
        change lapSort f ((D.legs ()).map (Equiv.swap p q)) = _
        rw [hmap, hl]
        exact (lapSort_stu_of_ne f (fun h => hf h.symm) l₁ l₂).symm
      have hperm : ((D.legs ()).map (Equiv.swap p q)).Perm (D.legs ()) := by
        rw [hmap, hl]
        exact (List.Perm.swap p q l₂).append_left l₁
      have e : (D.permLegs (Equiv.swap p q)).cable f = D.cable f := by
        refine (congrArg ((D.permLegs (Equiv.swap p q)).setLegs ()) h1).trans ?_
        refine mk_legs_congr _ (funext fun t => ?_) ..
        cases t
        rw [Function.update_self, Function.update_self,
          D.reorder_of_perm (lapSort_perm f _)]
        exact (D.permLegs (Equiv.swap p q)).reorder_of_perm
          ((lapSort_perm f _).trans hperm.symm)
      rw [e, sub_self]
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun f _ => key f]
  -- the lifts that put `p` and `q` on one sheet are the lifts of the legs of the merged diagram
  refine Eq.symm ((Fintype.sum_equiv
    (Equiv.piSplitAt q fun _ => Fin n : (D.L → Fin n) ≃ Fin n × ((D.fuse p q hpq).L → Fin n)) _
    (fun x : Fin n × ((D.fuse p q hpq).L → Fin n) =>
      if x.1 = x.2 (⟨p, hpq⟩ : {l : D.L // l ≠ q}) then
        of k (fun _ : Unit => SiteKind.circle) ((D.fuse p q hpq).cable x.2)
      else 0) (fun f => rfl)).trans ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ (g (⟨p, hpq⟩ : {l : D.L // l ≠ q})) fun _ =>
    of k (fun _ : Unit => SiteKind.circle) ((D.fuse p q hpq).cable g), if_pos (Finset.mem_univ _)]

end TangleSpace

end Jacobi
