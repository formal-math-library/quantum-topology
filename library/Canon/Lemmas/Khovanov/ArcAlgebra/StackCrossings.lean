/-
The sets of crossings of a stacked code and the numbers of crossings in its shifts.
-/
import Canon.Khovanov.ArcAlgebra.Compose
import Canon.Khovanov.ArcAlgebra.TangleComplex
import Mathlib.Data.Finset.Sum

/-!
# The crossings of stacked codes

A set of crossings of a stacked code is a set of crossings of the upper code together with a set
of crossings of the lower one.  The resolution at it restricts to the two resolutions, the
crossings of the upper code come first in the signs of the cube, and the numbers of crossings at
which a resolution respects the orientation add up.

## Main definitions and results

* `KhovanovArc.stackSet L₂ L₁`: the set of crossings of the stack.
* `KhovanovArc.stackSetEquiv`: every set of crossings of the stack is one of these, uniquely.
* `KhovanovArc.xCount_stack`, `KhovanovArc.yCount_stack`: the shifts add up.
-/

open TangleB

namespace KhovanovArc

variable {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)}

/-- Every set of crossings of the stack comes from exactly one pair of sets. -/
def stackSetEquiv :
    Finset D₂.Crossing × Finset D₁.Crossing ≃ Finset (D₂.stack D₁).Crossing :=
  Finset.sumEquiv.symm.toEquiv.trans finSumFinEquiv.finsetCongr

/-- The crossings of a set of the upper code and of a set of the lower code, as crossings of the
stack. -/
abbrev stackSet (L₂ : Finset D₂.Crossing) (L₁ : Finset D₁.Crossing) :
    Finset (D₂.stack D₁).Crossing :=
  stackSetEquiv (L₂, L₁)

variable (L₂ : Finset D₂.Crossing) (L₁ : Finset D₁.Crossing)

/-- A crossing of the upper code is in the set of the stack when it is in the upper set. -/
theorem castAdd_mem_stackSet {l : D₂.Crossing} :
    (Fin.castAdd D₁.numCrossings l : (D₂.stack D₁).Crossing) ∈ stackSet L₂ L₁ ↔ l ∈ L₂ :=
  Finset.mem_map_equiv.trans (by simp)

/-- A crossing of the lower code is in the set of the stack when it is in the lower set. -/
theorem natAdd_mem_stackSet {r : D₁.Crossing} :
    (Fin.natAdd D₂.numCrossings r : (D₂.stack D₁).Crossing) ∈ stackSet L₂ L₁ ↔ r ∈ L₁ :=
  Finset.mem_map_equiv.trans (by simp)

/-- The sets of crossings of the two codes add their sizes. -/
theorem card_stackSet : (stackSet L₂ L₁).card = L₂.card + L₁.card :=
  (Finset.card_map _).trans (Finset.card_disjSum _ _)

/-- The resolution at the set of the stack restricts to the resolutions at the two sets. -/
theorem resolutionAt_stackSet :
    resolutionAt (D₂.stack D₁) (stackSet L₂ L₁) =
      Fin.append (resolutionAt D₂ L₂) (resolutionAt D₁ L₁) := by
  funext c
  induction c using Fin.addCases with
  | left l =>
    exact (decide_eq_decide.2 (castAdd_mem_stackSet L₂ L₁)).trans (Fin.append_left (resolutionAt D₂ L₂) (resolutionAt D₁ L₁) l).symm
  | right r =>
    exact (decide_eq_decide.2 (natAdd_mem_stackSet L₂ L₁)).trans
      (Fin.append_right (resolutionAt D₂ L₂) (resolutionAt D₁ L₁) r).symm

/-- A set of the stack whose resolution restricts to two resolutions is the set of the two. -/
theorem eq_stackSet_of_resolutionAt {L : Finset (D₂.stack D₁).Crossing}
    (h : resolutionAt (D₂.stack D₁) L = Fin.append (resolutionAt D₂ L₂) (resolutionAt D₁ L₁)) :
    L = stackSet L₂ L₁ :=
  Finset.ext fun c => decide_eq_decide.1 (congrFun (h.trans (resolutionAt_stackSet L₂ L₁).symm) c)

/-- Adding a crossing of the upper code to the set of the stack. -/
theorem insert_castAdd_stackSet (l : D₂.Crossing) :
    insert (Fin.castAdd D₁.numCrossings l : (D₂.stack D₁).Crossing) (stackSet L₂ L₁) =
      stackSet (insert l L₂) L₁ := by
  ext c
  induction c using Fin.addCases with
  | left a =>
    exact (Finset.mem_insert.trans (or_congr (Fin.castAdd_injective _ _).eq_iff
      (castAdd_mem_stackSet L₂ L₁))).trans
        (Finset.mem_insert.symm.trans (castAdd_mem_stackSet _ _).symm)
  | right a =>
    refine (Finset.mem_insert.trans (or_iff_right fun h => ?_)).trans
      ((natAdd_mem_stackSet L₂ L₁).trans (natAdd_mem_stackSet _ _).symm)
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    have := l.2
    omega

/-- Adding a crossing of the lower code to the set of the stack. -/
theorem insert_natAdd_stackSet (r : D₁.Crossing) :
    insert (Fin.natAdd D₂.numCrossings r : (D₂.stack D₁).Crossing) (stackSet L₂ L₁) =
      stackSet L₂ (insert r L₁) := by
  ext c
  induction c using Fin.addCases with
  | left a =>
    refine (Finset.mem_insert.trans (or_iff_right fun h => ?_)).trans
      ((castAdd_mem_stackSet L₂ L₁).trans (castAdd_mem_stackSet _ _).symm)
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    have := a.2
    omega
  | right a =>
    exact (Finset.mem_insert.trans (or_congr (Fin.natAdd_injective _ _).eq_iff
      (natAdd_mem_stackSet L₂ L₁))).trans
        (Finset.mem_insert.symm.trans (natAdd_mem_stackSet _ _).symm)

/-- The sign of an edge of an upper crossing is its sign in the cube of the upper code. -/
theorem cubeSign_stackSet_castAdd (l : D₂.Crossing) :
    cubeSign (D₂.stack D₁) (stackSet L₂ L₁) (Fin.castAdd D₁.numCrossings l) =
      cubeSign D₂ L₂ l := by
  have h : (stackSet L₂ L₁).filter (· < Fin.castAdd D₁.numCrossings l) =
      stackSet (L₂.filter (· < l)) (∅ : Finset D₁.Crossing) := by
    ext c
    induction c using Fin.addCases with
    | left a =>
      refine Finset.mem_filter.trans (Iff.trans ?_ (castAdd_mem_stackSet _ _).symm)
      exact (and_congr (castAdd_mem_stackSet L₂ L₁) Iff.rfl).trans
        (Finset.mem_filter (s := L₂) (p := (· < l)) (a := a)).symm
    | right a =>
      refine Finset.mem_filter.trans (Iff.trans ?_ (natAdd_mem_stackSet _ _).symm)
      refine iff_of_false (fun hh => ?_) (Finset.notMem_empty a)
      have := Fin.lt_def.1 hh.2
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      have := l.2
      omega
  refine (congrArg (fun s : Finset (D₂.stack D₁).Crossing => (-1 : ℤ) ^ s.card) h).trans ?_
  show (-1 : ℤ) ^ (stackSet (L₂.filter (· < l)) (∅ : Finset D₁.Crossing)).card = _
  rw [card_stackSet, Finset.card_empty, add_zero]
  rfl

/-- The sign of an edge of a lower crossing is its sign in the cube of the lower code times minus
one to the number of upper crossings. -/
theorem cubeSign_stackSet_natAdd (r : D₁.Crossing) :
    cubeSign (D₂.stack D₁) (stackSet L₂ L₁) (Fin.natAdd D₂.numCrossings r) =
      (-1) ^ L₂.card * cubeSign D₁ L₁ r := by
  have h : (stackSet L₂ L₁).filter (· < Fin.natAdd D₂.numCrossings r) =
      stackSet L₂ (L₁.filter (· < r)) := by
    ext c
    induction c using Fin.addCases with
    | left a =>
      refine Finset.mem_filter.trans (Iff.trans ?_ (castAdd_mem_stackSet _ _).symm)
      refine (and_iff_left ?_).trans (castAdd_mem_stackSet L₂ L₁)
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]
      have := a.2
      omega
    | right a =>
      refine Finset.mem_filter.trans (Iff.trans ?_ (natAdd_mem_stackSet _ _).symm)
      refine (and_congr (natAdd_mem_stackSet L₂ L₁) ?_).trans Finset.mem_filter.symm
      simp only [Fin.lt_def, Fin.val_natAdd]
      omega
  refine (congrArg (fun s : Finset (D₂.stack D₁).Crossing => (-1 : ℤ) ^ s.card) h).trans ?_
  show (-1 : ℤ) ^ (stackSet L₂ (L₁.filter (· < r))).card = _
  rw [card_stackSet, pow_add]
  rfl

/-- The crossings of the stack at which a resolution respects the orientation are those of the
two codes. -/
theorem card_smooth_eq_stack {o₂ : D₂.Orientation} {o₁ : D₁.Orientation}
    (h : ∀ j, o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j))) (b : Bool) :
    (Finset.univ.filter fun c : (D₂.stack D₁).Crossing => ∀ i : ZMod 4,
      (o₂.stack o₁ h).out (Sum.inl ((D₂.stack D₁).smooth (fun _ => b) (c, i))) =
        !(o₂.stack o₁ h).out (Sum.inl (c, i))).card =
      (Finset.univ.filter fun c : D₂.Crossing => ∀ i : ZMod 4,
        o₂.out (Sum.inl (D₂.smooth (fun _ => b) (c, i))) = !o₂.out (Sum.inl (c, i))).card +
      (Finset.univ.filter fun c : D₁.Crossing => ∀ i : ZMod 4,
        o₁.out (Sum.inl (D₁.smooth (fun _ => b) (c, i))) = !o₁.out (Sum.inl (c, i))).card := by
  refine (congrArg Finset.card (Finset.ext fun c => ?_)).trans (card_stackSet _ _)
  have hs : (fun _ => b : (D₂.stack D₁).State) =
      Fin.append (fun _ => b : D₂.State) (fun _ => b : D₁.State) := by
    funext a
    induction a using Fin.addCases with
    | left l => exact (Fin.append_left (fun _ => b : D₂.State) (fun _ => b : D₁.State) l).symm
    | right r => exact (Fin.append_right (fun _ => b : D₂.State) (fun _ => b : D₁.State) r).symm
  induction c using Fin.addCases with
  | left l =>
    refine Iff.trans ?_ (castAdd_mem_stackSet _ _).symm
    refine Iff.trans (Finset.mem_filter_univ _) (Iff.trans ?_ (Finset.mem_filter_univ _).symm)
    refine forall_congr' fun i => iff_of_eq (congrArg₂ (· = ·) ?_ (congrArg (!·) ?_))
    · rw [hs]
      exact congrArg (Sum.elim o₁.out o₂.out) (stackIncl_smooth_castAdd _ _ l i)
    · exact congrArg (Sum.elim o₁.out o₂.out) (PD.stackIncl_castAdd D₂ D₁ l i)
  | right r =>
    refine Iff.trans ?_ (natAdd_mem_stackSet _ _).symm
    refine Iff.trans (Finset.mem_filter_univ _) (Iff.trans ?_ (Finset.mem_filter_univ _).symm)
    refine forall_congr' fun i => iff_of_eq (congrArg₂ (· = ·) ?_ (congrArg (!·) ?_))
    · rw [hs]
      exact congrArg (Sum.elim o₁.out o₂.out) (stackIncl_smooth_natAdd _ _ r i)
    · exact congrArg (Sum.elim o₁.out o₂.out) (PD.stackIncl_natAdd D₂ D₁ r i)

/-- The numbers `x` of the two codes add up to that of the stack. -/
theorem xCount_stack {o₂ : D₂.Orientation} {o₁ : D₁.Orientation}
    (h : ∀ j, o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j))) :
    (D₂.stack D₁).xCount (o₂.stack o₁ h) = D₂.xCount o₂ + D₁.xCount o₁ :=
  card_smooth_eq_stack h true

/-- The numbers `y` of the two codes add up to that of the stack. -/
theorem yCount_stack {o₂ : D₂.Orientation} {o₁ : D₁.Orientation}
    (h : ∀ j, o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j))) :
    (D₂.stack D₁).yCount (o₂.stack o₁ h) = D₂.yCount o₂ + D₁.yCount o₁ :=
  card_smooth_eq_stack h false

end KhovanovArc
