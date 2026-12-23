import Canon.Lemmas.Jacobi.Forest.SplitSumStack
import Canon.Lemmas.Jacobi.LegCount
import Canon.Lemmas.Jacobi.SplitMap
import Canon.Lemmas.Jacobi.SplitSumValues
import Canon.Lemmas.Jacobi.StrandChordDiagrams
import Mathlib.Tactic.Ring

/-!
# Removing a chord component

For two sites `a` and `b` the operator `∂_{ab}` sends a diagram to the sum, over its components
that are a single edge with one end at `a` and one at `b`, of the diagram without this component.
It is a split sum, so it is defined on every space of diagrams without link relations and commutes
with symmetrization; and it is a derivation for stacking.

## Main definitions and results

* `Jacobi.TangleSpace.chordCount`: the functional that is `1` on the chord from `a` to `b`.
* `Jacobi.TangleSpace.removeChord`: the operator.
* `Jacobi.TangleSpace.removeChord_stack`: it is a derivation.
* `Jacobi.TangleSpace.removeChord_symmetrizationAlong`: it commutes with symmetrization.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

section Ring

variable {k : Type*} [CommRing k] {S : Type} [Fintype S] [DecidableEq S] {κ : S → SiteKind}

/-- The numbers of feet of a chord from `a` to `b` at the sites. -/
def chordFeet (a b : S) : S → ℕ := fun s => (if s = a then 1 else 0) + if s = b then 1 else 0

/-- The functional that is `1` on the diagrams without trivalent vertices with the feet of one
chord from `a` to `b`, and `0` on the other diagrams. -/
def chordCount (k : Type*) [CommRing k] (κ : S → SiteKind) (a b : S) : TangleSpace k κ →ₗ[k] k :=
  legCount k κ fun n => if n = chordFeet a b then 1 else 0

/-- The count on a diagram tests for a single chord between the two sites. -/
theorem chordCount_of (a b : S) (D : TangleDiagram S) :
    chordCount k κ a b (of k κ D) =
      if Fintype.card D.V = 0 ∧ D.numLegs = chordFeet a b then 1 else 0 := by
  rw [chordCount, legCount_of, ← ite_and]

/-- The operator `∂_{ab}` that removes a component which is a chord from `a` to `b`, summed over
these components. -/
def removeChord (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk) (a b : S) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  splitMap hκ ((LinearMap.lsmul k (TangleSpace k κ)).comp (chordCount k κ a b))

/-- Removing a chord on a diagram is a split sum. -/
theorem removeChord_of (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk) (a b : S)
    (D : TangleDiagram S) :
    removeChord hκ a b (of k κ D) =
      splitSum ((LinearMap.lsmul k (TangleSpace k κ)).comp (chordCount k κ a b)) D :=
  splitMap_of hκ _ D

omit [DecidableEq S] in
/-- The numbers of legs at the sites add up to the number of legs. -/
theorem sum_numLegs_eq_card (D : TangleDiagram S) : ∑ s, D.numLegs s = Fintype.card D.L := by
  classical
  rw [← Finset.card_univ, show (Finset.univ : Finset D.L) =
      Finset.univ.biUnion fun s => (D.legs s).toFinset from
    (Finset.eq_univ_iff_forall.mpr fun l => by
      obtain ⟨s, hs⟩ := D.legs_cover l
      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, List.mem_toFinset.mpr hs⟩).symm,
    Finset.card_biUnion fun s _ t _ hst => List.disjoint_toFinset_iff_disjoint.mpr
      (D.legs_disjoint s t hst)]
  exact Finset.sum_congr rfl fun s _ => (List.toFinset_card_of_nodup (D.legs_nodup s)).symm

/-- A chord has two feet. -/
theorem sum_chordFeet (a b : S) : ∑ s, chordFeet a b s = 2 := by
  simp [chordFeet, Finset.sum_add_distrib]

omit [Fintype S] [DecidableEq S] in
/-- The number of legs of a diagram without trivalent vertices is even. -/
theorem two_dvd_card_legs (D : TangleDiagram S) (h : Fintype.card D.V = 0) :
    2 ∣ Fintype.card D.L := by
  have h' := D.two_dvd_card
  rwa [h, zero_add] at h'

omit [Fintype S] [DecidableEq S] in
/-- A diagram without legs has none at any site. -/
theorem numLegs_eq_zero_of_card (D : TangleDiagram S) (h : Fintype.card D.L = 0) (s : S) :
    D.numLegs s = 0 :=
  List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr fun l _ =>
    (Fintype.card_eq_zero_iff.mp h).elim l)

/-- The chord functional is a derivation for stacking at the character of the empty diagram. -/
theorem chordCount_stack (a b : S) (D E : TangleDiagram S) :
    chordCount k κ a b (of k κ (D.stack E)) =
      chordCount k κ a b (of k κ D) * vertexFree k κ 0 (of k κ E) +
        vertexFree k κ 0 (of k κ D) * chordCount k κ a b (of k κ E) := by
  have hV : Fintype.card (D.stack E).V = Fintype.card D.V + Fintype.card E.V := Fintype.card_sum
  have hn : (D.stack E).numLegs = fun s => D.numLegs s + E.numLegs s := funext fun s => by
    change ((D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr).length = _
    rw [List.length_append, List.length_map, List.length_map]
    rfl
  simp only [chordCount_of, vertexFree_of, hV, hn]
  by_cases hDE : Fintype.card D.V = 0 ∧ Fintype.card E.V = 0
  · obtain ⟨hD, hE⟩ := hDE
    by_cases hD0 : Fintype.card D.L = 0
    · have hne : D.numLegs ≠ chordFeet a b := fun e => by
        have := sum_numLegs_eq_card D
        rw [e, sum_chordFeet, hD0] at this
        exact absurd this (by decide)
      simp [hD, hE, hD0, hne, numLegs_eq_zero_of_card D hD0]
    · by_cases hE0 : Fintype.card E.L = 0
      · simp [hD, hE, hD0, hE0, numLegs_eq_zero_of_card E hE0]
      · have hne : (fun s => D.numLegs s + E.numLegs s) ≠ chordFeet a b := fun e => by
          have h2 := sum_chordFeet a b
          rw [← e, Finset.sum_add_distrib, sum_numLegs_eq_card, sum_numLegs_eq_card] at h2
          have := two_dvd_card_legs D hD
          have := two_dvd_card_legs E hE
          omega
        simp [hD, hE, hD0, hE0, hne]
  · rw [not_and_or] at hDE
    rcases hDE with h | h <;> simp [h]

omit [Fintype S] [DecidableEq S] in
/-- The split sum against the character of the empty diagram returns the diagram, with the
pairs of colourings of a stack. -/
theorem sum_splitTerm_counit (D : TangleDiagram S) :
    (∑ c : D.V ⊕ D.L → Fin 2, if h : D.IsNodeColoring c then
      vertexFree k κ 0 (of k κ (D.part c h 0)) • of k κ (D.part c h 1) else 0) = of k κ D :=
  splitSum_vertexFree_smul D

/-- The removal as a sum over colourings of the components. -/
theorem sum_splitTerm_removeChord (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk) (a b : S)
    (D : TangleDiagram S) :
    (∑ c : D.V ⊕ D.L → Fin 2, if h : D.IsNodeColoring c then
      chordCount k κ a b (of k κ (D.part c h 0)) • of k κ (D.part c h 1) else 0) =
      removeChord hκ a b (of k κ D) :=
  (removeChord_of hκ a b D).symm

/-- **Removing a chord is a derivation for stacking.** -/
theorem removeChord_stack (hfree : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)
    (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk) (a b : S) (x y : TangleSpace k κ) :
    removeChord hκ a b (stack k κ hfree x y) =
      stack k κ hfree (removeChord hκ a b x) y + stack k κ hfree x (removeChord hκ a b y) := by
  induction x using induction_on with
  | h0 => simp
  | hadd x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, hx, hx']
    abel
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_add]
  | hof D =>
    induction y using induction_on with
    | h0 => simp
    | hadd y y' hy hy' =>
      simp only [map_add, hy, hy']
      abel
    | hsmul r y hy => simp only [map_smul, hy, smul_add]
    | hof E =>
      rw [stack_of_of, removeChord_of, splitSum_stack, ← sum_splitTerm_removeChord hκ a b D,
        ← sum_splitTerm_removeChord hκ a b E]
      conv_rhs => arg 1; rw [← sum_splitTerm_counit (k := k) (κ := κ) E]
      conv_rhs => arg 2; rw [← sum_splitTerm_counit (k := k) (κ := κ) D]
      simp only [map_sum, LinearMap.sum_apply]
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : D.IsNodeColoring c
      · by_cases he : E.IsNodeColoring e
        · rw [dif_pos ⟨hc, he⟩, dif_pos hc, dif_pos he, dif_pos hc, dif_pos he,
            LinearMap.comp_apply, LinearMap.lsmul_apply, chordCount_stack]
          simp only [map_smul, LinearMap.smul_apply, stack_of_of, smul_smul, add_smul]
          rw [← add_smul, ← add_smul]
          congr 1
          ring
        · rw [dif_neg fun h => he h.2]
          simp [he]
      · rw [dif_neg fun h => hc h.1]
        simp [hc]

/-- Removing a chord kills the empty diagram. -/
theorem removeChord_of_empty (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk) (a b : S) :
    removeChord hκ a b (of k κ (TangleDiagram.empty S)) = 0 := by
  have h : (TangleDiagram.empty S).numLegs ≠ chordFeet a b := fun e => by
    have := congrFun e a
    simp [chordFeet, TangleDiagram.numLegs, TangleDiagram.empty] at this
    omega
  rw [removeChord_of, splitSum_empty, LinearMap.comp_apply, LinearMap.lsmul_apply, chordCount_of,
    if_neg fun hh => h hh.2, zero_smul]

end Ring

section Field

variable {k : Type*} [Field k] [CharZero k] {S : Type} [Fintype S] [DecidableEq S]
  {κ κ' : S → SiteKind}

/-- The chord functional does not change under symmetrization. -/
theorem chordCount_symmetrizationAlong (l : List S) (hl : l.Nodup)
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) (a b : S) (x : TangleSpace k κ) :
    chordCount k κ' a b (symmetrizationAlong k l κ κ' hl h hκ x) = chordCount k κ a b x := by
  refine LinearMap.congr_fun
    (f := (chordCount k κ' a b).comp (symmetrizationAlong k l κ κ' hl h hκ))
    (hom_ext fun D => ?_) x
  have e := reorderingSum_eq hl h hκ (fun n => ((n.factorial : k))⁻¹) D
  have hs : reorderingScalar l (fun n => ((n.factorial : k))⁻¹) D = 1 := by
    unfold reorderingScalar
    rw [← List.prod_map_mul]
    refine List.prod_eq_one fun y hy => ?_
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hy
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [hs, one_smul] at e
  rw [LinearMap.comp_apply, ← e, reorderingSum, map_smul, map_list_sum, List.map_map]
  have h1 : ∀ E ∈ D.reorderings l,
      (⇑(chordCount k κ' a b) ∘ fun E => of k κ' E) E = chordCount k κ a b (of k κ D) := by
    intro E hE
    rw [Function.comp, chordCount_of, chordCount_of, (card_of_mem_reorderings hE).1,
      funext (numLegs_of_mem_reorderings hE)]
  rw [sum_map_reorderings_eq_nsmul D _ _ _ h1, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    Nat.cast_list_prod, List.map_map]
  refine (congrArg (· • _) ?_).trans (one_smul k _)
  exact hs

/-- **Removing a chord commutes with symmetrization.** -/
theorem removeChord_symmetrizationAlong (l : List S) (hl : l.Nodup)
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk)
    (hno' : ∀ t, κ' t ≠ SiteKind.circledAsterisk) (a b : S) (x : TangleSpace k κ) :
    removeChord hno' a b (symmetrizationAlong k l κ κ' hl h hκ x) =
      symmetrizationAlong k l κ κ' hl h hκ (removeChord hno a b x) := by
  rw [removeChord, splitMap_symmetrizationAlong l hl h hκ hno hno', removeChord, map_splitMap]
  refine LinearMap.congr_fun (congrArg (splitMap hno) (LinearMap.ext₂ fun y z => ?_)) x
  rw [LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.lsmul_apply,
    chordCount_symmetrizationAlong, LinearMap.compr₂_apply, LinearMap.comp_apply,
    LinearMap.lsmul_apply, map_smul]

end Field

end TangleSpace

end Jacobi
