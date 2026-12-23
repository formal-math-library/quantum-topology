/-
The type D structure of a diagram as the type A module twisted by the chord steps.
-/
import Canon.Lemmas.BorderedFloer.CountModule.Module
import Canon.Lemmas.BorderedFloer.ModuleCategory.TypeD
import Canon.Lemmas.FloerTheory.BorderedTwist.Monotone
import Mathlib.Data.Set.Finite.List

/-!
# From counts along steps to type D structures

When the counted sequences of single chords are paths of steps, summing the operations of
`CFA(H, J)` over the steps gives the coefficients of `CFD(H, J)`.

## Main results

* `FloerTheory.BorderedTwist.isTypeDStructure_module`: the twisted module is `CFD(H, J)`.
* `FloerTheory.BorderedTwist.isHomotopyEquivalent_typeD`: equivalent type A modules give equivalent
  type D structures.
-/

open Finset

namespace FloerTheory.BorderedTwist

open BorderedFloer BorderedFloer.MatchedAlgebra BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The steps follow one another from the pairs `s`. -/
def IsChained : Finset (Fin (2 * k)) → List (Step Z) → Prop
  | _, [] => True
  | s, p :: l => p.1.2 = s ∧ IsChained (pairsAfter Z s {p.1.1}) l

open Classical in
/-- The coefficient of the first element of a step. -/
theorem coeffAt_step (p : Step Z) (s : Finset (Fin (2 * k)))
    (ρ : Finset (Fin (4 * k) × Fin (4 * k))) :
    ((chordSteps Z).left p).coeffAt s ρ = if s = p.1.2 ∧ ρ = {p.1.1} then 1 else 0 := by
  rw [coeffAt_idempotent_mul, coeffAt_chordElement, ← ite_and]
  refine if_congr ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩ rfl rfl
  exact (hasSection_singleton_iff p.2.1).2
    ⟨h.1 ▸ p.2.2.1, fun e => p.2.2.2 (h.1 ▸ mem_of_mem_erase e)⟩

open Classical in
/-- Steps as inputs select their chords. -/
theorem inputProduct_steps :
    ∀ (l : List (Step Z)) (s : Finset (Fin (2 * k)))
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))),
      inputProduct Z s (l.map (chordSteps Z).left) ρs =
        if IsChained s l ∧ ρs = l.map (fun p => {p.1.1}) then 1 else 0
  | [], _, [] => by simp [inputProduct, IsChained]
  | [], _, _ :: _ => by simp [inputProduct]
  | _ :: _, _, [] => by simp [inputProduct]
  | p :: l, s, ρ :: ρs => by
    rw [List.map_cons, inputProduct, coeffAt_step, inputProduct_steps l]
    by_cases hp : s = p.1.2 ∧ ρ = {p.1.1}
    · obtain ⟨rfl, rfl⟩ := hp
      simp [occupiedAfter, pairsAfter, IsChained]
    · rw [if_neg hp, zero_mul, if_neg]
      rintro ⟨⟨h, -⟩, e⟩
      exact hp ⟨h.symm, (List.cons_eq_cons.1 e).1⟩

variable {H : AnalyticBorderedDiagram Z} {J : H.StructureFamily}

open Classical in
/-- On steps the type A operation is the count of the chords. -/
theorem typeAOperation_steps (l : List (Step Z)) (x y : H.Generator) :
    H.typeAOperation J x (l.map (chordSteps Z).left) y =
      if IsChained (H.occupied x) l then H.curveCount J x y (l.map fun p => {p.1.1}) else 0 := by
  rw [typeAOperation_eq]
  have hfirst : (if h : (l.map (chordSteps Z).left).length = 1 ∧ x = y then
      ((l.map (chordSteps Z).left)[0]'(by omega)).coeffAt (H.occupied x) ∅ else 0) = 0 := by
    split_ifs with h
    · rw [List.getElem_map, coeffAt_step, if_neg fun h => singleton_ne_empty _ h.2.symm]
    · rfl
  rw [hfirst, zero_add, chordSum, Finset.sum_congr rfl fun ρ _ => by
    rw [inputProduct_steps, mul_ite, mul_one, mul_zero]]
  by_cases hl : IsChained (H.occupied x) l
  swap
  · simp [hl]
  have hlen : (l.map fun p : Step Z => ({p.1.1} : Finset (Fin (4 * k) × Fin (4 * k)))).length =
      (l.map (chordSteps Z).left).length := by simp
  set ρ₀ : Fin (l.map (chordSteps Z).left).length → Finset (Fin (4 * k) × Fin (4 * k)) :=
    fun i => (l.map fun p : Step Z => {p.1.1})[(i : ℕ)]'(i.2.trans_eq hlen.symm) with hρ₀
  have hof : List.ofFn ρ₀ = l.map fun p => {p.1.1} :=
    List.ext_getElem (by simp) fun i h₁ h₂ => by simp [hρ₀]
  rw [if_pos hl, sum_eq_single ρ₀, if_pos ⟨hl, hof⟩, hof]
  · intro ρ _ hne
    rw [if_neg fun h => hne (List.ofFn_injective (h.2.trans hof.symm))]
  · intro h
    refine absurd (mem_filter.2 ⟨mem_univ _, fun i => ?_⟩) h
    simp [hρ₀]

/-- A sum over all lists of a function supported on short ones is the sum over words. -/
theorem finsum_eq_wordTotal {C : Type*} [Fintype C] {R : Type*} [AddCommMonoid R] :
    ∀ (n : ℕ) {F : List C → R}, (∀ l, F l ≠ 0 → l.length < n) → ∑ᶠ l, F l = wordTotal n F := by
  classical
  suffices h : ∀ (n : ℕ) (F : List C → R),
      ∑ l ∈ (List.finite_length_lt C n).toFinset, F l = wordTotal n F by
    intro n F hF
    rw [← h n F]
    exact finsum_eq_sum_of_support_subset _ fun l hl => by simpa using hF l hl
  intro n
  induction n with
  | zero => intro F; simp [wordTotal]
  | succ n ih =>
    intro F
    have hwords : (List.finite_length_lt C (n + 1)).toFinset = insert []
        ((univ ×ˢ (List.finite_length_lt C n).toFinset).image
          fun x : C × List C => x.1 :: x.2) := by
      ext (_ | ⟨c, l⟩) <;> simp
    rw [hwords, sum_insert (by simp), sum_image fun x _ y _ h => by
        rw [List.cons_eq_cons] at h
        exact Prod.ext h.1 h.2,
      sum_product, wordTotal]
    exact congrArg (_ + ·) (sum_congr rfl fun c _ => ih fun l => F (c :: l))

open Classical in
/-- Weighted products along chained steps are those along all sequences of chords, for weights
living on paths. -/
theorem wordTotal_steps :
    ∀ (n : ℕ) (s : Finset (Fin (2 * k))) (κ : List (Fin (4 * k) × Fin (4 * k)) → ZMod 2),
      (∀ cs, κ cs ≠ 0 → IsStepPath Z s cs) →
      wordTotal n (fun l : List (Step Z) =>
          (if IsChained s l then κ (l.map fun p => p.1.1) else 0) •
            (idempotent Z.reverse sᶜ * (l.map (chordSteps Z).right).prod)) =
        wordTotal n fun cs =>
          κ cs • (idempotent Z.reverse sᶜ * reversedChordProduct Z cs)
  | 0, _, _, _ => rfl
  | n + 1, s, κ, hκ => by
    rw [wordTotal, wordTotal]
    refine congrArg₂ (· + ·) (by simp [IsChained, reversedChordProduct]) ?_
    set G : (Fin (4 * k) × Fin (4 * k)) → MatchedAlgebra Z.reverse := fun c =>
      wordTotal n fun cs =>
        κ (c :: cs) • (idempotent Z.reverse sᶜ * reversedChordProduct Z (c :: cs))
    have hG : ∀ c, G c ≠ 0 → c.1 < c.2 ∧ Z.matching c.1 ∈ s ∧ Z.matching c.2 ∉ s := by
      intro c h
      by_contra hno
      refine h (wordTotal_eq_zero _ fun cs => ?_)
      by_contra hne
      obtain ⟨h₁, h₂, -, -⟩ := hκ _ (left_ne_zero_of_smul hne)
      refine right_ne_zero_of_smul hne ?_
      rw [reversedChordProduct, List.map_cons, List.prod_cons, ← mul_assoc,
        idempotent_mul_eq_zero (mem_singleton_self _) ?_, zero_mul]
      simp only [reverse_matching_rev, Finset.mem_compl, not_not]
      exact not_not.1 fun h₃ => hno ⟨h₁, h₂, h₃⟩
    have hstep : ∀ p : Step Z,
        wordTotal n (fun l : List (Step Z) =>
          (if IsChained s (p :: l) then κ ((p :: l).map fun p => p.1.1) else 0) •
            (idempotent Z.reverse sᶜ * ((p :: l).map (chordSteps Z).right).prod)) =
        if p.1.2 = s then G p.1.1 else 0 := by
      intro p
      by_cases hp : p.1.2 = s
      swap
      · rw [if_neg hp]
        exact wordTotal_eq_zero _ fun l => by simp [IsChained, hp]
      subst hp
      rw [if_pos rfl]
      have hr : idempotent Z.reverse p.1.2ᶜ * chordElement Z.reverse {mirror p.1.1} *
            idempotent Z.reverse (pairsAfter Z p.1.2 {p.1.1})ᶜ =
          idempotent Z.reverse p.1.2ᶜ * chordElement Z.reverse {mirror p.1.1} := by
        rw [compl_pairsAfter p.2.2.1 p.2.2.2, idempotent_mul_singleton_mul]
      have ih := congrArg (AddMonoidHom.mulLeft ((chordSteps Z).right p))
        (wordTotal_steps n (pairsAfter Z p.1.2 {p.1.1}) (fun cs => κ (p.1.1 :: cs))
          fun cs h => (hκ _ h).2.2.2)
      rw [wordTotal_map, wordTotal_map] at ih
      refine Eq.trans (congrArg _ (funext fun l => ?_))
        (ih.trans (congrArg _ (funext fun cs => ?_)))
      · simp only [IsChained, true_and, List.map_cons, List.prod_cons, AddMonoidHom.coe_mulLeft,
          mul_smul_comm, ← mul_assoc, hr, idempotent_mul_idempotent, if_true]
      · simp only [reversedChordProduct, List.map_cons, List.prod_cons, AddMonoidHom.coe_mulLeft,
          mul_smul_comm, ← mul_assoc, hr]
        rfl
    simp only [hstep]
    rw [sum_steps (fun c u => if u = s then G c else 0)]
    · rw [sum_eq_single s (fun u _ hu => by simp [hu]) (by simp)]
      simp only [if_true]
      exact sum_subset (subset_univ _) fun c _ hc =>
        not_not.1 fun h => hc (mem_rising.2 (hG c h).1)
    · intro c u h
      obtain ⟨rfl, h⟩ := ite_ne_right_iff.1 h
      exact (hG c h).2

/-- Every chord of a path rises. -/
theorem IsStepPath.lt :
    ∀ {s : Finset (Fin (2 * k))} {cs : List (Fin (4 * k) × Fin (4 * k))}, IsStepPath Z s cs →
      ∀ c ∈ cs, c.1 < c.2
  | _, _ :: _, h, c, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact h.2.2.2.lt c hc

/-- **The type D structure is the twisted type A module.** -/
theorem isTypeDStructure_module (hpath : CountsStepwise H J)
    {M : AInfinityModule (borderedDGA Z)} [Fintype M.Gen] (hM : H.IsTypeAModule J M) :
    H.IsTypeDStructure J ((chordSteps Z).module M) := by
  classical
  obtain ⟨hJ, e, hidem, hop⟩ := hM
  refine ⟨hJ, e, fun a => by simp [TwistData.module, chordSteps, hidem], fun a b => ?_⟩
  simp only [TwistData.module, TwistData.twist_apply, hidem]
  simp only [borderedDGA, hop]
  set s := H.occupied (e a)
  set t := H.occupied (e b)
  set κ := fun cs : List (Fin (4 * k) × Fin (4 * k)) =>
    H.curveCount J (e a) (e b) (cs.map fun c => {c})
  have hshort : ∀ cs, κ cs • reversedChordProduct Z cs ≠ 0 →
      cs.length < (chordSteps Z).bound + 1 := by
    intro cs hne
    by_contra hlen
    exact right_ne_zero_of_smul hne (prod_chordElement_eq_zero cs mirror
      (fun c hc => Fin.rev_lt_rev.2 ((hpath _ _ _ (left_ne_zero_of_smul hne)).lt c hc))
      (show 4 * k * (4 * k) < cs.length by simp only at hlen; omega))
  rw [typeDCoefficient, finsum_eq_wordTotal _ hshort]
  refine congrArg (· * idempotent Z.reverse tᶜ) ?_
  change AddMonoidHom.mulLeft (idempotent Z.reverse sᶜ) _ =
    AddMonoidHom.mulLeft (idempotent Z.reverse sᶜ) _
  rw [wordTotal_map, wordTotal_map]
  refine Eq.trans (congrArg _ (funext fun l => ?_))
    ((wordTotal_steps ((chordSteps Z).bound + 1) s κ (hpath _ _)).trans
      (congrArg _ (funext fun cs => ?_)))
  · rw [AddMonoidHom.coe_mulLeft, mul_smul_comm,
      show H.typeAOperation J (e a) _ (e b) = _ from typeAOperation_steps l (e a) (e b)]
    simp only [κ, List.map_map]
    rfl
  · rw [AddMonoidHom.coe_mulLeft, mul_smul_comm]

/-- Two type D structures of one diagram and structure are homotopy equivalent. -/
theorem isHomotopyEquivalent_of_counts {N N' : TypeDStructure (borderedDGA Z.reverse)}
    (h : H.IsTypeDStructure J N) (h' : H.IsTypeDStructure J N') : N.IsHomotopyEquivalent N' := by
  obtain ⟨-, e, hi, hδ⟩ := h
  obtain ⟨-, e', hi', hδ'⟩ := h'
  exact .of_equiv (e.trans e'.symm) (fun x => by simp [hi, hi']) fun x y => by simp [hδ, hδ']

/-- Equivalent type A modules give equivalent type D structures. -/
theorem isHomotopyEquivalent_typeD {H' : AnalyticBorderedDiagram Z} {J' : H'.StructureFamily}
    (hpath : CountsStepwise H J) (hpath' : CountsStepwise H' J')
    {M M' : AInfinityModule (borderedDGA Z)} (hM : H.IsTypeAModule J M)
    (hM' : H'.IsTypeAModule J' M') (hMM' : M.IsHomotopyEquivalent M')
    {N N' : TypeDStructure (borderedDGA Z.reverse)} (hN : H.IsTypeDStructure J N)
    (hN' : H'.IsTypeDStructure J' N') : N.IsHomotopyEquivalent N' := by
  have := hM.fintype
  have := hM'.fintype
  exact (isHomotopyEquivalent_of_counts hN (isTypeDStructure_module hpath hM)).trans
    (((chordSteps Z).isHomotopyEquivalent_module hMM').trans
      (isHomotopyEquivalent_of_counts (isTypeDStructure_module hpath' hM') hN'))

end FloerTheory.BorderedTwist
