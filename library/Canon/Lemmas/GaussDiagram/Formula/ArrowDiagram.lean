/-
The arrow diagram of a based Gauss diagram, and the pairing with it.
-/
import Canon.GaussDiagram.Formula.Pairing
import Canon.Lemmas.WKnot.ArrowDiagram

/-!
# The arrow diagram of a based Gauss diagram

Two based Gauss diagrams have one arrow diagram exactly if an order isomorphism of their points
carries arrows to arrows and heads to heads; there is then only one.  The pairing with an arrow
diagram counts the signed versions of it in the sum of the subdiagrams, each with the product of
its signs.

## Main results

* `BasedGaussDiagram.toArrowDiagram_eq_iff`.
* `BasedGaussDiagram.arrowPairing_single_eq_sum`.
-/

open Finset

namespace BasedGaussDiagram

open WKnot

/-- The letters of the arrow diagram of `D`: at each point the head of its arrow, marked as head
or tail. -/
def letterAt (D : BasedGaussDiagram) (i : Fin (2 * D.arrows)) :
    Fin (2 * D.arrows) ⊕ Fin (2 * D.arrows) :=
  if D.isHead i then Sum.inr (D.headOf i) else Sum.inl (D.headOf i)

/-- The letter of a head, and of a tail. -/
theorem letterAt_eq (D : BasedGaussDiagram) (i : Fin (2 * D.arrows)) :
    D.letterAt i = if D.isHead i then Sum.inr i else Sum.inl (D.partner i) := by
  cases h : D.isHead i <;> simp [letterAt, headOf, h]

/-- Different points carry different letters. -/
theorem letterAt_injective (D : BasedGaussDiagram) : Function.Injective D.letterAt := by
  intro i j h
  rw [letterAt_eq, letterAt_eq] at h
  cases hi : D.isHead i <;> cases hj : D.isHead j <;> simp [hi, hj] at h
  · rw [← D.partner_partner i, h, D.partner_partner]
  · exact h

/-- In the word of a based Gauss diagram every arrow has one tail and one head. -/
theorem valid_ofFn_letterAt (D : BasedGaussDiagram) : Valid (List.ofFn D.letterAt) := by
  have hnd : (List.ofFn D.letterAt).Nodup := List.nodup_ofFn.2 D.letterAt_injective
  have hl : (tails (List.ofFn D.letterAt)).Nodup := hnd.filterMap fun x y z hx hy => by
    cases x <;> cases y <;> simp_all
  have hr : (WKnot.heads (List.ofFn D.letterAt)).Nodup := hnd.filterMap fun x y z hx hy => by
    cases x <;> cases y <;> simp_all
  refine ⟨hl, (List.perm_ext_iff_of_nodup hr hl).2 fun a => ?_⟩
  rw [mem_heads, mem_tails, List.mem_ofFn', List.mem_ofFn', Set.mem_range, Set.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨D.partner i, ?_⟩
    rw [letterAt_eq] at hi ⊢
    cases h : D.isHead i <;> simp [h] at hi
    subst hi
    simp [D.isHead_partner, h, D.partner_partner]
  · rintro ⟨i, hi⟩
    refine ⟨D.partner i, ?_⟩
    rw [letterAt_eq] at hi ⊢
    cases h : D.isHead i <;> simp [h] at hi
    subst hi
    simp [D.isHead_partner, h]

/-- Two based Gauss diagrams have one arrow diagram exactly if exactly one order isomorphism of
their points carries arrows to arrows and heads to heads. -/
theorem toArrowDiagram_eq_iff (D D' : BasedGaussDiagram) :
    D.toArrowDiagram = D'.toArrowDiagram ↔
      ∃! σ : Fin (2 * D.arrows) ≃o Fin (2 * D'.arrows),
        (∀ i, σ (D.partner i) = D'.partner (σ i)) ∧ ∀ i, D'.isHead (σ i) = D.isHead i := by
  have htA : ∀ E : BasedGaussDiagram,
      E.toArrowDiagram = ArrowDiagram.ofWord (List.ofFn E.letterAt) := fun _ => rfl
  rw [htA, htA]
  constructor
  · intro h
    have hr : renumber (List.ofFn D.letterAt) = renumber (List.ofFn D'.letterAt) := by
      rw [← ArrowDiagram.word_ofWord D.valid_ofFn_letterAt, h,
        ArrowDiagram.word_ofWord D'.valid_ofFn_letterAt]
    rw [renumber_eq_map, renumber_eq_map, List.map_ofFn, List.map_ofFn] at hr
    set t := tails (List.ofFn D.letterAt) with ht
    set t' := tails (List.ofFn D'.letterAt) with ht'
    have hn : 2 * D.arrows = 2 * D'.arrows := by simpa using congrArg List.length hr
    have key : ∀ i, Sum.map (fun a => t.idxOf a) (fun a => t.idxOf a) (D.letterAt i) =
        Sum.map (fun a => t'.idxOf a) (fun a => t'.idxOf a) (D'.letterAt (Fin.cast hn i)) := by
      intro i
      have := (List.getElem_of_eq hr (i := (i : ℕ)) (by simp))
      simpa [List.getElem_ofFn, Fin.cast] using this
    have hh : ∀ i, D'.isHead (Fin.cast hn i) = D.isHead i := fun i => by
      have := key i
      unfold letterAt at this
      cases h1 : D.isHead i <;> cases h2 : D'.isHead (Fin.cast hn i) <;> simp_all
    have hrank : ∀ i, t.idxOf (D.headOf i) = t'.idxOf (D'.headOf (Fin.cast hn i)) := fun i => by
      have := key i
      unfold letterAt at this
      rw [hh] at this
      cases h1 : D.isHead i <;> simpa [h1] using this
    have hmem : ∀ k, D'.headOf k ∈ t' := by
      intro k
      rw [ht', mem_tails, List.mem_ofFn', Set.mem_range]
      cases h1 : D'.isHead k
      · exact ⟨k, by simp [letterAt, h1]⟩
      · exact ⟨D'.partner k, by simp [letterAt, D'.isHead_partner, h1, D'.headOf_partner]⟩
    refine ⟨Fin.castOrderIso hn, ⟨fun i => ?_, hh⟩, fun σ _ => Subsingleton.elim _ _⟩
    show Fin.cast hn (D.partner i) = D'.partner (Fin.cast hn i)
    have e := hrank (D.partner i)
    rw [D.headOf_partner, hrank i] at e
    have e' : D'.headOf (Fin.cast hn i) = D'.headOf (Fin.cast hn (D.partner i)) :=
      (List.idxOf_inj (hmem _)).1 e
    have hd : D'.isHead (Fin.cast hn (D.partner i)) = !D'.isHead (Fin.cast hn i) := by
      rw [hh, hh, D.isHead_partner]
    unfold headOf at e'
    cases h1 : D'.isHead (Fin.cast hn i) <;> simp [hd, h1] at e'
    · exact e'.symm
    · rw [e', D'.partner_partner]
  · rintro ⟨σ, ⟨hp, hh⟩, -⟩
    have hn : 2 * D.arrows = 2 * D'.arrows := Fin.equiv_iff_eq.1 ⟨σ.toEquiv⟩
    have hσ : ∀ i, σ i = Fin.cast hn i := fun i => Fin.ext (Fin.coe_orderIso_apply σ i)
    have hw : List.ofFn D'.letterAt = (List.ofFn D.letterAt).map (Sum.map σ σ) := by
      rw [List.ofFn_congr hn.symm, List.map_ofFn]
      refine congrArg List.ofFn (funext fun i => ?_)
      rw [Function.comp_apply, ← hσ, letterAt, letterAt, hh, headOf, headOf, hh, ← hp]
      cases D.isHead i <;> simp
    rw [hw, ArrowDiagram.ofWord_map _ _ σ.injective.injOn]

/-- The pairing with one arrow diagram is the sum over its signed versions in the sum of the
subdiagrams, each with the product of its signs. -/
theorem arrowPairing_single_eq_sum (A : WKnot.ArrowDiagram) (G : BasedGaussDiagram) :
    arrowPairing (Finsupp.single A 1) G =
      (subdiagramMap (Finsupp.single G 1)).sum fun B c =>
        if B.toArrowDiagram = A then
          (∏ i ∈ Finset.univ.filter (fun i => B.isHead i = true), (B.sign i : ℤ)) * c
        else 0 := by
  have hprod : ∀ S ⊆ G.heads, ∏ j ∈ Finset.univ.filter (fun j => (G.restrict S).isHead j = true),
      ((G.restrict S).sign j : ℤ) = ∏ x ∈ S, (G.sign x : ℤ) := by
    intro S hS
    have hmem : ∀ x ∈ S, G.isHead x = true := fun x hx => (mem_filter.1 (hS hx)).2
    let o := (G.ends S).orderIsoOfFin (G.card_ends S)
    refine prod_bij (fun j _ => (o j : Fin (2 * G.arrows))) (fun j hj => ?_)
      (fun i _ j _ h => o.injective (Subtype.ext h))
      (fun x hx => ⟨o.symm ⟨x, ?_⟩, ?_, ?_⟩) fun j _ => rfl
    · have h1 := G.mem_ends.1 (o j).2
      have h2 : G.isHead (o j : Fin (2 * G.arrows)) = true := (mem_filter.1 hj).2
      rwa [headOf, if_pos h2] at h1
    · rw [mem_ends, headOf, if_pos (hmem x hx)]
      exact hx
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      show G.isHead (o (o.symm _)) = true
      rw [OrderIso.apply_symm_apply]
      exact hmem x hx
    · rw [OrderIso.apply_symm_apply]
  rw [subdiagramMap, Finsupp.linearCombination_single, one_smul,
    ← Finsupp.sum_finsetSum_index (fun B => by simp) (fun B c d => by split_ifs <;> ring),
    arrowPairing, Finsupp.sum_single_index (by simp), one_mul, sum_filter]
  refine sum_congr rfl fun S hS => ?_
  rw [Finsupp.sum_single_index (by simp), mul_one, hprod S (mem_powerset.1 hS)]

/-- The pairing with a finite combination of arrow diagrams is the combination of the pairings
with the single diagrams. -/
theorem arrowPairing_sum_single {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    (A : ι → WKnot.ArrowDiagram) (G : BasedGaussDiagram) :
    arrowPairing (∑ i ∈ s, Finsupp.single (A i) (c i)) G =
      ∑ i ∈ s, c i * arrowPairing (Finsupp.single (A i) 1) G := by
  rw [arrowPairing, ← Finsupp.sum_finsetSum_index (fun _ => by simp) fun _ _ _ => by ring]
  exact Finset.sum_congr rfl fun i _ => by simp [arrowPairing, Finsupp.sum_single_index]

end BasedGaussDiagram
