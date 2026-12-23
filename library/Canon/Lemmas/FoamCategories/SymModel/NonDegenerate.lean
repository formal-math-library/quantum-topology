/-
The sl_n foam 2-category is not degenerate.
-/
import Canon.Lemmas.FoamCategories.Foam.TwoCategory
import Canon.Lemmas.FoamCategories.FoamCalculus.Composites
import Canon.Lemmas.FoamCategories.SymModel.CyclicColouring
import Canon.Lemmas.FoamCategories.SymModel.Sound
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Non-degeneracy of foams

Read through the colouring model, the identity of every web outside the zero object is a non-zero
2-morphism, and decorations of a facet are faithful: the foam 2-category is neither trivial nor
does it add relations between the symmetric functions on one facet.

* `FoamCat.NFoamDiagrams.foam_ne_zero_of_value`: the criterion.
* `FoamCat.NFoamDiagrams.id_ne_zero`: identities of webs.
* `FoamCat.NFoamDiagrams.foam_facetDecor_ne_zero`: decorations.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory Finsupp

namespace FoamCat

namespace SymModel

variable {n : ℕ} {K : Type*} [Field K]

/-- An elementary function as a sum of products over the subsets. -/
theorem elemOn_eq_sum_powersetCard (x : Fin n → K) (S : Finset (Fin n)) (j : ℕ) :
    elemOn x S j = ∑ t ∈ S.powersetCard j, ∏ i ∈ t, x i := by
  induction S using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp
    | succ j => rw [elemOn_eq_zero x _ (by simp), Finset.powersetCard_eq_empty.2 (by simp),
        Finset.sum_empty]
  | insert a S ha ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hd : Disjoint ({a} : Finset (Fin n)) S := by simpa using ha
      rw [Finset.insert_eq, elemOn_union x hd, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_eq_zero fun l hl => by
          rw [Finset.mem_range] at hl
          rw [elemOn_eq_zero x {a} (by simp; omega), zero_mul]]
      rw [zero_add, Nat.add_sub_cancel_left, Nat.sub_self, elemOn_singleton, elemOn_zero, one_mul,
        ih, ih, ← Finset.insert_eq, Finset.powersetCard_succ_insert ha, Finset.sum_union, add_comm]
      · congr 1
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun t ht => ?_
          rw [Finset.prod_insert fun h => ha ((Finset.mem_powersetCard.1 ht).1 h)]
        · intro t ht t' ht' e
          rw [Finset.mem_coe, Finset.mem_powersetCard] at ht ht'
          rw [← Finset.erase_insert fun h => ha (ht.1 h), e,
            Finset.erase_insert fun h => ha (ht'.1 h)]
      · refine Finset.disjoint_left.2 fun t ht ht' => ?_
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht'
        exact ha ((Finset.mem_powersetCard.1 ht).1 (Finset.mem_insert_self a q))

/-- A polynomial in `e₁, …, e_a` that vanishes on no facet of `a` pigments for no values. -/
theorem exists_facetValue_ne_zero [Infinite K] {a : ℕ} {P : MvPolynomial (Fin a) K} (hP : P ≠ 0)
    {S : Finset (Fin n)} (hS : S.card = a) :
    ∃ x : Fin n → K, Function.Injective x ∧ facetValue x S P ≠ 0 := by
  classical
  set f : Fin a → Fin n := fun i => S.orderEmbOfFin hS i with hf
  have hfi : Function.Injective f := (S.orderEmbOfFin hS).injective
  have hQ : (MvPolynomial.esymmAlgHom (Fin a) K a P).val ≠ 0 := fun h =>
    hP (MvPolynomial.esymmAlgHom_fin_injective K le_rfl (by rw [map_zero]; exact Subtype.ext h))
  set D : MvPolynomial (Fin n) K := ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 < p.2), (MvPolynomial.X p.1 - MvPolynomial.X p.2) with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 fun e =>
    (Finset.mem_filter.1 hp).2.ne (MvPolynomial.X_injective e)
  have hne : MvPolynomial.rename f (MvPolynomial.esymmAlgHom (Fin a) K a P).val * D ≠ 0 :=
    mul_ne_zero (fun h => hQ (MvPolynomial.rename_injective f hfi (by rw [h, map_zero]))) hD0
  obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x
      (MvPolynomial.rename f (MvPolynomial.esymmAlgHom (Fin a) K a P).val * D) ≠ 0 := by
    by_contra! h
    exact hne (MvPolynomial.funext (q := 0) fun x => by rw [h x, map_zero])
  rw [map_mul, mul_ne_zero_iff, MvPolynomial.eval_rename, MvPolynomial.esymmAlgHom_apply] at hx
  refine ⟨x, fun i j e => ?_, ?_⟩
  · by_contra hij
    refine hx.2 ?_
    rw [hD, map_prod]
    rcases lt_or_gt_of_ne hij with h | h
    · exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), h⟩) (by simp [e])
    · exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ (j, i), h⟩) (by simp [e])
  · refine fun h => hx.1 ?_
    rw [← h, ← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      facetValue]
    congr 2
    funext j
    rw [elemOn_eq_sum_powersetCard, MvPolynomial.esymm, map_sum]
    refine Finset.sum_bij' (fun t _ => t.image f) (fun t _ => Finset.univ.filter fun i => f i ∈ t)
      (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
    · rw [Finset.mem_powersetCard] at ht ⊢
      refine ⟨fun r hr => ?_, by rw [Finset.card_image_of_injective _ hfi, ht.2]⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
      exact S.orderEmbOfFin_mem hS i
    · rw [Finset.mem_powersetCard] at ht ⊢
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [← ht.2, ← Finset.card_image_of_injective _ hfi]
      congr 1
      ext r
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hr => ?_⟩
      have hr' : r ∈ Finset.image (S.orderEmbOfFin hS) Finset.univ := by
        rw [Finset.image_orderEmbOfFin_univ]
        exact ht.1 hr
      obtain ⟨i, -, e⟩ := Finset.mem_image.1 hr'
      exact ⟨i, by rw [hf]; simpa [e] using hr, e⟩
    · ext i
      simp [hfi.eq_iff]
    · ext r
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hr => ?_⟩
      have hr' : r ∈ Finset.image (S.orderEmbOfFin hS) Finset.univ := by
        rw [Finset.image_orderEmbOfFin_univ]
        exact (Finset.mem_powersetCard.1 ht).1 hr
      obtain ⟨i, -, e⟩ := Finset.mem_image.1 hr'
      exact ⟨i, by rw [hf]; simpa [e] using hr, e⟩
    · rw [map_prod, Finset.prod_image hfi.injOn]
      exact Finset.prod_congr rfl fun i _ => by simp

end SymModel

namespace NFoamDiagrams

open SymModel FoamTwoCategory

variable {k : Type u} [Field k] {n : ℕ} {a b : NFoamDiagrams k n}

/-- **A foam with a non-zero value on a coloured path is not zero.** -/
theorem foam_ne_zero_of_value {f g : a ⟶ b} {ρ : FoamCell k} (hρ : ρ ∈ cellsBetween f g)
    {x : Fin n → k} (hx : Function.Injective x) {c c' : List (Finset (Fin n))}
    {s : List (List (Finset (Fin n)))} (hc : webOk (eraseObject (label a)) c)
    (hs : IsPath (succStep webSucc) (word f) c c' s)
    (h : stateOp (foamLoc x) ρ (single s 1) ≠ 0) : foam f g ρ ≠ 0 := by
  rw [← foam_zero f g, Ne, foam_eq_foam_iff hρ (zero_mem _), sub_zero]
  exact notMem_ideal_foamRel hx hc hs h

/-- The labels of an object are at most `n`. -/
theorem le_of_mem_eraseObject {o : FoamObject n} {l : List ℕ} (h : eraseObject o = some l) {d : ℕ}
    (hd : d ∈ l) : d ≤ n := by
  obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hd)
  exact Nat.lt_succ_iff.1 i.2

/-- **The identity of a web between sequences is not zero.** -/
theorem id_ne_zero [CharZero k] (f : a ⟶ b)
    (hf : wordAct (webAct n) (word f) (eraseObject (label a)) ≠ none) : 𝟙 f ≠ 0 := by
  obtain ⟨l', hl'⟩ := Option.ne_none_iff_exists'.1 hf
  obtain ⟨l, hl⟩ : ∃ l, eraseObject (label a) = some l := by
    refine Option.ne_none_iff_exists'.1 fun h => hf ?_
    rw [h, (isZeroRegion_none k n false).wordAct_eq]
  rw [hl] at hl'
  obtain ⟨-, s, hs⟩ := exists_isPath_cyclic (fun d hd => le_of_mem_eraseObject hl hd) hl'
  rw [← foam_one f]
  refine foam_ne_zero_of_value (one_mem_cells _ _) (x := fun i : Fin n => ((i : ℕ) : k))
    (fun i j h => Fin.ext (Nat.cast_injective h))
    ⟨l, hl, colours_cyclicColouring fun d hd => le_of_mem_eraseObject hl hd⟩ hs ?_
  simp

/-- **Decorations are faithful**: a decoration of a facet by a non-zero symmetric function is
not zero, whatever surrounds it. -/
theorem foam_facetDecor_ne_zero [Infinite k] {L R : List ℕ} {d : ℕ}
    {P : MvPolynomial (Fin d) k} (hP : P ≠ 0) (hn : ∀ i ∈ L ++ [d] ++ R, i ≤ n)
    (ha : eraseObject (label a) = some (eraseZeros (L ++ [d] ++ R))) :
    foam (𝟙 a) (𝟙 a) (facetDecor k L d R P) ≠ 0 := by
  have hmem : facetDecor k L d R P ∈ cellsBetween (𝟙 a) (𝟙 a) := by
    rw [cellsBetween, word_id, ha]
    exact facetDecor_mem L d R P
  obtain ⟨CL, CM, CR, hL, hM, -, hc⟩ :=
    exists_of_webOk (c := cyclicColouring n 0 (eraseZeros (L ++ [d] ++ R)))
      ⟨_, rfl, colours_cyclicColouring fun i hi => hn i (List.mem_of_mem_filter hi)⟩
  obtain ⟨S, rfl, hS⟩ := exists_of_map_card_singleton hM
  obtain ⟨x, hx, hv⟩ := exists_facetValue_ne_zero hP hS
  refine foam_ne_zero_of_value hmem hx (c := visible (CL ++ [S] ++ CR))
    (c' := visible (CL ++ [S] ++ CR)) (s := pathOf [CL ++ [S] ++ CR]) ?_ ?_ ?_
  · rw [ha, ← hc]
    exact ⟨_, rfl, colours_cyclicColouring fun i hi => hn i (List.mem_of_mem_filter hi)⟩
  · rw [word_id]
    exact ⟨rfl, rfl⟩
  · rw [stateOp_facetDecor x hL hS, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact Finsupp.single_ne_zero.2 hv

end NFoamDiagrams

end FoamCat
