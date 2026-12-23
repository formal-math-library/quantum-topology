/-
Elimination of pairs of generators of type A modules.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Index
import Canon.Lemmas.FloerTheory.BorderedTwist.ChordProducts
import Canon.Lemmas.FurtherProofs.BorderedBirth.Birth
import Canon.Lemmas.FurtherProofs.BorderedSlides.ChordSubalgebra
import Canon.Lemmas.FurtherProofs.BorderedSlides.Extension

/-!
# Elimination of pairs

Let the generators of a module `M'` be those of `M` together with pairs, whose first members the
differential carries to the second ones up to terms that increase a height, and let no operation
with an input lead to a second member from elsewhere.  If the operations of `M` are those of `M'`
and the zigzags through one pair, then the modules are homotopy equivalent: the zigzags without
inputs make the inclusion a morphism, since two operations in a row cancel.

All this is asked only for the generators of a subalgebra such that the quotient by it has no
homology; the inclusion then extends to a morphism over the whole algebra.

## Main results

* `FurtherProofs.isHomotopyEquivalent_of_elimination`: modules.
* `FurtherProofs.isHomotopyEquivalent_of_eliminationCount`: counts.
* `FurtherProofs.isHomotopyEquivalent_of_curveCount_eq`: diagrams with the same counts.
-/

namespace FurtherProofs

open BorderedFloer AInfinityModule AnalyticBorderedDiagram MatchedAlgebra FurtherNotions

section Module

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I} {M M' : AInfinityModule D}

/-- Without operations on two inputs the operations on one input are multiplicative. -/
theorem op_mul (M : AInfinityModule D) (h : ∀ as : List A, 2 ≤ as.length → M.op as = 0) (a b : A) :
    M.op [a * b] = rowMul (M.op [a]) (M.op [b]) := by
  have h' : ∀ a b : A, M.op [a, b] = 0 := fun a b => h _ le_rfl
  have e := M.relation [a, b]
  rw [algebraTerms_cons, algebraTerms_singleton, splitSum_cons, splitSum_cons, splitSum_nil] at e
  simp only [h', rowMul_zero, zero_rowMul, zero_add, add_zero] at e
  calc M.op [a * b] = rowMul (M.op [a]) (M.op [b]) + rowMul (M.op [a]) (M.op [b]) +
        M.op [a * b] := by
        rw [matrix_add_self, zero_add]
    _ = _ := by rw [add_assoc, e, add_zero]

/-- A property of the elements of an algebra over `F₂` that holds for generators and passes to
sums and products holds everywhere on the subalgebra. -/
theorem adjoin_induction_two {S : Set A} {p : A → Prop} (hS : ∀ a ∈ S, p a) (h1 : p 1)
    (hadd : ∀ a b, p a → p b → p (a + b)) (hmul : ∀ a b, p a → p b → p (a * b)) {b : A}
    (hb : b ∈ Algebra.adjoin (ZMod 2) S) : p b := by
  induction hb using Algebra.adjoin_induction with
  | mem a ha => exact hS a ha
  | algebraMap r =>
    have h0 : p 0 := by
      have h := hadd 1 1 h1 h1
      rwa [← two_smul (ZMod 2) (1 : A), show (2 : ZMod 2) = 0 from rfl, zero_smul] at h
    fin_cases r
    · exact (map_zero (algebraMap (ZMod 2) A)).symm ▸ h0
    · exact (map_one (algebraMap (ZMod 2) A)).symm ▸ h1
  | add a b _ _ ha hb => exact hadd a b ha hb
  | mul a b _ _ ha hb => exact hmul a b ha hb

/-- **Elimination of pairs.**  The generators of `M'` are those of `M` and pairs. -/
theorem isHomotopyEquivalent_of_elimination [Fintype M.Gen] {S : Set A}
    (hdB : ∀ b ∈ Algebra.adjoin (ZMod 2) (Set.range D.ι ∪ S),
      D.d b ∈ Algebra.adjoin (ZMod 2) (Set.range D.ι ∪ S))
    (hB : ∀ a, D.d a ∈ Algebra.adjoin (ZMod 2) (Set.range D.ι ∪ S) →
      ∃ a', a + D.d a' ∈ Algebra.adjoin (ZMod 2) (Set.range D.ι ∪ S))
    (hl : ∀ as : List A, 2 ≤ as.length → M.op as = 0)
    (hl' : ∀ as : List A, 2 ≤ as.length → M'.op as = 0) {P : Type*} [Fintype P]
    (σ : M'.Gen ≃ (M.Gen ⊕ P) ⊕ P) (φ : M.Gen → P → ZMod 2) (r : P → ℝ)
    (hi : ∀ x, M.idem x = M'.idem (σ.symm (.inl (.inl x))))
    (hφ : ∀ x p, φ x p ≠ 0 → M.idem x = M'.idem (σ.symm (.inr p)))
    (hd : ∀ p, M'.op [] (σ.symm (.inr p)) (σ.symm (.inl (.inr p))) = 1)
    (ht : ∀ p q, M'.op [] (σ.symm (.inr p)) (σ.symm (.inl (.inr q))) ≠ 0 → p ≠ q → r p < r q)
    (hz : ∀ x q, M'.op [] (σ.symm (.inl (.inl x))) (σ.symm (.inl (.inr q))) =
      ∑ p, φ x p * M'.op [] (σ.symm (.inr p)) (σ.symm (.inl (.inr q))))
    (h₁ : ∀ a ∈ S, ∀ x q, M'.op [a] (σ.symm (.inl (.inl x))) (σ.symm (.inl (.inr q))) = 0)
    (h₂ : ∀ a ∈ S, ∀ p q, M'.op [a] (σ.symm (.inr p)) (σ.symm (.inl (.inr q))) = 0)
    (hM : ∀ as : List A, (as = [] ∨ ∃ a ∈ S, as = [a]) → ∀ x y, M.op as x y =
      M'.op as (σ.symm (.inl (.inl x))) (σ.symm (.inl (.inl y))) +
        ∑ p, φ x p * M'.op as (σ.symm (.inr p)) (σ.symm (.inl (.inl y)))) :
    M.IsHomotopyEquivalent M' := by
  classical
  have := Fintype.ofEquiv _ σ.symm
  -- the inclusion with the zigzags
  let K : M.Gen → M'.Gen →₀ ZMod 2 := matrixRows fun x z =>
    (σ z).elim (fun s => s.elim (fun y => if x = y then 1 else 0) fun _ => 0) (φ x)
  have hK₁ : ∀ x y, K x (σ.symm (.inl (.inl y))) = if x = y then 1 else 0 := by
    simp [K]
  have hK₂ : ∀ x q, K x (σ.symm (.inl (.inr q))) = 0 := by simp [K]
  have hK₃ : ∀ x p, K x (σ.symm (.inr p)) = φ x p := by simp [K]
  have hsum : ∀ f : M'.Gen → ZMod 2, ∑ z, f z = ∑ x, f (σ.symm (.inl (.inl x))) +
      ∑ q, f (σ.symm (.inl (.inr q))) + ∑ p, f (σ.symm (.inr p)) := fun f => by
    rw [← σ.symm.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hrow : ∀ (as : List A) x z, rowMul K (M'.op as) x z = M'.op as (σ.symm (.inl (.inl x))) z +
      ∑ p, φ x p * M'.op as (σ.symm (.inr p)) z := fun as x z => by
    rw [rowMul_apply_eq_sum, hsum]
    simp [hK₁, hK₂, hK₃]
  have hKi : ∀ x z, K x z ≠ 0 → M.idem x = M'.idem z := by
    intro x z hxz
    obtain ⟨(y | q) | p, rfl⟩ := σ.symm.surjective z
    · rw [hK₁] at hxz
      obtain rfl : x = y := by
        by_contra h
        exact hxz (if_neg h)
      exact hi x
    · exact absurd (hK₂ x q) hxz
    · exact hφ x p (hK₃ x p ▸ hxz)
  have hV := isMorphism_boundary_nilFamily hKi
  set V := boundary M M' (nilFamily K) with hVdef
  have hV' : ∀ as, V as = rowMul K (M'.op as) + rowMul (M.op as) K := fun as => by
    rw [hVdef, boundary_nilFamily, Pi.add_apply, splitSum_eq_nil_mul _ _ (nilFamily_of_ne_nil K),
      splitSum_eq_mul_nil _ _ (nilFamily_of_ne_nil K)]
    rfl
  -- no operation with an input from the subalgebra leads to a second member from elsewhere
  have hι : ∀ (N : AInfinityModule D) i x z, N.op [D.ι i] x z = if N.idem x = i then
      if x = z then 1 else 0 else 0 := fun N i x z => by
    have h := N.balanced.head i 1 [] x z
    rwa [mul_one, N.op_one, Finsupp.single_apply] at h
  let T : A → Prop := fun b => ∀ s q, (∀ q', s ≠ .inl (.inr q')) →
    M'.op [b] (σ.symm s) (σ.symm (.inl (.inr q))) = 0
  have hT : ∀ b ∈ Algebra.adjoin (ZMod 2) (Set.range D.ι ∪ S), T b := fun b hb => by
    refine adjoin_induction_two ?_ ?_ ?_ ?_ hb
    · rintro a (⟨i, rfl⟩ | ha) s q hs
      · rw [hι, if_neg fun h => hs q (σ.symm.injective h), ite_self]
      · obtain (x | q') | p := s
        exacts [h₁ a ha x q, absurd rfl (hs q'), h₂ a ha p q]
    · intro s q hs
      rw [M'.op_one, Finsupp.single_apply, if_neg fun h => hs q (σ.symm.injective h)]
    · intro a b ha hb s q hs
      have h := M'.balanced.add [] a b []
      rw [List.nil_append, List.nil_append, List.nil_append] at h
      rw [h, Pi.add_apply, Finsupp.add_apply, ha s q hs, hb s q hs, add_zero]
    · intro a b ha hb s q hs
      rw [op_mul M' hl', rowMul_apply_eq_sum, hsum]
      simp [ha s _ hs, hb (.inl (.inl _)) q (by simp), hb (.inr _) q (by simp)]
  obtain ⟨n, hn, -⟩ := exists_inverse_of_triangular
    (matrixRows fun p q => M'.op [] (σ.symm (.inr p)) (σ.symm (.inl (.inr q)))) (Equiv.refl P) r hd
    ht
  -- the boundary vanishes at a list where it only leads to first members and the next row vanishes
  have hzero : ∀ as : List A, (∀ x s, V as x (σ.symm (.inl s)) = 0) →
      (∀ x q, rowMul (V as) (M'.op []) x (σ.symm (.inl (.inr q))) = 0) → V as = 0 := by
    intro as hcol hb
    have hm : rowMul (matrixRows fun (x : M.Gen) (p : P) => V as x (σ.symm (.inr p)))
        (matrixRows fun p q => M'.op [] (σ.symm (.inr p)) (σ.symm (.inl (.inr q)))) = 0 := by
      ext x q
      have h := hb x q
      rw [rowMul_apply_eq_sum, hsum] at h
      simpa [rowMul_apply_eq_sum, hcol] using h
    ext x z
    obtain ⟨s | p, rfl⟩ := σ.symm.surjective z
    · exact hcol x s
    have h : (matrixRows fun (x : M.Gen) (p : P) => V as x (σ.symm (.inr p))) = 0 := by
      rw [← rowMul_rowOne (matrixRows _), ← hn, ← rowMul_assoc, hm, zero_rowMul]
    exact DFunLike.congr_fun (congrFun h x) p
  have hcol : ∀ as : List A, (as = [] ∨ ∃ a ∈ S, as = [a]) → ∀ x s,
      V as x (σ.symm (.inl s)) = 0 := by
    rintro as has x (y | q)
    · rw [hV', Pi.add_apply, Finsupp.add_apply, hrow, ← hM as has, rowMul_apply_eq_sum]
      simp only [hK₁, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      exact CharTwo.add_self_eq_zero _
    · rw [hV', Pi.add_apply, Finsupp.add_apply, hrow, rowMul_apply_eq_sum]
      simp only [hK₂, mul_zero, Finset.sum_const_zero, add_zero]
      rcases has with rfl | ⟨a, ha, rfl⟩
      · rw [hz]
        exact CharTwo.add_self_eq_zero _
      · simp [h₁ a ha, h₂ a ha]
  have hnil : V [] = 0 := by
    refine hzero [] (hcol [] (.inl rfl)) fun x q => ?_
    have h := DFunLike.congr_fun (congrFun (hV.boundary_eq_zero []) x) (σ.symm (.inl (.inr q)))
    rw [boundary, splitSum_nil, splitSum_nil, algebraTerms_nil, add_zero, Pi.add_apply, Finsupp.add_apply,
      rowMul_apply_eq_sum (M.op [])] at h
    simpa [hcol [] (.inl rfl)] using h
  have hone : ∀ b ∈ Algebra.adjoin (ZMod 2) (Set.range D.ι ∪ S), V [b] = 0 := fun b hb => by
    refine adjoin_induction_two (p := fun b => V [b] = 0) ?_ (hV.vanishesOnOne _ (by simp))
      (fun a b ha hb => ?_) (fun a b ha hb => ?_) hb
    · rintro a (⟨i, rfl⟩ | ha)
      · ext x z
        have h := hV.balanced.head i 1 [] x z
        rwa [mul_one, hV.vanishesOnOne [1] (by simp), Pi.zero_apply, Finsupp.zero_apply, ite_self] at h
      · have hda : D.d a ∈ Algebra.adjoin (ZMod 2) (Set.range D.ι ∪ S) :=
          hdB a (Algebra.subset_adjoin (.inr ha))
        refine hzero [a] (hcol [a] (.inr ⟨a, ha, rfl⟩)) fun x q => ?_
        have h := DFunLike.congr_fun (congrFun (hV.boundary_eq_zero [a]) x) (σ.symm (.inl (.inr q)))
        have e : V [D.d a] x (σ.symm (.inl (.inr q))) = 0 := by
          rw [hV', Pi.add_apply, Finsupp.add_apply, hrow, rowMul_apply_eq_sum]
          simp [hK₂, hT _ hda (.inl (.inl _)) q (by simp), hT _ hda (.inr _) q (by simp)]
        rw [boundary, splitSum_cons, splitSum_nil, splitSum_cons, splitSum_nil, hnil,
          algebraTerms_singleton, zero_rowMul, zero_add, rowMul_zero, add_zero,
          Pi.add_apply, Finsupp.add_apply, Pi.add_apply, Finsupp.add_apply, e, add_zero, rowMul_apply_eq_sum (M.op [])] at h
        simpa [hcol [a] (.inr ⟨a, ha, rfl⟩)] using h
    · have h := hV.balanced.add [] a b []
      rw [List.nil_append, List.nil_append, List.nil_append] at h
      rw [h, ha, hb, add_zero]
    · have e : ∀ a, V [a] = 0 → rowMul K (M'.op [a]) = rowMul (M.op [a]) K := fun a ha => by
        rw [hV'] at ha
        calc _ = rowMul K (M'.op [a]) + rowMul (M.op [a]) K + rowMul (M.op [a]) K := by
              rw [add_assoc, matrix_add_self, add_zero]
          _ = _ := by rw [ha, zero_add]
      rw [hV', op_mul M hl, op_mul M' hl', ← rowMul_assoc, e a ha, rowMul_assoc, e b hb,
        rowMul_assoc, matrix_add_self]
  obtain ⟨W, hW, hW1, hW0, hWV⟩ := exists_boundary_eq
    (fun i => Algebra.subset_adjoin (.inl ⟨i, rfl⟩)) hdB hB hV fun as has => by
      match as, has with
      | [], _ => exact hnil
      | [b], has => exact hone b (has b (by simp))
      | a :: b :: t, _ => rw [hV', hl _ (by simp), hl' _ (by simp), rowMul_zero,
          zero_rowMul, add_zero]
  have hmor : IsMorphism M M' (nilFamily K + W) := by
    refine ⟨(isBalanced_nilFamily hKi).add_family D hW, fun as h => ?_, fun as => ?_⟩
    · rw [Pi.add_apply, nilFamily_of_ne_nil K as (List.ne_nil_of_mem h), hW1 as h, add_zero]
    · rw [boundary_add, hWV, ← hVdef, matrix_add_self]
  have hKW : (nilFamily K + W : List A → M.Gen → M'.Gen →₀ ZMod 2) [] = K := by
    rw [Pi.add_apply, hW0, add_zero]
    rfl
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ p, r p < C := by
    obtain ⟨C, hC⟩ := (Set.finite_range r).bddAbove
    exact ⟨C + 1, fun p => (hC ⟨p, rfl⟩).trans_lt (lt_add_one C)⟩
  refine isHomotopyEquivalent_of_birth hmor σ (Sum.elim (fun _ => C) r) (fun x => ?_) hd ?_ ?_
  · rw [hKW, hK₁]
    exact if_pos rfl
  · rw [hKW]
    rintro x (y | q) h hne
    · refine absurd ((hK₁ x y).trans (if_neg fun e => hne (congrArg _ e))) h
    · exact absurd (hK₂ x q) h
  · rintro p (y | q) h hne
    · exact hC p
    · exact ht p q h fun e => hne (congrArg _ e)

end Module

section Counts

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {J' : H'.StructureFamily}

/-- The operation on the element of a chord counts the curves with that chord, if it starts at the
generator. -/
theorem typeAOperation_chordElement (x y : H.Generator) (c : Fin (4 * k) × Fin (4 * k)) :
    H.typeAOperation J x [chordElement Z {c}] y =
      H.curveCount J x y [{c}] * (chordElement Z {c}).coeffAt (H.occupied x) {c} := by
  classical
  have h0 : ∀ ρ, ρ ≠ {c} → (chordElement Z {c}).coeffAt (H.occupied x) ρ = 0 := fun ρ hρ => by
    rw [FloerTheory.BorderedTwist.coeffAt_chordElement, if_neg fun h => hρ h.1]
  have h1 : (if h : [chordElement Z {c}].length = 1 ∧ x = y then
      ([chordElement Z {c}][0]'(by simp)).coeffAt (H.occupied x) ∅ else 0) = 0 := by
    split_ifs
    · exact h0 ∅ (by simp)
    · rfl
  rw [typeAOperation, h1, zero_add, Finset.sum_eq_single fun _ => {c}]
  · simp [inputCoefficient, occupiedAfter]
  · intro ρ _ hρ
    have : ρ 0 ≠ {c} := fun h => hρ (funext fun i => by rw [Fin.fin_one_eq_zero i, h])
    simp [inputCoefficient, occupiedAfter, h0 _ this]
  · simp

/-- In a nice diagram there are no operations with two or more inputs. -/
theorem typeAOperation_eq_zero_of_isNice (hn : Gluing.IsNiceBordered H)
    (hJ : J ∈ H.admissibleStructures) {as : List (MatchedAlgebra Z)} (has : 2 ≤ as.length)
    (x y : H.Generator) : H.typeAOperation J x as y = 0 := by
  obtain ⟨V, hV, hJ⟩ := hJ
  rw [typeAOperation, dif_neg (by omega), zero_add]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  rw [FloerTheory.BorderedNice.curveCount_eq_zero_of_two_le hn hV hJ (by simpa using has), zero_mul]

/-- **Elimination of pairs, in terms of counts.**  Only the curves without chords and with one
chord between different pairs are counted. -/
theorem isHomotopyEquivalent_of_eliminationCount
    (hdB : ∀ b ∈ chordSubalgebra Z, (borderedDGA Z).d b ∈ chordSubalgebra Z)
    (hB : ∀ a, (borderedDGA Z).d a ∈ chordSubalgebra Z →
      ∃ a', a + (borderedDGA Z).d a' ∈ chordSubalgebra Z)
    (hn : Gluing.IsNiceBordered H) (hn' : Gluing.IsNiceBordered H')
    {P : Type*} [Fintype P] {M M' : AInfinityModule (borderedDGA Z)}
    (σ : H'.Generator ≃ (H.Generator ⊕ P) ⊕ P) (φ : H.Generator → P → ZMod 2) (r : P → ℝ)
    (hi : ∀ x, H'.occupied (σ.symm (.inl (.inl x))) = H.occupied x)
    (hφ : ∀ x p, φ x p ≠ 0 → H'.occupied (σ.symm (.inr p)) = H.occupied x)
    (hd : ∀ p, H'.curveCount J' (σ.symm (.inr p)) (σ.symm (.inl (.inr p))) [] = 1)
    (ht : ∀ p q, H'.curveCount J' (σ.symm (.inr p)) (σ.symm (.inl (.inr q))) [] ≠ 0 → p ≠ q →
      r p < r q)
    (hz : ∀ x q, H'.curveCount J' (σ.symm (.inl (.inl x))) (σ.symm (.inl (.inr q))) [] =
      ∑ p, φ x p * H'.curveCount J' (σ.symm (.inr p)) (σ.symm (.inl (.inr q))) [])
    (h₁ : ∀ c ∈ properChords Z, ∀ x q,
      H'.curveCount J' (σ.symm (.inl (.inl x))) (σ.symm (.inl (.inr q))) [{c}] = 0)
    (h₂ : ∀ c ∈ properChords Z, ∀ p q,
      H'.curveCount J' (σ.symm (.inr p)) (σ.symm (.inl (.inr q))) [{c}] = 0)
    (hc : ∀ ρs, (ρs = [] ∨ ∃ c ∈ properChords Z, ρs = [{c}]) → ∀ x y, H.curveCount J x y ρs =
      H'.curveCount J' (σ.symm (.inl (.inl x))) (σ.symm (.inl (.inl y))) ρs +
        ∑ p, φ x p * H'.curveCount J' (σ.symm (.inr p)) (σ.symm (.inl (.inl y))) ρs)
    (hM : H.IsTypeAModule J M) (hM' : H'.IsTypeAModule J' M') : M.IsHomotopyEquivalent M' := by
  have := hM.fintype
  obtain ⟨hJ, e, he, ho⟩ := hM
  obtain ⟨hJ', e', he', ho'⟩ := hM'
  let τ : M'.Gen ≃ (M.Gen ⊕ P) ⊕ P := (e'.trans σ).trans
    (Equiv.sumCongr (Equiv.sumCongr e.symm (Equiv.refl P)) (Equiv.refl P))
  have h1 : ∀ x, e' (τ.symm (.inl (.inl x))) = σ.symm (.inl (.inl (e x))) := fun x => by simp [τ]
  have h2 : ∀ q, e' (τ.symm (.inl (.inr q))) = σ.symm (.inl (.inr q)) := fun q => by simp [τ]
  have h3 : ∀ p, e' (τ.symm (.inr p)) = σ.symm (.inr p) := fun p => by simp [τ]
  refine isHomotopyEquivalent_of_elimination hdB hB (fun as has => ?_) (fun as has => ?_) τ
    (fun x p => φ (e x) p) r ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext a b
    exact (ho as a b).trans (typeAOperation_eq_zero_of_isNice hn hJ has _ _)
  · ext a b
    exact (ho' as a b).trans (typeAOperation_eq_zero_of_isNice hn' hJ' has _ _)
  · exact fun x => by rw [he, he', h1, hi]
  · exact fun x p h => by rw [he, he', h3, hφ _ _ h]
  · exact fun p => by rw [ho', h2, h3, typeAOperation_nil, hd]
  · intro p q h hpq
    rw [ho', h2, h3, typeAOperation_nil] at h
    exact ht p q h hpq
  · intro x q
    simp only [ho', h1, h2, h3, typeAOperation_nil]
    exact hz _ _
  · rintro _ ⟨c, hc, rfl⟩ x q
    rw [ho', h1, h2, typeAOperation_chordElement, h₁ c hc, zero_mul]
  · rintro _ ⟨c, hc, rfl⟩ p q
    rw [ho', h2, h3, typeAOperation_chordElement, h₂ c hc, zero_mul]
  · rintro _ (rfl | ⟨_, ⟨c, hcc, rfl⟩, rfl⟩) x y
    · simp only [ho, ho', h1, h3, typeAOperation_nil]
      exact hc [] (.inl rfl) _ _
    · simp only [ho, ho', h1, h3, typeAOperation_chordElement, hi]
      rw [hc _ (.inr ⟨c, hcc, rfl⟩), add_mul, Finset.sum_mul]
      refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
      by_cases h0 : φ (e x) p = 0
      · simp [h0]
      · rw [hφ _ _ h0, mul_assoc]

/-- **Nice diagrams with the same counts.**  The modules of two nice diagrams are equivalent if the
numbers of curves without chords and with one chord agree. -/
theorem isHomotopyEquivalent_of_curveCount_eq
    (hdB : ∀ b ∈ chordSubalgebra Z, (borderedDGA Z).d b ∈ chordSubalgebra Z)
    (hB : ∀ a, (borderedDGA Z).d a ∈ chordSubalgebra Z →
      ∃ a', a + (borderedDGA Z).d a' ∈ chordSubalgebra Z)
    (hn : Gluing.IsNiceBordered H) (hn' : Gluing.IsNiceBordered H')
    {M M' : AInfinityModule (borderedDGA Z)} (e : H.Generator ≃ H'.Generator)
    (hi : ∀ x, H'.occupied (e x) = H.occupied x)
    (hc : ∀ ρs, (ρs = [] ∨ ∃ c ∈ properChords Z, ρs = [{c}]) → ∀ x y,
      H.curveCount J x y ρs = H'.curveCount J' (e x) (e y) ρs)
    (hM : H.IsTypeAModule J M) (hM' : H'.IsTypeAModule J' M') : M.IsHomotopyEquivalent M' := by
  refine isHomotopyEquivalent_of_eliminationCount (P := Empty) hdB hB hn hn'
    (e.symm.trans ((Equiv.sumEmpty _ Empty).symm.trans (Equiv.sumEmpty _ Empty).symm))
    (fun _ => Empty.elim) Empty.elim (fun x => ?_) (fun _ => Empty.rec) Empty.rec Empty.rec
    (fun _ => Empty.rec) (fun _ _ _ => Empty.rec) (fun _ _ => Empty.rec) (fun ρs hρ x y => ?_) hM
    hM'
  · simpa using hi x
  · simpa using hc ρs hρ x y

end Counts

end FurtherProofs
