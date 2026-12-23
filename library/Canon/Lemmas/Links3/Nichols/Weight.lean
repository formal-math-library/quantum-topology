import Canon.Lemmas.Links3.Nichols.SkewDerivation
import Canon.RepresentationTheory.QuantumGroup.LusztigAlgebra.Basic

/-!
# Skew derivations of the free algebra and weights

The free algebra on generators `x i` is graded by the free abelian group on symbols `α i`, and the
skew derivation `∂ i` lowers the weight by `α i`.

## Main results

* `Published3.Nichols.rightDerivation_mem_weightSpace`: this fact.
* `Published3.Nichols.algebraMapInv_wordDerivation_of_ne`: an iterated skew derivative along a word
  of another weight has no constant term.
-/

namespace Published3.Nichols

open FreeAlgebra

variable {k I : Type*} [Field k]

/-- A change of scale of the generators multiplies a word by a scalar. -/
theorem rescale_word (c : I → kˣ) (u : List I) :
    rescale c (u.map (ι k)).prod = ((u.map fun i => (c i : k)).prod) • (u.map (ι k)).prod := by
  induction u with
  | nil => simp
  | cons j u ih => simp [ih, smul_smul, mul_comm]

variable [DecidableEq I] (q : I → I → kˣ)

/-- The skew derivation `∂ i` lowers the weight by `α i`. -/
theorem rightDerivation_mem_weightSpace {ν : I →₀ ℤ} {a : FreeAlgebra k I}
    (ha : a ∈ weightSpace k I ν) (i : I) :
    rightDerivation q i a ∈ weightSpace k I (ν - Finsupp.single i 1) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, rfl, rfl⟩ := ha
    induction u with
    | nil => simp
    | cons j u ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, rightDerivation_mul,
        rightDerivation_ι, rescale_word]
      refine add_mem ?_ ?_
      · rw [add_sub_assoc]
        exact SetLike.mul_mem_graded (Submodule.subset_span ⟨[j], by simp, by simp⟩) ih
      · split_ifs with h
        · subst h
          rw [one_mul, add_sub_cancel_left]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl, rfl⟩)
        · simp
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- An iterated skew derivative along a word of another weight has no constant term. -/
theorem algebraMapInv_wordDerivation_of_ne {ν : I →₀ ℤ} {a : FreeAlgebra k I}
    (ha : a ∈ weightSpace k I ν) {w : List I} (h : (w.map fun i => Finsupp.single i 1).sum ≠ ν) :
    algebraMapInv (wordDerivation q w a) = 0 := by
  induction w using List.reverseRecOn generalizing a ν with
  | nil =>
    rw [wordDerivation_nil]
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨u, hu, rfl⟩ := ha
      cases u with
      | nil => exact absurd hu h
      | cons j u => simp [algebraMapInv]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul r a _ ha => rw [map_smul, ha, smul_zero]
  | append_singleton w i ih =>
    rw [wordDerivation_concat]
    refine ih (rightDerivation_mem_weightSpace q ha i) fun hw => h ?_
    simp [hw]

end Published3.Nichols
