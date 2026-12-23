/-
Braid words and states of given content on tensor powers of quantum symmetric powers.
-/
import Canon.Lemmas.Links2.Proofs.SymColour.BraidSite
import Canon.Published2.SymmetricPowerStates
import Canon.Published2.YangBaxter.BraidWord

/-!
# Braid words on tensor powers of quantum symmetric powers

The proofs on the HOMFLY polynomial coloured by symmetric powers let a braid word on `k` strands act
on the combinations of states of monomials of its strands (`Homfly.SymColour.symWord`), the first
letter first.  On the tensor power of the `n`-th quantum symmetric power of the vector
representation this is the official operator `Published2.YangBaxter.wordOperator` of the reversed
word, for the braiding of the symmetric power with itself.

The states of given content of the proofs, `Homfly.SymColour.contentStates`, are the official weight
states `Published2.QuantumSymmetricPower.weightStates`.

## Main results

* `Published2.Links.SymColour.symWord_stateMap`: the two operators of a braid word agree.
* `Published2.Links.SymColour.contentStates_eq`: the two sets of states agree.
-/

noncomputable section

open QuantumGroup QuantumInvariant QuantumGroup.CartanDatum
open Homfly.SymColour hiding qInt qInt_zero
open Published2.QuantumSymmetricPower
open scoped TensorProduct

namespace Published2.Links.SymColour

section Word

variable {K : Type*} [Field K] {m n k : ℕ} {s : Kˣ} (hs : ¬ IsOfFinOrder s) {w₀ : List (Fin m)}
  (hw₀ : (typeA m).IsLongestWord w₀)

include hw₀ in
/-- The matrix of the braiding is invertible. -/
theorem letterMatrix_mul_inv : letterMatrix hs n w₀ * (letterMatrix hs n w₀)⁻¹ = 1 := by
  have h : letterMatrix hs n w₀ * Matrix.of (fun r c : Mono m n × Mono m n =>
      symBraidInv (s ^ (typeA m).index) c.1.1 c.2.1 (r.1.1, r.2.1)) = 1 := by
    rw [← braiding_mul_symBraidInv hs hw₀ (n := n) (n' := n), Matrix.smul_mul, ← Matrix.mul_smul]
    rfl
  rw [Matrix.inv_eq_right_inv h, h]

variable (n) in
/-- The braiding of the `n`-th quantum symmetric power with itself in the normalisation of the
proofs, as an automorphism of the tensor square. -/
def letterEquiv : Power K m n ⊗[K] Power K m n ≃ₗ[K] Power K m n ⊗[K] Power K m n :=
  Matrix.toLinOfInv (pairBasis K m n) (pairBasis K m n) (letterMatrix_mul_inv hs hw₀)
    (mul_eq_one_comm.1 (letterMatrix_mul_inv hs hw₀))

/-- **Braid words.**  A braid word acts on the states of monomials of degree `n` in the colours
`0, …, m`, the first letter first, as the official operator of the reversed word for the braiding of
the `n`-th quantum symmetric power with itself.  The parameter is `s ^ D`, where `s` is no root of
unity. -/
theorem symWord_stateMap (w : List (Fin (k - 1) × Bool)) (x : ⨂[K]^k (Power K m n)) :
    symWord (s ^ (typeA m).index) w (stateMap K m n k x) =
      stateMap K m n k (YangBaxter.wordOperator (letterEquiv n hs hw₀) k w.reverse x) := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    rw [symWord, LinearMap.comp_apply, symSite_stateMap hs hw₀, ih, YangBaxter.wordOperator,
      YangBaxter.wordOperator, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, Module.End.mul_apply]
    congr 4
    split_ifs <;> rfl

end Word

section States

variable {m : ℕ}

/-- **States of given content.**  For a content `μ` in the colours `0, …, m` the states of `k`
strands with `n` boxes on each strand and `μ c` boxes of each colour `c` are the official states of
weight `μ` in the tensor product of `k` symmetric powers of degree `n`. -/
theorem contentStates_eq (k n : ℕ) {μ : ℕ →₀ ℕ} (hμ : μ.support ⊆ Finset.range (m + 1)) :
    contentStates k n μ = (weightStates (m + 1) (fun _ : Fin k => n) fun i => μ i).image
      fun t j => (SymmetricPower.monoEquiv m n (t j)).1 := by
  have hval : ∀ (a : Finset.finAntidiagonal (m + 1) n) (i : Fin (m + 1)),
      (SymmetricPower.monoEquiv m n a).1 i = a.1 i := fun a i =>
    Nat.cast_injective (SymmetricPower.vec_monoEquiv a i)
  ext f
  simp only [contentStates, weightStates, Finset.mem_filter, Finset.mem_piAntidiag,
    Finset.mem_image, Finset.mem_univ, true_and, implies_true, and_true]
  constructor
  · rintro ⟨rfl, hn⟩
    have hf : ∀ j, f j ∈ (Finset.range (m + 1)).finsuppAntidiag n := fun j => by
      have hj : (f j).support ⊆ Finset.range (m + 1) := fun c hc => hμ <| by
        rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at *
        exact fun h => hc (Finset.sum_eq_zero_iff.1 h j (Finset.mem_univ j))
      exact Finset.mem_finsuppAntidiag.2
        ⟨(Finsupp.sum_of_support_subset _ hj _ fun _ _ => rfl).symm.trans (hn j), hj⟩
    refine ⟨fun j => (SymmetricPower.monoEquiv m n).symm ⟨f j, hf j⟩, ?_, ?_⟩
    · ext i
      rw [Finset.sum_apply, Finsupp.finsetSum_apply]
      rfl
    · funext j
      rw [Equiv.apply_symm_apply]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Finsupp.ext fun c => ?_, fun j => ?_⟩
    · rw [Finsupp.finsetSum_apply]
      by_cases hc : c < m + 1
      · refine Eq.trans (Finset.sum_congr rfl fun j _ => hval (t j) ⟨c, hc⟩) ?_
        rw [← Finset.sum_apply, ht]
      · rw [Finsupp.notMem_support_iff.1 fun h => hc (Finset.mem_range.1 (hμ h))]
        exact Finset.sum_eq_zero fun j _ => (SymmetricPower.monoEquiv m n (t j)).apply_eq_zero
          (by omega)
    · have h := Finset.mem_finsuppAntidiag.1 (SymmetricPower.monoEquiv m n (t j)).2
      exact (Finsupp.sum_of_support_subset _ h.2 _ fun _ _ => rfl).trans h.1

end States

end Published2.Links.SymColour
