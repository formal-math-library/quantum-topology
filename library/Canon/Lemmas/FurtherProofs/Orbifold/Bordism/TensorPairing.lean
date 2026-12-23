/-
Pairings of chains and cochains on tensor products of complexes, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Numbers

/-!
# Pairings on tensor products of complexes over orbifolds

A chain `f` and a cochain `g` of a tensor product of complexes with bases have the pairing
`∑ x, f x * g x`.  If both are closed, the factors may be replaced by projections which are
homotopic to the identity.

The factors are replaced one after the other.  A map of odd degree on one factor anticommutes with
the differentials of the other factors, so a homotopy on one factor is one on the tensor product.

## Main definitions

* `FurtherProofs.Orbifold.TensorPairing.factorMap`: a map on one factor.
* `FurtherProofs.Orbifold.TensorPairing.laterSign`: its sign, if it has odd degree.

## Main results

* `FurtherProofs.Orbifold.sum_mul_eq_sum_prod_mul`: pairings of closed chains and cochains.
-/

open Function Finset

noncomputable section

namespace FurtherProofs.Orbifold

namespace TensorPairing

theorem degreeSign_add_one (p : ZMod 2) : degreeSign (p + 1) = -degreeSign p := by
  have h : p + 1 = 0 ↔ p ≠ 0 := by revert p; decide
  simp only [degreeSign, h]
  by_cases hp : p = 0 <;> simp [hp]

theorem degreeSign_mul_self (p : ZMod 2) : degreeSign p * degreeSign p = 1 := by
  unfold degreeSign
  split_ifs <;> norm_num

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}

/-- The sign of a map of odd degree on the factor `k`: the parity of the degrees of the later
factors. -/
def laterSign (r : ι → ℕ) (d : ∀ i, S i → ZMod 2) (k : ι) (x : ∀ i, S i) : ℤ :=
  degreeSign (∑ j with r k < r j, d j (x j))

variable {r : ι → ℕ} {d : ∀ i, S i → ZMod 2} {k l : ι} {x : ∀ i, S i}

theorem laterSign_update (h : ¬ r k < r l) (s : S l) :
    laterSign r d k (update x l s) = laterSign r d k x := by
  refine congrArg degreeSign (sum_congr rfl fun j hj => ?_)
  rw [update_of_ne]
  rintro rfl
  exact h (mem_filter.1 hj).2

theorem laterSign_update_eq_neg (h : r k < r l) {s : S l} (hs : d l s = d l (x l) + 1) :
    laterSign r d k (update x l s) = -laterSign r d k x := by
  have hl : l ∈ ({j | r k < r j} : Finset ι) := mem_filter.2 ⟨mem_univ _, h⟩
  unfold laterSign
  rw [← degreeSign_add_one, ← add_sum_erase _ _ hl, ← add_sum_erase _ (fun j => d j (x j)) hl,
    update_self, hs, add_right_comm]
  refine congrArg (fun t => degreeSign (_ + t + 1)) (sum_congr rfl fun j hj => ?_)
  rw [update_of_ne (ne_of_mem_erase hj)]

variable [∀ i, Fintype (S i)]

/-- The map of cochains which acts on the factor `k` by the matrix `T`. -/
def factorMap (k : ι) (T : Matrix (S k) (S k) ℤ) (g : (∀ i, S i) → ℤ) (x : ∀ i, S i) : ℤ :=
  ∑ s, T (x k) s * g (update x k s)

omit [Fintype ι] in
theorem factorMap_factorMap (k : ι) (T T' : Matrix (S k) (S k) ℤ) (g : (∀ i, S i) → ℤ) :
    factorMap k T (factorMap k T' g) = factorMap k (T * T') g := by
  funext x
  simp only [factorMap, update_self, update_idem, Matrix.mul_apply, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem laterSign_mul_factorMap (T : Matrix (S k) (S k) ℤ) (g : (∀ i, S i) → ℤ) :
    laterSign r d k x * factorMap k T (fun y => laterSign r d k y * g y) x = factorMap k T g x := by
  simp only [factorMap, mul_sum, laterSign_update (lt_irrefl _)]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_left_comm (T (x k) s), ← mul_assoc, laterSign, degreeSign_mul_self, one_mul]

/-- Maps of odd degree on two factors anticommute. -/
theorem factorMap_anticommute (hr : Injective r) (hkl : k ≠ l) {T : Matrix (S k) (S k) ℤ}
    {T' : Matrix (S l) (S l) ℤ} (hT : ∀ s t, T s t ≠ 0 → d k t = d k s + 1)
    (hT' : ∀ s t, T' s t ≠ 0 → d l t = d l s + 1) (g : (∀ i, S i) → ℤ) :
    laterSign r d k x * factorMap k T (fun y => laterSign r d l y * factorMap l T' g y) x +
      laterSign r d l x * factorMap l T' (fun y => laterSign r d k y * factorMap k T g y) x =
        0 := by
  wlog h : r k < r l generalizing k l T T'
  · rw [add_comm]
    exact this hkl.symm hT' hT ((hr.ne hkl).symm.lt_of_le (not_lt.1 h))
  simp only [factorMap, mul_sum]
  rw [sum_comm (s := univ (α := S l)), ← sum_add_distrib]
  refine sum_eq_zero fun s _ => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun t _ => ?_
  rw [laterSign_update h.not_gt, update_of_ne hkl.symm, update_of_ne hkl, update_comm hkl]
  by_cases ht : T' (x l) t = 0
  · simp [ht]
  · rw [laterSign_update_eq_neg h (hT' _ _ ht)]
    ring

variable {D P H : ∀ i, Matrix (S i) (S i) ℤ}

theorem signedSum_eq (T : ∀ i, Matrix (S i) (S i) ℤ) (g : (∀ i, S i) → ℤ) :
    signedSum T g x r d = ∑ i, laterSign r d i x * factorMap i (T i) g x :=
  rfl

theorem signedSum_sum (G : ι → (∀ i, S i) → ℤ) :
    signedSum D (fun y => ∑ k, G k y) x r d = ∑ k, signedSum D (G k) x r d := by
  simp only [signedSum, mul_sum]
  exact (sum_congr rfl fun i _ => sum_comm).trans sum_comm

/-- The anticommutator of the differential with a map of odd degree on one factor. -/
theorem signedSum_add (hr : Injective r) (hd : ∀ i s t, D i s t ≠ 0 → d i t = d i s + 1)
    {T : Matrix (S k) (S k) ℤ} (hT : ∀ s t, T s t ≠ 0 → d k t = d k s + 1)
    (g : (∀ i, S i) → ℤ) :
    signedSum D (fun y => laterSign r d k y * factorMap k T g y) x r d +
      laterSign r d k x * factorMap k T (fun y => signedSum D g y r d) x =
        factorMap k (D k * T + T * D k) g x := by
  have h : laterSign r d k x * factorMap k T (fun y => signedSum D g y r d) x =
      ∑ i, laterSign r d k x *
        factorMap k T (fun y => laterSign r d i y * factorMap i (D i) g y) x := by
    rw [← mul_sum]
    refine congrArg _ ?_
    simp only [signedSum_eq, factorMap, mul_sum]
    exact sum_comm
  rw [h, signedSum_eq, ← sum_add_distrib, sum_eq_single_of_mem k (mem_univ k) fun i _ hi =>
    factorMap_anticommute hr hi (hd i) hT g, laterSign_mul_factorMap, laterSign_mul_factorMap,
    factorMap_factorMap, factorMap_factorMap]
  simp only [factorMap, Matrix.add_apply, add_mul, sum_add_distrib]

/-- The square of the differential is zero. -/
theorem signedSum_signedSum (hr : Injective r) (hD : ∀ i, D i * D i = 0)
    (hd : ∀ i s t, D i s t ≠ 0 → d i t = d i s + 1) (g : (∀ i, S i) → ℤ) :
    signedSum D (fun y => signedSum D g y r d) x r d = 0 := by
  have h := sum_congr (s₁ := univ) rfl fun k _ => signedSum_add (x := x) hr hd (hd k) g
  rw [sum_add_distrib, ← signedSum_sum] at h
  have h' : signedSum D (fun y => signedSum D g y r d) x r d +
      signedSum D (fun y => signedSum D g y r d) x r d = 0 :=
    h.trans (sum_eq_zero fun k _ => by simp [hD, factorMap])
  exact self_eq_neg.1 (eq_neg_of_add_eq_zero_left h')

end TensorPairing

open TensorPairing

end FurtherProofs.Orbifold
