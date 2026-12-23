/-
Pairings of chains and cochains on tensor products of complexes.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Numbers

/-!
# Pairings on tensor products of complexes

A chain `f` and a cochain `g` of a tensor product of complexes with bases have the pairing
`∑ x, f x * g x`.  If both are closed, the factors may be replaced by projections which are
homotopic to the identity.

The factors are replaced one after the other.  A map of odd degree on one factor anticommutes with
the differentials of the other factors, so a homotopy on one factor is one on the tensor product.

## Main definitions

* `FurtherProofs.InstantonKnot.TensorPairing.factorMap`: a map on one factor.
* `FurtherProofs.InstantonKnot.TensorPairing.laterSign`: its sign, if it has odd degree.

## Main results

* `FurtherProofs.InstantonKnot.sum_mul_eq_sum_prod_mul`: pairings of closed chains and cochains.
-/

open Function Finset

noncomputable section

namespace FurtherProofs.InstantonKnot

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
def laterSign (r : ι → ℕ) (d : ∀ i, S i → ZMod 2) (k : ι) (x : ∀ i, S i) : ℂ :=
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
def factorMap (k : ι) (T : Matrix (S k) (S k) ℂ) (g : (∀ i, S i) → ℂ) (x : ∀ i, S i) : ℂ :=
  ∑ s, T (x k) s * g (update x k s)

omit [Fintype ι] in
theorem factorMap_factorMap (k : ι) (T T' : Matrix (S k) (S k) ℂ) (g : (∀ i, S i) → ℂ) :
    factorMap k T (factorMap k T' g) = factorMap k (T * T') g := by
  funext x
  simp only [factorMap, update_self, update_idem, Matrix.mul_apply, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

/-- The adjoint of a map on one factor is given by the transpose. -/
theorem sum_mul_factorMap (k : ι) (T : Matrix (S k) (S k) ℂ) (f g : (∀ i, S i) → ℂ) :
    ∑ x, f x * factorMap k T g x = ∑ x, factorMap k T.transpose f x * g x := by
  have h : Involutive fun p : (∀ i, S i) × S k => (update p.1 k p.2, p.1 k) := fun p => by simp
  simp only [factorMap, mul_sum, sum_mul, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv h.toPerm _ _ fun p => ?_
  simp only [Involutive.coe_toPerm, update_self, update_idem, update_eq_self,
    Matrix.transpose_apply]
  ring

theorem laterSign_mul_factorMap (T : Matrix (S k) (S k) ℂ) (g : (∀ i, S i) → ℂ) :
    laterSign r d k x * factorMap k T (fun y => laterSign r d k y * g y) x = factorMap k T g x := by
  simp only [factorMap, mul_sum, laterSign_update (lt_irrefl _)]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_left_comm (T (x k) s), ← mul_assoc, laterSign, degreeSign_mul_self, one_mul]

/-- Maps of odd degree on two factors anticommute. -/
theorem factorMap_anticommute (hr : Injective r) (hkl : k ≠ l) {T : Matrix (S k) (S k) ℂ}
    {T' : Matrix (S l) (S l) ℂ} (hT : ∀ s t, T s t ≠ 0 → d k t = d k s + 1)
    (hT' : ∀ s t, T' s t ≠ 0 → d l t = d l s + 1) (g : (∀ i, S i) → ℂ) :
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

variable {D P H : ∀ i, Matrix (S i) (S i) ℂ}

theorem signedSum_eq (T : ∀ i, Matrix (S i) (S i) ℂ) (g : (∀ i, S i) → ℂ) :
    signedSum T g x r d = ∑ i, laterSign r d i x * factorMap i (T i) g x :=
  rfl

theorem signedSum_sub (g h : (∀ i, S i) → ℂ) :
    signedSum D (fun y => g y - h y) x r d = signedSum D g x r d - signedSum D h x r d := by
  simp only [signedSum, mul_sub, sum_sub_distrib]

theorem signedSum_sum (G : ι → (∀ i, S i) → ℂ) :
    signedSum D (fun y => ∑ k, G k y) x r d = ∑ k, signedSum D (G k) x r d := by
  simp only [signedSum, mul_sum]
  exact (sum_congr rfl fun i _ => sum_comm).trans sum_comm

/-- The adjoint of the differential is given by the transposes. -/
theorem sum_mul_signedSum (f g : (∀ i, S i) → ℂ) :
    ∑ x, f x * signedSum D g x r d =
      ∑ x, signedSum (fun i => (D i).transpose) f x r d * g x := by
  simp only [signedSum_eq, mul_sum, sum_mul]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun x i => _ * g x)]
  refine sum_congr rfl fun i _ => ?_
  have h := sum_mul_factorMap i (D i) (fun x => f x * laterSign r d i x) g
  refine (sum_congr rfl fun x _ => (mul_assoc _ _ _).symm).trans (h.trans ?_)
  refine sum_congr rfl fun x _ => congrArg (· * g x) ?_
  simp only [factorMap, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [laterSign_update (lt_irrefl _)]
  ring

/-- A closed chain is orthogonal to coboundaries. -/
theorem sum_mul_signedSum_eq_zero {f : (∀ i, S i) → ℂ}
    (hf : ∀ x, signedSum (fun i => (D i).transpose) f x r d = 0) (g : (∀ i, S i) → ℂ) :
    ∑ x, f x * signedSum D g x r d = 0 := by
  rw [sum_mul_signedSum]
  exact sum_eq_zero fun x _ => by rw [hf, zero_mul]

/-- The anticommutator of the differential with a map of odd degree on one factor. -/
theorem signedSum_add (hr : Injective r) (hd : ∀ i s t, D i s t ≠ 0 → d i t = d i s + 1)
    {T : Matrix (S k) (S k) ℂ} (hT : ∀ s t, T s t ≠ 0 → d k t = d k s + 1)
    (g : (∀ i, S i) → ℂ) :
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
    (hd : ∀ i s t, D i s t ≠ 0 → d i t = d i s + 1) (g : (∀ i, S i) → ℂ) :
    signedSum D (fun y => signedSum D g y r d) x r d = 0 := by
  have h := sum_congr (s₁ := univ) rfl fun k _ => signedSum_add (x := x) hr hd (hd k) g
  rw [sum_add_distrib, ← signedSum_sum] at h
  have h' : signedSum D (fun y => signedSum D g y r d) x r d +
      signedSum D (fun y => signedSum D g y r d) x r d = 0 :=
    h.trans (sum_eq_zero fun k _ => by simp [hD, factorMap])
  exact self_eq_neg.1 (eq_neg_of_add_eq_zero_left h')

end TensorPairing

open TensorPairing

/-- **Pairings of closed chains and cochains** of a tensor product of complexes: the factors may be
replaced by projections which are homotopic to the identity. -/
theorem sum_mul_eq_sum_prod_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {D P H : ∀ i, Matrix (S i) (S i) ℂ} {r : ι → ℕ}
    (hr : Injective r) {d : ∀ i, S i → ZMod 2} (hD : ∀ i, D i * D i = 0)
    (hd : ∀ i s t, D i s t ≠ 0 → d i t = d i s + 1)
    (hH : ∀ i s t, H i s t ≠ 0 → d i s = d i t + 1)
    (hP : ∀ i, 1 - P i = D i * H i + H i * D i) {f g : (∀ i, S i) → ℂ}
    (hf : ∀ x, signedSum (fun i => (D i).transpose) f x r d = 0)
    (hg : ∀ x, signedSum D g x r d = 0) :
    ∑ x, f x * g x = ∑ x, ∑ y, f x * (∏ i, P i (x i) (y i)) * g y := by
  have hH' (i s t) (h : H i s t ≠ 0) : d i t = d i s + 1 := by
    rw [hH i s t h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hK (k : ι) {g : (∀ i, S i) → ℂ} (hg : ∀ x, signedSum D g x r d = 0) (x) :
      factorMap k (P k) g x =
        g x - signedSum D (fun y => laterSign r d k y * factorMap k (H k) g y) x r d := by
    have h := signedSum_add (x := x) hr hd (hH' k) g
    simp only [hg, ← hP, factorMap, mul_zero, sum_const_zero, add_zero, Matrix.sub_apply, sub_mul,
      sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true,
      update_eq_self] at h
    simp only [factorMap]
    rw [h, sub_sub_cancel]
  suffices h : ∀ (A : Finset ι) {g : (∀ i, S i) → ℂ}, (∀ x, signedSum D g x r d = 0) →
      ∑ x, f x * g x = ∑ x, ∑ y, f x * (∏ i, (if i ∈ A then P i else 1) (x i) (y i)) * g y by
    simpa using h univ hg
  intro A
  induction A using Finset.induction_on with
  | empty => simp [Matrix.one_apply, prod_ite_zero, ← funext_iff]
  | insert k A hk ih =>
    intro g hg
    have h1 := ih (g := factorMap k (P k) g) fun x => by
      rw [funext (hK k hg), signedSum_sub, hg, signedSum_signedSum hr hD hd, sub_zero]
    have h2 : ∑ x, f x * g x = ∑ x, f x * factorMap k (P k) g x := by
      simp only [hK k hg, mul_sub, sum_sub_distrib, sum_mul_signedSum_eq_zero hf, sub_zero]
    rw [h2, h1]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul_factorMap k (P k) (fun y => f x * ∏ i, (if i ∈ A then P i else 1) (x i) (y i)) g]
    refine sum_congr rfl fun y _ => congrArg (· * g y) ?_
    have h3 (s) : ∏ i, (if i ∈ A then P i else 1) (x i) (update y k s i) =
        (1 : Matrix (S k) (S k) ℂ) (x k) s * ∏ i ∈ univ.erase k,
          (if i ∈ insert k A then P i else 1) (x i) (y i) := by
      rw [← mul_prod_erase univ _ (mem_univ k), if_neg hk, update_self]
      refine congrArg _ (prod_congr rfl fun i hi => ?_)
      rw [update_of_ne (ne_of_mem_erase hi)]
      simp only [mem_insert, ne_of_mem_erase hi, false_or]
    simp only [factorMap, h3, Matrix.one_apply]
    rw [← mul_prod_erase univ _ (mem_univ k), if_pos (mem_insert_self k A)]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true,
      Matrix.transpose_apply]
    exact mul_left_comm _ _ _

end FurtherProofs.InstantonKnot
