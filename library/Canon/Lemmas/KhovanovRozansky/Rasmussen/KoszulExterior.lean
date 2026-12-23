import Canon.Lemmas.KhovanovRozansky.Rasmussen.KoszulIdentities
import Canon.Lemmas.MatrixFactorization.Closed
import Canon.MatrixFactorization.Koszul
import Canon.MatrixFactorization.Tensor

/-!
# Exterior coordinates on tensor products of Koszul factorizations of rank one

The tensor product of the Koszul factorizations `{a_r, b_r}` of rank one of a finite sequence of
pairs is free on the subsets `I` of the index set, and in the coefficients at these subsets its
differential is the sum of the exterior multiplication by the vector `a` and the contraction
with the covector `b`: this is the form in which Rasmussen writes the factorization of a
resolution of a braid diagram.  This file sets up these coordinates one tensor factor at a time.

## Main definitions and results

* `KhovanovRozansky.Rasmussen.wedge_shift`, `wedge_shiftCons`, `contract_shift`,
  `contract_shiftCons`: the two operators on the subsets of `Fin (m + 1)`, split according to
  whether a subset contains the first index.
* `KhovanovRozansky.Rasmussen.consLinear`: the coefficients on the subsets of `Fin (m + 1)` of a
  tensor of a vector with two coordinates and a family of coefficients on the subsets of `Fin m`.
* `KhovanovRozansky.Rasmussen.RankOneCoord`: coordinates of rank one on a graded factorization,
  in which it is a Koszul factorization `{a, b}` with shifted gradings.
* `KhovanovRozansky.Rasmussen.ExteriorCoord`: exterior coordinates on a graded factorization,
  in which its differential is `wedge a + contract b`; `ExteriorCoord.isHomogeneous_iff`
  describes the homogeneous elements by their coefficients.
* `KhovanovRozansky.Rasmussen.RankOneCoord.cons`: exterior coordinates on a tensor product
  with a factor of rank one in front; `cons_toLin_map_left`, `cons_toLin_map_right`: diagonal
  maps of a factor stay diagonal.
* `KhovanovRozansky.Rasmussen.RankOneCoord.single`, `ExteriorCoord.unit`: the coordinates of
  one factor and of the unit factorization.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky
namespace Rasmussen

section Split

variable {m : ℕ}

/-- A set of indices of `Fin m`, moved up by one in `Fin (m + 1)`. -/
def shift (J : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  J.map (Fin.succEmb m)

/-- A set of indices of `Fin m`, moved up by one in `Fin (m + 1)`, together with the first
index. -/
def shiftCons (J : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  insert 0 (shift J)

/-- The indices `j` of `Fin m` such that `j + 1` lies in a set of indices of `Fin (m + 1)`. -/
def tail (S : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter fun j => j.succ ∈ S

theorem succ_mem_shift {J : Finset (Fin m)} {j : Fin m} : j.succ ∈ shift J ↔ j ∈ J := by
  simp [shift]

theorem zero_notMem_shift (J : Finset (Fin m)) : (0 : Fin (m + 1)) ∉ shift J := by
  simp [shift, Fin.succ_ne_zero]

theorem zero_mem_shiftCons (J : Finset (Fin m)) : (0 : Fin (m + 1)) ∈ shiftCons J :=
  Finset.mem_insert_self _ _

theorem succ_mem_shiftCons {J : Finset (Fin m)} {j : Fin m} : j.succ ∈ shiftCons J ↔ j ∈ J := by
  simp [shiftCons, succ_mem_shift, Fin.succ_ne_zero]

theorem card_shift (J : Finset (Fin m)) : (shift J).card = J.card :=
  Finset.card_map _

theorem card_shiftCons (J : Finset (Fin m)) : (shiftCons J).card = J.card + 1 := by
  rw [shiftCons, Finset.card_insert_of_notMem (zero_notMem_shift J), card_shift]

theorem tail_shift (J : Finset (Fin m)) : tail (shift J) = J := by
  ext j
  simp [tail, succ_mem_shift]

theorem tail_shiftCons (J : Finset (Fin m)) : tail (shiftCons J) = J := by
  ext j
  simp [tail, succ_mem_shiftCons]

theorem shift_tail {S : Finset (Fin (m + 1))} (h : (0 : Fin (m + 1)) ∉ S) : shift (tail S) = S := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [zero_notMem_shift, h]
  · simp [succ_mem_shift, tail]

theorem shiftCons_tail {S : Finset (Fin (m + 1))} (h : (0 : Fin (m + 1)) ∈ S) :
    shiftCons (tail S) = S := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [zero_mem_shiftCons, h]
  · simp [succ_mem_shiftCons, tail]

/-- Two functions on the sets of indices of `Fin (m + 1)` are equal when they agree on the sets
without the first index and on the sets with the first index. -/
theorem funext_shift {α : Type*} {f g : Finset (Fin (m + 1)) → α}
    (h0 : ∀ J, f (shift J) = g (shift J)) (h1 : ∀ J, f (shiftCons J) = g (shiftCons J)) :
    f = g := by
  funext S
  by_cases h : (0 : Fin (m + 1)) ∈ S
  · rw [← shiftCons_tail h]
    exact h1 _
  · rw [← shift_tail h]
    exact h0 _

theorem compl_shift (J : Finset (Fin m)) : (shift J)ᶜ = shiftCons Jᶜ := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [zero_notMem_shift, zero_mem_shiftCons]
  · simp [succ_mem_shift, succ_mem_shiftCons]

theorem compl_shiftCons (J : Finset (Fin m)) : (shiftCons J)ᶜ = shift Jᶜ := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [zero_notMem_shift, zero_mem_shiftCons]
  · simp [succ_mem_shift, succ_mem_shiftCons]

theorem erase_succ_shift (j : Fin m) (J : Finset (Fin m)) :
    (shift J).erase j.succ = shift (J.erase j) := by
  ext i
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [zero_notMem_shift]
  · simp [succ_mem_shift]

theorem erase_succ_shiftCons (j : Fin m) (J : Finset (Fin m)) :
    (shiftCons J).erase j.succ = shiftCons (J.erase j) := by
  ext i
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [zero_mem_shiftCons, (Fin.succ_ne_zero j).symm]
  · simp [succ_mem_shiftCons]

theorem erase_zero_shiftCons (J : Finset (Fin m)) : (shiftCons J).erase 0 = shift J :=
  Finset.erase_insert (zero_notMem_shift J)

theorem insert_succ_shift (j : Fin m) (J : Finset (Fin m)) :
    insert j.succ (shift J) = shift (insert j J) := by
  ext i
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [zero_notMem_shift, (Fin.succ_ne_zero j).symm]
  · simp [succ_mem_shift]

theorem insert_succ_shiftCons (j : Fin m) (J : Finset (Fin m)) :
    insert j.succ (shiftCons J) = shiftCons (insert j J) := by
  ext i
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [zero_mem_shiftCons]
  · simp [succ_mem_shiftCons]

variable {A : Type*} [CommRing A]

theorem koszulSign_zero (S : Finset (Fin (m + 1))) : (koszulSign 0 S : A) = 1 := by
  have : S.filter (· < (0 : Fin (m + 1))) = ∅ :=
    Finset.filter_false_of_mem fun i _ => Fin.not_lt_zero i
  rw [koszulSign, this, Finset.card_empty, pow_zero]

theorem koszulSign_succ_shift (j : Fin m) (J : Finset (Fin m)) :
    (koszulSign j.succ (shift J) : A) = koszulSign j J := by
  have : ((shift J).filter (· < j.succ)).card = (J.filter (· < j)).card := by
    rw [shift, Finset.filter_map, Finset.card_map]
    exact congrArg Finset.card (Finset.filter_congr fun i _ => Fin.succ_lt_succ_iff)
  rw [koszulSign, koszulSign, this]

theorem koszulSign_succ_shiftCons (j : Fin m) (J : Finset (Fin m)) :
    (koszulSign j.succ (shiftCons J) : A) = -koszulSign j J := by
  have : ((shiftCons J).filter (· < j.succ)).card = (J.filter (· < j)).card + 1 := by
    rw [shiftCons, Finset.filter_insert, if_pos (Fin.succ_pos j),
      Finset.card_insert_of_notMem (fun h => zero_notMem_shift J (Finset.mem_filter.1 h).1)]
    congr 1
    rw [shift, Finset.filter_map, Finset.card_map]
    exact congrArg Finset.card (Finset.filter_congr fun i _ => Fin.succ_lt_succ_iff)
  rw [koszulSign, koszulSign, this, pow_succ, mul_neg_one]

/-- The exterior multiplication at a set without the first index. -/
theorem wedge_shift (a : Fin (m + 1) → A) (y : Finset (Fin (m + 1)) → A) (J : Finset (Fin m)) :
    wedge a y (shift J) = wedge (fun r => a r.succ) (fun J' => y (shift J')) J := by
  rw [wedge_apply, wedge_apply, shift, Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  show koszulSign r.succ (shift J) * a r.succ * y ((shift J).erase r.succ) = _
  rw [koszulSign_succ_shift, erase_succ_shift]

/-- The exterior multiplication at a set with the first index. -/
theorem wedge_shiftCons (a : Fin (m + 1) → A) (y : Finset (Fin (m + 1)) → A)
    (J : Finset (Fin m)) :
    wedge a y (shiftCons J)
      = a 0 * y (shift J) - wedge (fun r => a r.succ) (fun J' => y (shiftCons J')) J := by
  rw [wedge_apply, wedge_apply, shiftCons, Finset.sum_insert (zero_notMem_shift J),
    koszulSign_zero, one_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · rw [← shiftCons, erase_zero_shiftCons]
  · rw [shift, Finset.sum_map]
    refine Finset.sum_congr rfl fun r _ => ?_
    show koszulSign r.succ (shiftCons J) * a r.succ * y ((shiftCons J).erase r.succ) = _
    rw [koszulSign_succ_shiftCons, erase_succ_shiftCons]
    ring

/-- The contraction at a set without the first index. -/
theorem contract_shift (b : Fin (m + 1) → A) (y : Finset (Fin (m + 1)) → A)
    (J : Finset (Fin m)) :
    contract b y (shift J)
      = b 0 * y (shiftCons J) + contract (fun r => b r.succ) (fun J' => y (shift J')) J := by
  rw [contract_coeff, contract_coeff, compl_shift, shiftCons,
    Finset.sum_insert (zero_notMem_shift _), koszulSign_zero, one_mul]
  congr 1
  rw [shift, Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  show koszulSign r.succ (shift J) * b r.succ * y (insert r.succ (shift J)) = _
  rw [koszulSign_succ_shift, insert_succ_shift]

/-- The contraction at a set with the first index. -/
theorem contract_shiftCons (b : Fin (m + 1) → A) (y : Finset (Fin (m + 1)) → A)
    (J : Finset (Fin m)) :
    contract b y (shiftCons J)
      = -contract (fun r => b r.succ) (fun J' => y (shiftCons J')) J := by
  rw [contract_coeff, contract_coeff, compl_shiftCons, shift, Finset.sum_map,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  show koszulSign r.succ (shiftCons J) * b r.succ * y (insert r.succ (shiftCons J)) = _
  rw [koszulSign_succ_shiftCons, insert_succ_shiftCons]
  ring

end Split

section Cons

open scoped TensorProduct

variable {ι : Type} {n m : ℕ}

/-- The set of indices of `Fin (m + 1)` given by a generator of a rank one factorization and a
set of indices of `Fin m`: the set moved up by one, with the first index added for the odd
generator. -/
def consEquiv (m : ℕ) : Fin 2 × Finset (Fin m) ≃ Finset (Fin (m + 1)) where
  toFun x := if x.1 = 0 then shift x.2 else shiftCons x.2
  invFun S := (if (0 : Fin (m + 1)) ∈ S then 1 else 0, tail S)
  left_inv := by
    rintro ⟨i, I⟩
    fin_cases i
    · simp [zero_notMem_shift, tail_shift]
    · simp [zero_mem_shiftCons, tail_shiftCons]
  right_inv S := by
    by_cases h : (0 : Fin (m + 1)) ∈ S
    · simp [h, shiftCons_tail]
    · simp [h, shift_tail]

/-- The family of coefficients on the subsets of `Fin (m + 1)` made from a vector with two
coordinates and a family of coefficients on the subsets of `Fin m`: the coefficient at a set
without the first index is the product of the first coordinate with the coefficient at the set
moved down, and at a set with the first index it is the product with the second coordinate. -/
noncomputable def consLinear (ι : Type) (m : ℕ) :
    (Fin 2 → MvPolynomial ι ℚ) ⊗[MvPolynomial ι ℚ] (Finset (Fin m) → MvPolynomial ι ℚ)
      →ₗ[MvPolynomial ι ℚ] (Finset (Fin (m + 1)) → MvPolynomial ι ℚ) :=
  TensorProduct.lift (LinearMap.mk₂ (MvPolynomial ι ℚ)
    (fun u z S => u (if (0 : Fin (m + 1)) ∈ S then 1 else 0) * z (tail S))
    (fun u u' z => by funext S; simp [add_mul])
    (fun c u z => by funext S; simp [mul_assoc])
    (fun u z z' => by funext S; simp [mul_add])
    (fun c u z => by funext S; simp [mul_left_comm]))

theorem consLinear_tmul_shift (u : Fin 2 → MvPolynomial ι ℚ)
    (z : Finset (Fin m) → MvPolynomial ι ℚ) (J : Finset (Fin m)) :
    consLinear ι m (u ⊗ₜ[MvPolynomial ι ℚ] z) (shift J) = u 0 * z J := by
  show u (if (0 : Fin (m + 1)) ∈ shift J then 1 else 0) * z (tail (shift J)) = _
  rw [if_neg (zero_notMem_shift J), tail_shift]

theorem consLinear_tmul_shiftCons (u : Fin 2 → MvPolynomial ι ℚ)
    (z : Finset (Fin m) → MvPolynomial ι ℚ) (J : Finset (Fin m)) :
    consLinear ι m (u ⊗ₜ[MvPolynomial ι ℚ] z) (shiftCons J) = u 1 * z J := by
  show u (if (0 : Fin (m + 1)) ∈ shiftCons J then 1 else 0) * z (tail (shiftCons J)) = _
  rw [if_pos (zero_mem_shiftCons J), tail_shiftCons]

/-- The map `consLinear` takes the tensor product of two basis vectors to the basis vector of the
set given by `consEquiv`. -/
theorem consLinear_single_tmul_single (i : Fin 2) (I : Finset (Fin m)) :
    consLinear ι m ((Pi.single i 1 : Fin 2 → MvPolynomial ι ℚ)
        ⊗ₜ[MvPolynomial ι ℚ] (Pi.single I 1 : Finset (Fin m) → MvPolynomial ι ℚ))
      = Pi.single (consEquiv m (i, I)) 1 := by
  classical
  refine funext_shift (fun J => ?_) (fun J => ?_)
  · rw [consLinear_tmul_shift]
    fin_cases i
    · show (Pi.single (0 : Fin 2) (1 : MvPolynomial ι ℚ) : Fin 2 → MvPolynomial ι ℚ) 0 * _
        = (Pi.single (shift I) 1 : Finset (Fin (m + 1)) → MvPolynomial ι ℚ) (shift J)
      rw [Pi.single_eq_same, one_mul]
      by_cases h : J = I
      · subst h
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h,
          Pi.single_eq_of_ne fun h' => h (by rw [← tail_shift J, h', tail_shift])]
    · show (Pi.single (1 : Fin 2) (1 : MvPolynomial ι ℚ) : Fin 2 → MvPolynomial ι ℚ) 0 * _
        = (Pi.single (shiftCons I) 1 : Finset (Fin (m + 1)) → MvPolynomial ι ℚ) (shift J)
      rw [Pi.single_eq_of_ne (by decide), zero_mul,
        Pi.single_eq_of_ne fun h' => zero_notMem_shift J (by
          rw [h']
          exact zero_mem_shiftCons I)]
  · rw [consLinear_tmul_shiftCons]
    fin_cases i
    · show (Pi.single (0 : Fin 2) (1 : MvPolynomial ι ℚ) : Fin 2 → MvPolynomial ι ℚ) 1 * _
        = (Pi.single (shift I) 1 : Finset (Fin (m + 1)) → MvPolynomial ι ℚ) (shiftCons J)
      rw [Pi.single_eq_of_ne (by decide), zero_mul,
        Pi.single_eq_of_ne fun h' => zero_notMem_shift I (by
          rw [← h']
          exact zero_mem_shiftCons J)]
    · show (Pi.single (1 : Fin 2) (1 : MvPolynomial ι ℚ) : Fin 2 → MvPolynomial ι ℚ) 1 * _
        = (Pi.single (shiftCons I) 1 : Finset (Fin (m + 1)) → MvPolynomial ι ℚ) (shiftCons J)
      rw [Pi.single_eq_same, one_mul]
      by_cases h : J = I
      · subst h
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h,
          Pi.single_eq_of_ne fun h' => h (by rw [← tail_shiftCons J, h', tail_shiftCons])]

/-- The number of elements of the set given by `consEquiv`, modulo two. -/
theorem card_consEquiv (i : Fin 2) (I : Finset (Fin m)) :
    (((consEquiv m (i, I)).card : ℕ) : ZMod 2) = (if i = 0 then 0 else 1) + ((I.card : ℕ) : ZMod 2) := by
  fin_cases i
  · show (((shift I).card : ℕ) : ZMod 2) = 0 + ((I.card : ℕ) : ZMod 2)
    rw [card_shift, zero_add]
  · show (((shiftCons I).card : ℕ) : ZMod 2) = 1 + ((I.card : ℕ) : ZMod 2)
    rw [card_shiftCons, Nat.cast_add, Nat.cast_one, add_comm]

/-- A sum over the set given by `consEquiv`. -/
theorem sum_consEquiv (f : Fin (m + 1) → ℤ) (i : Fin 2) (I : Finset (Fin m)) :
    ∑ r ∈ consEquiv m (i, I), f r = (if i = 0 then 0 else f 0) + ∑ r ∈ I, f r.succ := by
  fin_cases i
  · show ∑ r ∈ shift I, f r = 0 + ∑ r ∈ I, f r.succ
    rw [shift, Finset.sum_map, zero_add]
    rfl
  · show ∑ r ∈ shiftCons I, f r = f 0 + ∑ r ∈ I, f r.succ
    rw [shiftCons, Finset.sum_insert (zero_notMem_shift I), shift, Finset.sum_map]
    rfl

/-- The map `consLinear` carries the differential `δ ⊗ 1 + σ ⊗ (wedge a' + contract b')`, where
`δ` exchanges the two coordinates with the factors `a 0`, `b 0`, `σ` changes the sign of the
second coordinate and `a'`, `b'` are the families `a`, `b` without their first terms, to the
differential `wedge a + contract b`. -/
theorem consLinear_comp_of_apply (a b : Fin (m + 1) → MvPolynomial ι ℚ)
    {δ σ : (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)}
    (hσ0 : ∀ u, σ u 0 = u 0) (hσ1 : ∀ u, σ u 1 = -u 1) (hδ0 : ∀ u, δ u 0 = b 0 * u 1)
    (hδ1 : ∀ u, δ u 1 = a 0 * u 0) :
    consLinear ι m ∘ₗ (TensorProduct.map δ LinearMap.id
        + TensorProduct.map σ (wedge (fun r : Fin m => a r.succ) + contract fun r : Fin m => b r.succ))
      = (wedge a + contract b) ∘ₗ consLinear ι m := by
  refine TensorProduct.ext' fun u z => ?_
  have e0 : (fun J' => consLinear ι m (u ⊗ₜ[MvPolynomial ι ℚ] z) (shift J')) = u 0 • z :=
    funext fun J' => consLinear_tmul_shift u z J'
  have e1 : (fun J' => consLinear ι m (u ⊗ₜ[MvPolynomial ι ℚ] z) (shiftCons J')) = u 1 • z :=
    funext fun J' => consLinear_tmul_shiftCons u z J'
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
    TensorProduct.map_tmul, LinearMap.id_apply, map_add]
  refine funext_shift (fun J => ?_) (fun J => ?_)
  · simp only [LinearMap.add_apply, Pi.add_apply]
    rw [consLinear_tmul_shift, consLinear_tmul_shift, wedge_shift, contract_shift, e0,
      consLinear_tmul_shiftCons, hσ0, hδ0, map_smul, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [LinearMap.add_apply, Pi.add_apply]
    rw [consLinear_tmul_shiftCons, consLinear_tmul_shiftCons, wedge_shiftCons,
      contract_shiftCons, e1, consLinear_tmul_shift, hσ1, hδ1, map_smul, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

end Cons

section Coordinates

open scoped TensorProduct

variable {ι : Type} {n : ℕ}

/-- The coordinates of an element in a basis, carried to the standard basis of the functions on
another index set by a bijection of the index sets. -/
theorem basis_equiv_basisFun_apply {G η M : Type*} [Finite η] [AddCommGroup M]
    [Module (MvPolynomial ι ℚ) M] (b : Module.Basis G (MvPolynomial ι ℚ) M) (e : G ≃ η) (x : M)
    (i : η) :
    b.equiv (Pi.basisFun (MvPolynomial ι ℚ) η) e x i = b.repr x (e.symm i) := by
  classical
  have key : (LinearMap.proj i : (η → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] MvPolynomial ι ℚ) ∘ₗ
      (b.equiv (Pi.basisFun (MvPolynomial ι ℚ) η) e).toLinearMap =
        (Finsupp.lapply (e.symm i)) ∘ₗ b.repr.toLinearMap := by
    refine b.ext fun g => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
      Pi.basisFun_apply, LinearMap.proj_apply, Module.Basis.repr_self, Finsupp.lapply_apply,
      Pi.single_apply, Finsupp.single_apply]
    by_cases h : i = e g
    · rw [if_pos h, if_pos (by rw [h, Equiv.symm_apply_apply])]
    · rw [if_neg h, if_neg fun h' => h (by rw [h', Equiv.apply_symm_apply])]
  exact LinearMap.congr_fun key x

/-- Coordinates of rank one on a graded factorization: a bijection of its basis with `Fin 2`
for which the factorization is the Koszul factorization `{a, b}` with shifted gradings.  The
first basis element has parity `0` and degree `s`, the second has parity `1` and degree `s + c`,
and in the coordinates `u` of this basis the differential is
`(u 0, u 1) ↦ (b * u 1, a * u 0)`. -/
structure RankOneCoord {p : MvPolynomial ι ℚ} (M : GradedFactorization ι n p)
    (a b : MvPolynomial ι ℚ) (c s : ℤ) where
  /-- the bijection of the basis with `Fin 2` -/
  gen : M.Gen ≃ Fin 2
  parity_eq : ∀ g, M.parity g = if gen g = 0 then 0 else 1
  deg_eq : ∀ g, M.deg g = if gen g = 0 then s else s + c
  d_eq : ∀ x, M.basis.equiv (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)) gen (M.d x) =
    Matrix.toLin' !![0, b; a, 0] (M.basis.equiv (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)) gen x)

/-- Exterior coordinates on a graded factorization: a bijection of its basis with the subsets
of `Fin N` for which the factorization is the exterior model of the Koszul factorization of the
pairs `(a r, b r)` with shifted gradings.  The basis element of a set `I` has the parity of the
number of elements of `I` and the degree `s + ∑ r ∈ I, c r`, and in the coefficients of this
basis the differential is `wedge a + contract b`. -/
structure ExteriorCoord {p : MvPolynomial ι ℚ} (M : GradedFactorization ι n p) {N : ℕ}
    (a b : Fin N → MvPolynomial ι ℚ) (c : Fin N → ℤ) (s : ℤ) where
  /-- the bijection of the basis with the subsets of `Fin N` -/
  gen : M.Gen ≃ Finset (Fin N)
  parity_eq : ∀ g, M.parity g = ((gen g).card : ZMod 2)
  deg_eq : ∀ g, M.deg g = s + ∑ r ∈ gen g, c r
  d_eq : ∀ x, M.basis.equiv (Pi.basisFun (MvPolynomial ι ℚ) (Finset (Fin N))) gen (M.d x) =
    wedge a (M.basis.equiv (Pi.basisFun (MvPolynomial ι ℚ) (Finset (Fin N))) gen x) +
      contract b (M.basis.equiv (Pi.basisFun (MvPolynomial ι ℚ) (Finset (Fin N))) gen x)

namespace RankOneCoord

variable {p : MvPolynomial ι ℚ} {M : GradedFactorization ι n p} {a b : MvPolynomial ι ℚ}
  {c s : ℤ} (R : RankOneCoord M a b c s)

/-- The two coordinates of an element. -/
noncomputable def toLin : M.carrier ≃ₗ[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) :=
  M.basis.equiv (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)) R.gen

theorem toLin_apply (x : M.carrier) (i : Fin 2) : R.toLin x i = M.basis.repr x (R.gen.symm i) :=
  basis_equiv_basisFun_apply M.basis R.gen x i

theorem toLin_basis (g : M.Gen) : R.toLin (M.basis g) = Pi.single (R.gen g) 1 := by
  rw [toLin, Module.Basis.equiv_apply, Pi.basisFun_apply]

theorem toLin_d (x : M.carrier) :
    R.toLin (M.d x) = Matrix.toLin' !![0, b; a, 0] (R.toLin x) :=
  R.d_eq x

/-- The parity operator changes the sign of the second coordinate. -/
theorem toLin_sign (x : M.carrier) (i : Fin 2) :
    R.toLin (M.sign x) i = (if i = 0 then 1 else -1) * R.toLin x i := by
  rw [toLin_apply, toLin_apply, GradedFactorization.repr_sign, R.parity_eq,
    Equiv.apply_symm_apply]
  congr 1
  fin_cases i
  · simp [paritySign]
  · have : paritySign (1 : ZMod 2) = -1 := by decide
    simp [this]

end RankOneCoord

namespace ExteriorCoord

variable {p : MvPolynomial ι ℚ} {M : GradedFactorization ι n p} {N : ℕ}
  {a b : Fin N → MvPolynomial ι ℚ} {c : Fin N → ℤ} {s : ℤ} (C : ExteriorCoord M a b c s)

/-- The coefficients of an element at the subsets of `Fin N`. -/
noncomputable def toLin :
    M.carrier ≃ₗ[MvPolynomial ι ℚ] (Finset (Fin N) → MvPolynomial ι ℚ) :=
  M.basis.equiv (Pi.basisFun (MvPolynomial ι ℚ) (Finset (Fin N))) C.gen

theorem toLin_apply (x : M.carrier) (I : Finset (Fin N)) :
    C.toLin x I = M.basis.repr x (C.gen.symm I) :=
  basis_equiv_basisFun_apply M.basis C.gen x I

theorem toLin_d (x : M.carrier) :
    C.toLin (M.d x) = wedge a (C.toLin x) + contract b (C.toLin x) :=
  C.d_eq x

/-- An element is homogeneous of parity `e` and degree `j` when its coefficient at every set
`I` vanishes unless the number of elements of `I` has the parity `e`, and is homogeneous of
degree `j - s - ∑ r ∈ I, c r`. -/
theorem isHomogeneous_iff (e : ZMod 2) (j : ℤ) (x : M.carrier) :
    M.IsHomogeneous e j x ↔ ∀ I : Finset (Fin N), ((I.card : ZMod 2) ≠ e → C.toLin x I = 0) ∧
      HasDegree (C.toLin x I) (j - s - ∑ r ∈ I, c r) := by
  constructor
  · intro h I
    have h' := h (C.gen.symm I)
    rw [C.parity_eq, C.deg_eq, Equiv.apply_symm_apply, ← toLin_apply] at h'
    exact ⟨h'.1, h'.2.congr (by ring)⟩
  · intro h g
    have h' := h (C.gen g)
    rw [toLin_apply, Equiv.symm_apply_apply] at h'
    rw [C.parity_eq, C.deg_eq]
    exact ⟨h'.1, h'.2.congr (by ring)⟩

end ExteriorCoord

/-! ### The coordinates of the Koszul factorizations of rank one and of tensor products -/

/-- The standard basis of the functions on `Fin 2` is carried to itself by the identity. -/
theorem basisFun_equiv_refl (x : Fin 2 → MvPolynomial ι ℚ) :
    (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).equiv (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))
      (Equiv.refl (Fin 2)) x = x := by
  rw [Module.Basis.equiv_refl]
  rfl

/-- The coordinates of rank one of a Koszul factorization of rank one with its potential
rewritten and its grading shifted. -/
noncomputable def RankOneCoord.koszul {p a b : MvPolynomial ι ℚ} {k : ℤ} (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) (h : a * b = p) (s : ℤ) :
    RankOneCoord (((MatrixFactorization.koszul n a b k ha hb).ofEq h).gradingShift s) a b
      (n + 1 - k) s where
  gen := Equiv.refl (Fin 2)
  parity_eq _ := rfl
  deg_eq := fun (g : Fin 2) => by
    show (if g = 0 then (0 : ℤ) else n + 1 - k) + s = if g = 0 then s else s + (n + 1 - k)
    split_ifs <;> ring
  d_eq := fun (x : Fin 2 → MvPolynomial ι ℚ) =>
    (basisFun_equiv_refl (Matrix.toLin' !![0, b; a, 0] x)).trans
      (congrArg (Matrix.toLin' !![0, b; a, 0]) (basisFun_equiv_refl x).symm)

/-- The coordinates of the shifted Koszul factorization of rank one are its own. -/
theorem RankOneCoord.koszul_toLin {p a b : MvPolynomial ι ℚ} {k : ℤ} (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) (h : a * b = p) (s : ℤ) (x : Fin 2 → MvPolynomial ι ℚ) :
    (RankOneCoord.koszul (n := n) ha hb h s).toLin x = x :=
  basisFun_equiv_refl x

/-- The coordinates of rank one of a Koszul factorization of rank one. -/
noncomputable def RankOneCoord.koszulPlain {a b : MvPolynomial ι ℚ} {k : ℤ} (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) :
    RankOneCoord (MatrixFactorization.koszul n a b k ha hb) a b (n + 1 - k) 0 where
  gen := Equiv.refl (Fin 2)
  parity_eq _ := rfl
  deg_eq := fun (g : Fin 2) => by
    show (if g = 0 then (0 : ℤ) else n + 1 - k) = if g = 0 then 0 else 0 + (n + 1 - k)
    rw [zero_add]
  d_eq := fun (x : Fin 2 → MvPolynomial ι ℚ) =>
    (basisFun_equiv_refl (Matrix.toLin' !![0, b; a, 0] x)).trans
      (congrArg (Matrix.toLin' !![0, b; a, 0]) (basisFun_equiv_refl x).symm)

section Tensor

variable {p₀ p₁ : MvPolynomial ι ℚ} {M₀ : GradedFactorization ι n p₀}
  {M₁ : GradedFactorization ι n p₁} {a₀ b₀ : MvPolynomial ι ℚ} {c₀ s₀ : ℤ} {m : ℕ}
  {a b : Fin m → MvPolynomial ι ℚ} {c : Fin m → ℤ} {s : ℤ}

/-- The bijection of the basis of a tensor product with the subsets of `Fin (m + 1)`, and the
coefficients in it, for coordinates of rank one on the first factor and any bijection of the
basis of the second factor with the subsets of `Fin m`. -/
theorem basis_equiv_tensor (R : RankOneCoord M₀ a₀ b₀ c₀ s₀) (e : M₁.Gen ≃ Finset (Fin m)) :
    ((M₀.basis.tensorProduct M₁.basis).equiv
        (Pi.basisFun (MvPolynomial ι ℚ) (Finset (Fin (m + 1))))
        ((R.gen.prodCongr e).trans (consEquiv m))).toLinearMap =
      consLinear ι m ∘ₗ TensorProduct.map R.toLin.toLinearMap
        (M₁.basis.equiv (Pi.basisFun (MvPolynomial ι ℚ) (Finset (Fin m))) e).toLinearMap := by
  refine (M₀.basis.tensorProduct M₁.basis).ext fun g => ?_
  rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, LinearMap.comp_apply,
    Module.Basis.tensorProduct_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, R.toLin_basis, Module.Basis.equiv_apply, Pi.basisFun_apply,
    Pi.basisFun_apply, consLinear_single_tmul_single]
  rfl

/-- **Exterior coordinates of a tensor product.**  Coordinates of rank one on the first factor
and exterior coordinates on the second give exterior coordinates on the tensor product, with one
more pair in front. -/
noncomputable def RankOneCoord.cons (R : RankOneCoord M₀ a₀ b₀ c₀ s₀)
    (C : ExteriorCoord M₁ a b c s) :
    ExteriorCoord (M₀.tensor M₁) (Fin.cons a₀ a : Fin (m + 1) → MvPolynomial ι ℚ)
      (Fin.cons b₀ b : Fin (m + 1) → MvPolynomial ι ℚ) (Fin.cons c₀ c : Fin (m + 1) → ℤ)
      (s₀ + s) where
  gen := (R.gen.prodCongr C.gen).trans (consEquiv m)
  parity_eq g := by
    show M₀.parity g.1 + M₁.parity g.2 = (((consEquiv m (R.gen g.1, C.gen g.2)).card : ℕ) : ZMod 2)
    rw [card_consEquiv, R.parity_eq, C.parity_eq]
  deg_eq g := by
    show M₀.deg g.1 + M₁.deg g.2
      = s₀ + s + ∑ r ∈ consEquiv m (R.gen g.1, C.gen g.2), (Fin.cons c₀ c : Fin (m + 1) → ℤ) r
    rw [sum_consEquiv, R.deg_eq, C.deg_eq]
    simp only [Fin.cons_zero, Fin.cons_succ]
    split_ifs <;> ring
  d_eq x := by
    have key := basis_equiv_tensor R C.gen
    have hx : ∀ z, (M₀.tensor M₁).basis.equiv
        (Pi.basisFun (MvPolynomial ι ℚ) (Finset (Fin (m + 1))))
          ((R.gen.prodCongr C.gen).trans (consEquiv m)) z =
        consLinear ι m (TensorProduct.map R.toLin.toLinearMap C.toLin.toLinearMap z) :=
      fun z => LinearMap.congr_fun key z
    rw [hx, hx]
    have hd : (TensorProduct.map R.toLin.toLinearMap C.toLin.toLinearMap) ∘ₗ (M₀.tensor M₁).d =
        (TensorProduct.map (Matrix.toLin' !![0, b₀; a₀, 0]) LinearMap.id +
          TensorProduct.map (Matrix.toLin' !![1, 0; 0, (-1 : MvPolynomial ι ℚ)])
            (wedge (fun r : Fin m => (Fin.cons a₀ a : Fin (m + 1) → MvPolynomial ι ℚ) r.succ) +
              contract fun r : Fin m => (Fin.cons b₀ b : Fin (m + 1) → MvPolynomial ι ℚ) r.succ)) ∘ₗ
          TensorProduct.map R.toLin.toLinearMap C.toLin.toLinearMap := by
      refine TensorProduct.ext' fun u z => ?_
      show TensorProduct.map R.toLin.toLinearMap C.toLin.toLinearMap
          ((TensorProduct.map M₀.d LinearMap.id + TensorProduct.map M₀.sign M₁.d :
              M₀.carrier ⊗[MvPolynomial ι ℚ] M₁.carrier →ₗ[MvPolynomial ι ℚ]
                M₀.carrier ⊗[MvPolynomial ι ℚ] M₁.carrier)
            (u ⊗ₜ[MvPolynomial ι ℚ] z)) = _
      simp only [LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.map_tmul, map_add,
        LinearMap.id_apply, LinearEquiv.coe_coe, Fin.cons_succ]
      rw [R.toLin_d, C.toLin_d]
      congr 2
      funext i
      rw [R.toLin_sign, Matrix.toLin'_apply]
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hc := consLinear_comp_of_apply (Fin.cons a₀ a : Fin (m + 1) → MvPolynomial ι ℚ)
      (Fin.cons b₀ b : Fin (m + 1) → MvPolynomial ι ℚ)
      (δ := Matrix.toLin' !![0, b₀; a₀, 0])
      (σ := Matrix.toLin' !![1, 0; 0, (-1 : MvPolynomial ι ℚ)])
      (fun u => by
        rw [Matrix.toLin'_apply]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      (fun u => by
        rw [Matrix.toLin'_apply]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      (fun u => by
        rw [Matrix.toLin'_apply]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      (fun u => by
        rw [Matrix.toLin'_apply]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    exact (congrArg (consLinear ι m) (LinearMap.congr_fun hd x)).trans
      (LinearMap.congr_fun hc (TensorProduct.map R.toLin.toLinearMap C.toLin.toLinearMap x))

/-- The coefficients of a pure tensor in the exterior coordinates of a tensor product. -/
theorem RankOneCoord.cons_toLin_tmul (R : RankOneCoord M₀ a₀ b₀ c₀ s₀)
    (C : ExteriorCoord M₁ a b c s) (x : M₀.carrier) (y : M₁.carrier)
    (I : Finset (Fin (m + 1))) :
    (R.cons C).toLin (x ⊗ₜ[MvPolynomial ι ℚ] y) I =
      R.toLin x (if (0 : Fin (m + 1)) ∈ I then 1 else 0) * C.toLin y (tail I) :=
  congrFun (LinearMap.congr_fun (basis_equiv_tensor R C.gen) (x ⊗ₜ[MvPolynomial ι ℚ] y)) I

/-- A map of the first factor that is diagonal in the coordinates of rank one, with the
entries `u` and `v`, tensored with the identity, multiplies the coefficient at a set by `v` if
the set contains the first index and by `u` otherwise. -/
theorem RankOneCoord.cons_toLin_map_left {p₀' : MvPolynomial ι ℚ}
    {M₀' : GradedFactorization ι n p₀'} {a₀' b₀' : MvPolynomial ι ℚ} {c₀' s₀' : ℤ}
    (R : RankOneCoord M₀ a₀ b₀ c₀ s₀) (R' : RankOneCoord M₀' a₀' b₀' c₀' s₀')
    (C : ExteriorCoord M₁ a b c s) (E : M₀.carrier →ₗ[MvPolynomial ι ℚ] M₀'.carrier)
    (u v : MvPolynomial ι ℚ)
    (hE : ∀ x, R'.toLin (E x) = Matrix.toLin' !![u, 0; 0, v] (R.toLin x))
    (z : M₀.carrier ⊗[MvPolynomial ι ℚ] M₁.carrier) (I : Finset (Fin (m + 1))) :
    (R'.cons C).toLin (TensorProduct.map E LinearMap.id z) I =
      (if (0 : Fin (m + 1)) ∈ I then v else u) * (R.cons C).toLin z I := by
  have key : (LinearMap.proj I : (Finset (Fin (m + 1)) → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
        MvPolynomial ι ℚ) ∘ₗ (R'.cons C).toLin.toLinearMap ∘ₗ TensorProduct.map E LinearMap.id =
      (if (0 : Fin (m + 1)) ∈ I then v else u) •
        ((LinearMap.proj I : (Finset (Fin (m + 1)) → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
          MvPolynomial ι ℚ) ∘ₗ (R.cons C).toLin.toLinearMap) := by
    refine TensorProduct.ext' fun x y => ?_
    show (R'.cons C).toLin (E x ⊗ₜ[MvPolynomial ι ℚ] y) I =
      (if (0 : Fin (m + 1)) ∈ I then v else u) * (R.cons C).toLin (x ⊗ₜ[MvPolynomial ι ℚ] y) I
    rw [R'.cons_toLin_tmul C (E x) y I, R.cons_toLin_tmul C x y I, hE, Matrix.toLin'_apply]
    by_cases h : (0 : Fin (m + 1)) ∈ I
    · simp [h, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc]
    · simp [h, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc]
  exact LinearMap.congr_fun key z

/-- A map of the second factor that multiplies the coefficient at every set `J` by `f J`,
tensored with the identity of the first factor, multiplies the coefficient at a set `I` of the
tensor product by `f` of `I` without the first index. -/
theorem RankOneCoord.cons_toLin_map_right {p₁' : MvPolynomial ι ℚ}
    {M₁' : GradedFactorization ι n p₁'} {a' b' : Fin m → MvPolynomial ι ℚ} {c' : Fin m → ℤ}
    {s' : ℤ} (R : RankOneCoord M₀ a₀ b₀ c₀ s₀) (C : ExteriorCoord M₁ a b c s)
    (C' : ExteriorCoord M₁' a' b' c' s') (F : M₁.carrier →ₗ[MvPolynomial ι ℚ] M₁'.carrier)
    (f : Finset (Fin m) → MvPolynomial ι ℚ)
    (hF : ∀ y J, C'.toLin (F y) J = f J * C.toLin y J)
    (z : M₀.carrier ⊗[MvPolynomial ι ℚ] M₁.carrier) (I : Finset (Fin (m + 1))) :
    (R.cons C').toLin (TensorProduct.map LinearMap.id F z) I =
      f (tail I) * (R.cons C).toLin z I := by
  have key : (LinearMap.proj I : (Finset (Fin (m + 1)) → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
        MvPolynomial ι ℚ) ∘ₗ (R.cons C').toLin.toLinearMap ∘ₗ TensorProduct.map LinearMap.id F =
      f (tail I) •
        ((LinearMap.proj I : (Finset (Fin (m + 1)) → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
          MvPolynomial ι ℚ) ∘ₗ (R.cons C).toLin.toLinearMap) := by
    refine TensorProduct.ext' fun x y => ?_
    show (R.cons C').toLin (x ⊗ₜ[MvPolynomial ι ℚ] F y) I =
      f (tail I) * (R.cons C).toLin (x ⊗ₜ[MvPolynomial ι ℚ] y) I
    rw [R.cons_toLin_tmul C' x (F y) I, R.cons_toLin_tmul C x y I, hF]
    ring
  exact LinearMap.congr_fun key z

end Tensor

/-! ### The coordinates of a single factor and of the unit -/

/-- There is no exterior multiplication on the exterior algebra of the zero module. -/
theorem wedge_fin_zero {A : Type*} [CommRing A] (a : Fin 0 → A) (y : Finset (Fin 0) → A) :
    wedge a y = 0 := by
  funext I
  rw [wedge_apply]
  exact Finset.sum_eq_zero fun r _ => r.elim0

/-- There is no contraction on the exterior algebra of the zero module. -/
theorem contract_fin_zero {A : Type*} [CommRing A] (b : Fin 0 → A) (y : Finset (Fin 0) → A) :
    contract b y = 0 := by
  funext I
  rw [contract_coeff]
  exact Finset.sum_eq_zero fun r _ => r.elim0

/-- The exterior coordinates of the unit factorization: the exterior algebra of the zero
module. -/
noncomputable def ExteriorCoord.unit (a b : Fin 0 → MvPolynomial ι ℚ) (c : Fin 0 → ℤ) :
    ExteriorCoord (GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) fun _ => 0)
      a b c 0 where
  gen := Equiv.ofUnique Unit (Finset (Fin 0))
  parity_eq := fun (g : Unit) => by
    show (0 : ZMod 2) = (((Equiv.ofUnique Unit (Finset (Fin 0)) g).card : ℕ) : ZMod 2)
    rw [Finset.eq_empty_of_isEmpty (Equiv.ofUnique Unit (Finset (Fin 0)) g), Finset.card_empty,
      Nat.cast_zero]
  deg_eq := fun (g : Unit) => by
    show (0 : ℤ) = 0 + ∑ r ∈ Equiv.ofUnique Unit (Finset (Fin 0)) g, c r
    rw [Finset.eq_empty_of_isEmpty (Equiv.ofUnique Unit (Finset (Fin 0)) g), Finset.sum_empty,
      add_zero]
  d_eq x := by
    rw [wedge_fin_zero, contract_fin_zero, add_zero]
    exact map_zero _

section Single

variable {p₀ : MvPolynomial ι ℚ} {M₀ : GradedFactorization ι n p₀} {a₀ b₀ : MvPolynomial ι ℚ}
  {c₀ s₀ : ℤ}

/-- The coefficients of a factorization with coordinates of rank one, on the subsets of
`Fin 1`. -/
theorem basis_equiv_single (R : RankOneCoord M₀ a₀ b₀ c₀ s₀) :
    (M₀.basis.equiv (Pi.basisFun (MvPolynomial ι ℚ) (Finset (Fin 1)))
        (R.gen.trans ((Equiv.prodUnique (Fin 2) (Finset (Fin 0))).symm.trans
          (consEquiv 0)))).toLinearMap =
      consLinear ι 0 ∘ₗ (TensorProduct.mk (MvPolynomial ι ℚ) (Fin 2 → MvPolynomial ι ℚ)
        (Finset (Fin 0) → MvPolynomial ι ℚ)).flip (Pi.single ∅ 1) ∘ₗ R.toLin.toLinearMap := by
  refine M₀.basis.ext fun g => ?_
  rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, R.toLin_basis, LinearMap.flip_apply, TensorProduct.mk_apply,
    consLinear_single_tmul_single, Pi.basisFun_apply]
  rfl

/-- **Exterior coordinates of a factorization of rank one.**  Coordinates of rank one are
exterior coordinates with one pair. -/
noncomputable def RankOneCoord.single (R : RankOneCoord M₀ a₀ b₀ c₀ s₀)
    (a b : Fin 0 → MvPolynomial ι ℚ) (c : Fin 0 → ℤ) :
    ExteriorCoord M₀ (Fin.cons a₀ a : Fin 1 → MvPolynomial ι ℚ)
      (Fin.cons b₀ b : Fin 1 → MvPolynomial ι ℚ) (Fin.cons c₀ c : Fin 1 → ℤ) s₀ where
  gen := R.gen.trans ((Equiv.prodUnique (Fin 2) (Finset (Fin 0))).symm.trans (consEquiv 0))
  parity_eq g := by
    show M₀.parity g = (((consEquiv 0 (R.gen g, default)).card : ℕ) : ZMod 2)
    rw [card_consEquiv, R.parity_eq, Finset.eq_empty_of_isEmpty (default : Finset (Fin 0)),
      Finset.card_empty, Nat.cast_zero, add_zero]
  deg_eq g := by
    show M₀.deg g = s₀ + ∑ r ∈ consEquiv 0 (R.gen g, default), (Fin.cons c₀ c : Fin 1 → ℤ) r
    rw [sum_consEquiv, R.deg_eq, Finset.eq_empty_of_isEmpty (default : Finset (Fin 0)),
      Finset.sum_empty, add_zero, Fin.cons_zero]
    split_ifs <;> ring
  d_eq x := by
    have hx : ∀ z, M₀.basis.equiv (Pi.basisFun (MvPolynomial ι ℚ) (Finset (Fin 1)))
        (R.gen.trans ((Equiv.prodUnique (Fin 2) (Finset (Fin 0))).symm.trans (consEquiv 0))) z =
        consLinear ι 0 (R.toLin z ⊗ₜ[MvPolynomial ι ℚ] Pi.single ∅ 1) :=
      fun z => LinearMap.congr_fun (basis_equiv_single R) z
    rw [hx, hx, R.toLin_d]
    have hc := consLinear_comp_of_apply (Fin.cons a₀ a : Fin 1 → MvPolynomial ι ℚ)
      (Fin.cons b₀ b : Fin 1 → MvPolynomial ι ℚ)
      (δ := Matrix.toLin' !![0, b₀; a₀, 0])
      (σ := Matrix.toLin' !![1, 0; 0, (-1 : MvPolynomial ι ℚ)])
      (fun u => by
        rw [Matrix.toLin'_apply]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      (fun u => by
        rw [Matrix.toLin'_apply]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      (fun u => by
        rw [Matrix.toLin'_apply]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      (fun u => by
        rw [Matrix.toLin'_apply]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    have h2 := LinearMap.congr_fun hc
      (R.toLin x ⊗ₜ[MvPolynomial ι ℚ] (Pi.single ∅ 1 : Finset (Fin 0) → MvPolynomial ι ℚ))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.add_apply, wedge_fin_zero,
      contract_fin_zero, add_zero, TensorProduct.tmul_zero, add_zero] at h2
    exact h2

end Single

end Coordinates

end Rasmussen
end KhovanovRozansky
