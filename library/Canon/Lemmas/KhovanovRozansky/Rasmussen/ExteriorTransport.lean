import Canon.Lemmas.KhovanovRozansky.Rasmussen.ExteriorReindex
import Canon.Lemmas.KhovanovRozansky.Rasmussen.KoszulExterior

/-!
# Exterior coordinates in another order of the index set

Exterior coordinates on a graded factorization (`KhovanovRozansky.Rasmussen.ExteriorCoord`)
write its elements by their coefficients at the subsets of `Fin N`.  Along a bijection of
`Fin N` with an ordered index set the coefficients are written at the subsets of that set, with
the sign of the permutation that sorts a subset; a further diagonal sign `(-1) ^ (k + |I ∩ s|)`
changes the signs of the Koszul pairs at the indices of `s`.  This file describes the
differential, the homogeneous elements and the diagonal maps in the new coordinates.

## Main definitions and results

* `KhovanovRozansky.Rasmussen.exteriorTwist`: the diagonal sign.
* `KhovanovRozansky.Rasmussen.ExteriorCoord.reindexLin`: the new coordinates.
* `KhovanovRozansky.Rasmussen.ExteriorCoord.reindexLin_d`: the differential is
  `wedge + contract` of the reindexed pairs, with the opposite entries on `s`.
* `KhovanovRozansky.Rasmussen.ExteriorCoord.isHomogeneous_iff_reindexLin`: the homogeneous
  elements.
* `KhovanovRozansky.Rasmussen.ExteriorCoord.reindexLin_map`: diagonal maps stay diagonal.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

namespace Rasmussen

section Transport

variable {ι : Type} {n : ℕ} {κ : Type} [LinearOrder κ]

/-- The square of a power of `-1` is `1`. -/
theorem neg_one_pow_mul_self {A : Type*} [CommRing A] (k : ℕ) :
    (-1 : A) ^ k * (-1) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- The diagonal sign on the families of coefficients: the coefficient at a set `I` is
multiplied by `(-1) ^ (k + |I ∩ s|)`. -/
def exteriorTwist {A : Type*} [CommRing A] (k : ℕ) (s : Finset κ) :
    (Finset κ → A) ≃ₗ[A] (Finset κ → A) where
  toFun y I := (-1) ^ (k + (I ∩ s).card) * y I
  invFun y I := (-1) ^ (k + (I ∩ s).card) * y I
  map_add' y z := funext fun I => mul_add _ _ _
  map_smul' c y := funext fun I => mul_left_comm _ _ _
  left_inv y := funext fun I => by
    show (-1) ^ (k + (I ∩ s).card) * ((-1) ^ (k + (I ∩ s).card) * y I) = y I
    rw [← mul_assoc, neg_one_pow_mul_self, one_mul]
  right_inv y := funext fun I => by
    show (-1) ^ (k + (I ∩ s).card) * ((-1) ^ (k + (I ∩ s).card) * y I) = y I
    rw [← mul_assoc, neg_one_pow_mul_self, one_mul]

/-- The coefficients of the diagonal sign. -/
theorem exteriorTwist_apply {A : Type*} [CommRing A] (k : ℕ) (s : Finset κ) (y : Finset κ → A)
    (I : Finset κ) : exteriorTwist k s y I = (-1) ^ (k + (I ∩ s).card) * y I :=
  rfl

/-- The diagonal sign is the sign `(-1) ^ k` times the sign of the number of elements in `s`. -/
theorem exteriorTwist_eq_smul {A : Type*} [CommRing A] (k : ℕ) (s : Finset κ) (y : Finset κ → A) :
    exteriorTwist k s y = (-1 : A) ^ k • fun I => (-1) ^ (I ∩ s).card * y I :=
  funext fun I => by
    rw [exteriorTwist_apply, Pi.smul_apply, smul_eq_mul, pow_add, mul_assoc]

/-- Changing the sign of the entries on `s` twice gives the entries back. -/
theorem neg_on_neg_on {A : Type*} [CommRing A] (s : Finset κ) (a : κ → A) :
    (fun r => if r ∈ s then -(if r ∈ s then -a r else a r) else if r ∈ s then -a r else a r) = a :=
  funext fun r => by
    by_cases h : r ∈ s
    · rw [if_pos h, if_pos h, neg_neg]
    · rw [if_neg h, if_neg h]

/-- The diagonal sign carries the exterior multiplication by `a` to the exterior multiplication
by the vector with the opposite entries on `s`. -/
theorem exteriorTwist_wedge {A : Type*} [CommRing A] (k : ℕ) (s : Finset κ) (a : κ → A)
    (y : Finset κ → A) :
    exteriorTwist k s (wedge a y) =
      wedge (fun r => if r ∈ s then -a r else a r) (exteriorTwist k s y) := by
  rw [exteriorTwist_eq_smul, exteriorTwist_eq_smul, map_smul,
    wedge_twist s (fun r => if r ∈ s then -a r else a r) y, neg_on_neg_on]

/-- The diagonal sign carries the contraction with `b` to the contraction with the covector
with the opposite entries on `s`. -/
theorem exteriorTwist_contract [Fintype κ] {A : Type*} [CommRing A] (k : ℕ) (s : Finset κ)
    (b : κ → A) (y : Finset κ → A) :
    exteriorTwist k s (contract b y) =
      contract (fun r => if r ∈ s then -b r else b r) (exteriorTwist k s y) := by
  rw [exteriorTwist_eq_smul, exteriorTwist_eq_smul, map_smul,
    contract_twist s (fun r => if r ∈ s then -b r else b r) y, neg_on_neg_on]

/-- A power of `-1` does not change the degree of a polynomial. -/
theorem hasDegree_neg_one_pow_mul_iff (k : ℕ) (q : MvPolynomial ι ℚ) (d : ℤ) :
    HasDegree ((-1) ^ k * q) d ↔ HasDegree q d := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, one_mul]
  · rw [h.neg_one_pow, neg_one_mul]
    exact ⟨fun hq => by simpa using hq.neg, fun hq => hq.neg⟩

variable {p : MvPolynomial ι ℚ} {M : GradedFactorization ι n p} {N : ℕ}
  {a b : Fin N → MvPolynomial ι ℚ} {c : Fin N → ℤ} {s₀ : ℤ}

/-- The coefficients of an element in exterior coordinates, written on the subsets of another
ordered index set along a bijection `σ`, with the sorting sign of `σ` and the diagonal sign
`(-1) ^ (k + |I ∩ s|)`. -/
noncomputable def ExteriorCoord.reindexLin (C : ExteriorCoord M a b c s₀) (σ : Fin N ≃ κ) (k : ℕ)
    (s : Finset κ) : M.carrier ≃ₗ[MvPolynomial ι ℚ] (Finset κ → MvPolynomial ι ℚ) :=
  C.toLin.trans ((exteriorReindex σ).trans (exteriorTwist k s))

/-- The coefficients in the new coordinates: those at the preimage of the set, with the two
signs. -/
theorem ExteriorCoord.reindexLin_apply (C : ExteriorCoord M a b c s₀) (σ : Fin N ≃ κ) (k : ℕ)
    (s : Finset κ) (x : M.carrier) (I : Finset κ) :
    C.reindexLin σ k s x I = (-1) ^ (k + (I ∩ s).card) *
      ((-1) ^ inversions σ (I.map σ.symm.toEmbedding) * C.toLin x (I.map σ.symm.toEmbedding)) :=
  rfl

/-- In the new coordinates the differential is the exterior multiplication by the reindexed
vector plus the contraction with the reindexed covector, with the opposite entries on `s`. -/
theorem ExteriorCoord.reindexLin_d [Fintype κ] (C : ExteriorCoord M a b c s₀) (σ : Fin N ≃ κ)
    (k : ℕ) (s : Finset κ) (x : M.carrier) :
    C.reindexLin σ k s (M.d x) =
      wedge (fun r => if r ∈ s then -a (σ.symm r) else a (σ.symm r)) (C.reindexLin σ k s x) +
        contract (fun r => if r ∈ s then -b (σ.symm r) else b (σ.symm r))
          (C.reindexLin σ k s x) := by
  show exteriorTwist k s (exteriorReindex σ (C.toLin (M.d x))) =
    wedge (fun r => if r ∈ s then -a (σ.symm r) else a (σ.symm r))
        (exteriorTwist k s (exteriorReindex σ (C.toLin x))) +
      contract (fun r => if r ∈ s then -b (σ.symm r) else b (σ.symm r))
        (exteriorTwist k s (exteriorReindex σ (C.toLin x)))
  rw [C.toLin_d, map_add, exteriorReindex_wedge, exteriorReindex_contract, map_add,
    exteriorTwist_wedge, exteriorTwist_contract]

/-- The homogeneous elements in the new coordinates: the coefficient at a set `I` vanishes
unless the number of elements of `I` has the parity of the element, and is homogeneous of the
degree of the element minus the degree of the basis element of `I`. -/
theorem ExteriorCoord.isHomogeneous_iff_reindexLin (C : ExteriorCoord M a b c s₀)
    (σ : Fin N ≃ κ) (k : ℕ) (s : Finset κ) (e : ZMod 2) (j : ℤ) (x : M.carrier) :
    M.IsHomogeneous e j x ↔ ∀ I : Finset κ,
      ((I.card : ZMod 2) ≠ e → C.reindexLin σ k s x I = 0) ∧
        HasDegree (C.reindexLin σ k s x I) (j - s₀ - ∑ r ∈ I, c (σ.symm r)) := by
  rw [C.isHomogeneous_iff]
  have key : ∀ I : Finset κ,
      (((I.card : ZMod 2) ≠ e → C.reindexLin σ k s x I = 0) ∧
        HasDegree (C.reindexLin σ k s x I) (j - s₀ - ∑ r ∈ I, c (σ.symm r))) ↔
      ((((I.map σ.symm.toEmbedding).card : ZMod 2) ≠ e →
          C.toLin x (I.map σ.symm.toEmbedding) = 0) ∧
        HasDegree (C.toLin x (I.map σ.symm.toEmbedding))
          (j - s₀ - ∑ r ∈ I.map σ.symm.toEmbedding, c r)) := by
    intro I
    have hz : C.reindexLin σ k s x I = 0 ↔ C.toLin x (I.map σ.symm.toEmbedding) = 0 := by
      rw [C.reindexLin_apply, ← mul_assoc, ← pow_add]
      constructor
      · intro h
        have h' := congrArg (fun q => (-1) ^ (k + (I ∩ s).card +
          inversions σ (I.map σ.symm.toEmbedding)) * q) h
        simp only [mul_zero] at h'
        rwa [← mul_assoc, neg_one_pow_mul_self, one_mul] at h'
      · intro h
        rw [h, mul_zero]
    rw [Finset.card_map, Finset.sum_map, hz, C.reindexLin_apply, ← mul_assoc, ← pow_add,
      hasDegree_neg_one_pow_mul_iff]
    rfl
  constructor
  · intro h I
    exact (key I).2 (h _)
  · intro h J
    have h' := (key (J.map σ.toEmbedding)).1 (h _)
    have hJ : (J.map σ.toEmbedding).map σ.symm.toEmbedding = J := by
      ext r
      simp
    rwa [hJ] at h'

/-- A map that is diagonal in the old coordinates is diagonal in the new ones, up to the two
diagonal signs. -/
theorem ExteriorCoord.reindexLin_map {p' : MvPolynomial ι ℚ} {M' : GradedFactorization ι n p'}
    {a' b' : Fin N → MvPolynomial ι ℚ} {c' : Fin N → ℤ} {s₀' : ℤ}
    (C : ExteriorCoord M a b c s₀) (C' : ExteriorCoord M' a' b' c' s₀')
    (F : M.carrier →ₗ[MvPolynomial ι ℚ] M'.carrier) (g : Finset (Fin N) → MvPolynomial ι ℚ)
    (hF : ∀ x J, C'.toLin (F x) J = g J * C.toLin x J) (σ : Fin N ≃ κ) (k k' : ℕ)
    (s s' : Finset κ) (x : M.carrier) (I : Finset κ) :
    C'.reindexLin σ k' s' (F x) I =
      (-1) ^ (k' + (I ∩ s').card + (k + (I ∩ s).card)) * g (I.map σ.symm.toEmbedding) *
        C.reindexLin σ k s x I := by
  rw [C'.reindexLin_apply, C.reindexLin_apply, hF, pow_add (-1) (k' + (I ∩ s').card)]
  have h := neg_one_pow_mul_self (A := MvPolynomial ι ℚ) (k + (I ∩ s).card)
  linear_combination (-((-1) ^ (k' + (I ∩ s').card) *
    ((-1) ^ inversions σ (I.map σ.symm.toEmbedding) *
      (g (I.map σ.symm.toEmbedding) * C.toLin x (I.map σ.symm.toEmbedding))))) * h

end Transport

end Rasmussen

end KhovanovRozansky
