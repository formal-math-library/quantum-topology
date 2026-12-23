/-
Examples of universal R-matrices: the bicharacter R-matrices of two group-like involutions and
Sweedler's triangular structures.
-/
import Canon.Hopf.Quasitriangular
import Canon.Lemmas.Hopf.Bicharacter
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.Hopf.SweedlerRMatrix
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# Examples of universal R-matrices

* `Hopf.Bicharacter.isUniversalRMatrix_rMatrix`: for group-like involutions `a`, `b` of a
  commutative and cocommutative Hopf algebra, `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` is a universal
  R-matrix; it is triangular for `a = b`; its Drinfeld element is `½ (1 + b + a - b a)`, an
  involution fixed by the antipode.
* `Hopf.Sweedler.isTriangular_rMatrix`: Sweedler's four-dimensional Hopf algebra carries the
  triangular structures `R_α`, with Drinfeld element `g`.
-/

open TensorProduct HopfAlgebra

namespace Hopf

namespace Bicharacter

variable {k : Type*} {A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]

variable [Invertible (2 : k)]

/-- For group-like involutions `a`, `b` of a commutative and cocommutative Hopf algebra in which
`2` is invertible, `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` is a universal R-matrix. -/
theorem isUniversalRMatrix_rMatrix [Coalgebra.IsCocomm k A] {a b : A}
    (ha : IsGroupLikeElem k a) (hb : IsGroupLikeElem k b) (ha2 : a * a = 1) (hb2 : b * b = 1) :
    IsUniversalRMatrix k (rMatrix k a b) where
  isUnit := IsUnit.of_mul_eq_one _ (rMatrix_mul_self a b ha2 hb2)
  mul_comul x := by rw [Coalgebra.comm_comul, mul_comm]
  comul_fst := rTensor_comul_rMatrix ha hb2
  comul_snd := lTensor_comul_rMatrix ha2 hb

/-- The Drinfeld element of `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` is `½ (1 + b + a - b a)`, for a
group-like involution `b`. -/
theorem drinfeldElement_rMatrix (a : A) {b : A} (hb : IsGroupLikeElem k b) (hb2 : b * b = 1) :
    drinfeldElement k (rMatrix k a b) = (⅟2 : k) • (1 + b + a - b * a) := by
  have h := mul'_comm_lTensor_antipode_rMatrix (k := k) a b
  rw [antipode_eq_self_of_mul_self hb hb2] at h
  exact h

/-- The Drinfeld element of `½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)` is `g`. -/
theorem drinfeldElement_rMatrix_self {g : A} (hg : IsGroupLikeElem k g) (hg2 : g * g = 1) :
    drinfeldElement k (rMatrix k g g) = g := by
  rw [drinfeldElement_rMatrix g hg hg2, hg2, show (1 : A) + g + g - 1 = (2 : k) • g from by
    rw [two_smul]; abel, smul_smul, invOf_mul_self, one_smul]

/-- The element `½ (1 + b + a - b a)` squares to `1` when `a` and `b` do. -/
theorem invOf_two_smul_mul_self {a b : A} (ha2 : a * a = 1) (hb2 : b * b = 1) :
    ((⅟2 : k) • (1 + b + a - b * a)) * ((⅟2 : k) • (1 + b + a - b * a)) = 1 := by
  have hc : 2 * algebraMap k A (⅟2) = 1 := by
    rw [← map_ofNat (algebraMap k A) 2, ← map_mul, mul_invOf_self, map_one]
  rw [Algebra.smul_def]
  generalize algebraMap k A (⅟2) = c at hc
  linear_combination c ^ 2 * ((1 - 2 * b + b ^ 2) * ha2 + (2 - 2 * a) * hb2) + (2 * c + 1) * hc

/-- The Drinfeld element of the bicharacter R-matrix of two group-like involutions is fixed by
the antipode. -/
theorem antipode_drinfeldElement_rMatrix {a b : A} (ha : IsGroupLikeElem k a) (ha2 : a * a = 1)
    (hb : IsGroupLikeElem k b) (hb2 : b * b = 1) :
    antipode k (drinfeldElement k (rMatrix k a b)) = drinfeldElement k (rMatrix k a b) := by
  rw [drinfeldElement_rMatrix a hb hb2, map_smul, map_sub, map_add, map_add, antipode_one,
    antipode_mul_antidistrib, antipode_eq_self_of_mul_self ha ha2,
    antipode_eq_self_of_mul_self hb hb2, mul_comm a b]

/-- For a group-like involution `g` of a commutative and cocommutative Hopf algebra,
`½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)` is a triangular structure. -/
theorem isTriangular_rMatrix_self [Coalgebra.IsCocomm k A] {g : A} (hg : IsGroupLikeElem k g)
    (hg2 : g * g = 1) : IsTriangular k (rMatrix k g g) where
  toIsUniversalRMatrix := isUniversalRMatrix_rMatrix hg hg hg2 hg2
  flip_mul := by rw [comm_rMatrix, rMatrix_mul_self g g hg2 hg2]

end Bicharacter

namespace Sweedler

variable {R : Type*} [CommRing R]

/-- Sweedler's Hopf algebra carries the triangular structures `R_α`, when `2 h = 1`. -/
theorem isTriangular_rMatrix {h : R} (hh : 2 * h = 1) (a : R) : IsTriangular R (rMatrix h a) where
  isUnit := ⟨⟨_, _, rMatrix_mul_comm hh a, comm_mul_rMatrix hh a⟩, rfl⟩
  mul_comul := rMatrix_mul_comul h a
  comul_fst := rTensor_comul_rMatrix hh a
  comul_snd := lTensor_comul_rMatrix hh a
  flip_mul := comm_mul_rMatrix hh a

/-- The Drinfeld element of Sweedler's `R_α` is the group-like element `g`. -/
theorem drinfeldElement_rMatrix {h : R} (hh : 2 * h = 1) (a : R) :
    drinfeldElement R (rMatrix h a) = g :=
  mul'_comm_lTensor_antipode_rMatrix hh a

end Sweedler

end Hopf
