import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Hitchin's operator in a ring with derivations

Locally Hitchin's operator is a differential operator of order two on functions, and the equation
that makes it a connection of the bundle of holomorphic sections is an identity in the ring of
functions with the coordinate derivations.  The ring here is any commutative ring.

## Main results

* `FurtherTheory.Faithful.sum_hamiltonianCov`: the divergence of a field of vectors with values in a
  line bundle, through the Hamiltonian vector fields of any functions.
* `FurtherTheory.Faithful.sum_cov_family`: the same in a frame of complex coordinates.
* `FurtherTheory.Faithful.conjCov_operator`: the equation.
-/

noncomputable section

namespace FurtherTheory.Faithful

variable {S R ι κ : Type*} [CommRing S] [CommRing R] [Algebra S R] [Fintype ι] [Fintype κ]

/-- The operator `D` satisfies the rule of Leibniz over the derivation `δ`. -/
def IsCovariant (δ : Derivation S R R) (D : R →+ R) : Prop :=
  ∀ f s, D (f * s) = δ f * s + f * D s

section Hamiltonian

variable {δ : ι → Derivation S R R} {D : ι → R →+ R} (hD : ∀ i, IsCovariant (δ i) (D i))
  (hδ : ∀ i j f, δ i (δ j f) = δ j (δ i f)) {π : Matrix ι ι R} (hπ : ∀ i j, π i j = -π j i)
  (h2 : IsUnit (2 : R))

variable (δ D π) in
/-- The covariant derivative along the Hamiltonian vector field of `h`. -/
def hamiltonianCov (h s : R) : R :=
  ∑ i, ∑ j, δ i h * π i j * D j s

include hD hδ hπ h2 in
/-- The sum of the covariant derivatives of elements `B a` along the Hamiltonian vector fields of
elements `h a` depends only on `∑ B a ⊗ d(h a)`. -/
theorem sum_hamiltonianCov (h B : κ → R) :
    ∑ a, hamiltonianCov δ D π (h a) (B a) = ∑ i, ∑ j, π i j * D j (∑ a, δ i (h a) * B a) := by
  have h0 : ∀ a, ∑ i, ∑ j, π i j * δ j (δ i (h a)) = 0 := fun a => by
    have h1 : ∑ i, ∑ j, π i j * δ j (δ i (h a)) = -∑ i, ∑ j, π i j * δ j (δ i (h a)) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hπ j i, hδ i j, neg_mul]
    have h3 : (2 : R) * ∑ i, ∑ j, π i j * δ j (δ i (h a)) = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.1 h1
    exact h2.mul_right_eq_zero.1 h3
  have h4 : ∀ i j, π i j * D j (∑ a, δ i (h a) * B a) =
      ∑ a, (π i j * δ j (δ i (h a)) * B a + δ i (h a) * π i j * D j (B a)) := fun i j => by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hD]
    ring
  have h5 : ∑ i, ∑ j, π i j * D j (∑ a, δ i (h a) * B a) =
      ∑ a, ∑ i, ∑ j, (π i j * δ j (δ i (h a)) * B a + δ i (h a) * π i j * D j (B a)) := by
    simp only [h4]
    rw [Finset.sum_comm (s := Finset.univ (α := κ))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h5]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, h0, zero_mul, zero_add, hamiltonianCov]

end Hamiltonian

section Holomorphic

variable [DecidableEq κ] {δ δ' : κ → Derivation S R R} {D D' : κ → R →+ R}
  (hD : ∀ a, IsCovariant (δ a) (D a)) (hD' : ∀ a, IsCovariant (δ' a) (D' a))
  {h P G j : Matrix κ κ R} {η : κ → R} {q l ψ s : R}

section Family

variable (hδ : ∀ a b f, δ a (δ b f) = δ b (δ a f)) (hδ' : ∀ a b f, δ' a (δ' b f) = δ' b (δ' a f))
  (hδδ : ∀ a b f, δ a (δ' b f) = δ' b (δ a f)) (h2 : IsUnit (2 : R)) {H : ι → R} {υ : ι → κ → R}
  (hυ' : ∀ a b, ∑ i, δ' b (H i) * υ i a = if a = b then 1 else 0)
  (hυ : ∀ a b, ∑ i, δ b (H i) * υ i a = 0)

include hD hD' hδ hδ' hδδ h2 hυ hυ' in
/-- The divergence of a field `T` in the conjugate vectors of a frame, through the Hamiltonian
vector fields of functions `H i`. -/
theorem sum_hamiltonianCov_frame (P : Matrix κ κ R) (T : κ → R) :
    ∑ i, ∑ c, ((∑ b, δ' b (H i) * P b c) * D c (∑ a, υ i a * T a) -
        (∑ b, δ b (H i) * P c b) * D' c (∑ a, υ i a * T a)) = ∑ a, ∑ c, P a c * D c (T a) := by
  have h1 := sum_hamiltonianCov (δ := Sum.elim δ δ') (D := Sum.elim D D')
    (π := Matrix.fromBlocks 0 (-P.transpose) P 0) (by rintro (i | i); exacts [hD i, hD' i])
    (by rintro (i | i) (j | j) f; exacts [hδ i j f, hδδ i j f, (hδδ j i f).symm, hδ' i j f])
    (by rintro (i | i) (j | j) <;> simp) h2 H fun i => ∑ a, υ i a * T a
  have h3 : ∀ (d : Derivation S R R), ∑ i, d (H i) * ∑ a, υ i a * T a =
      ∑ a, (∑ i, d (H i) * υ i a) * T a := fun d => by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  simp only [hamiltonianCov, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, h3, hυ, hυ', mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, map_zero, ite_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_sub_distrib, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  simp only [Finset.sum_mul, Matrix.neg_apply, Matrix.transpose_apply, mul_neg, neg_mul,
    ← Finset.sum_neg_distrib]
  congr 1 <;> exact Finset.sum_comm

variable {ξ ξ' : ι → κ → R} (hξ : ∀ i b, ∑ a, ξ i a * h a b = δ' b (H i))
  (hξ' : ∀ i b, ∑ a, ξ' i a * h b a = -δ b (H i)) (hP : h * P = 1)

include hD hD' hδ hδ' hδδ h2 hυ hυ' hξ hξ' hP in
/-- The divergence of a field `T` along vector fields with the coefficients `ξ`, `ξ'`: they are the
Hamiltonian vector fields of functions `H i`. -/
theorem sum_cov_family (η' : κ → R) (T : κ → R) :
    ∑ i, (∑ c, (ξ i c * D c (∑ a, υ i a * T a) + ξ' i c * D' c (∑ a, υ i a * T a)) -
        (∑ c, (ξ i c * η c + ξ' i c * η' c)) * ∑ a, υ i a * T a) =
      ∑ a, ∑ c, P a c * (D c (T a) - η c * T a) := by
  have h1 : ∀ i c, ξ i c = ∑ b, δ' b (H i) * P b c := fun i c => by
    have h3 : ∀ a, ∑ b, h a b * P b c = if a = c then 1 else 0 := fun a => by
      rw [← Matrix.mul_apply, hP, Matrix.one_apply]
    simp only [← hξ, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h3, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have h1' : ∀ i c, ξ' i c = -∑ b, δ b (H i) * P c b := fun i c => by
    have h3 : ∀ a, ∑ b, P c b * h b a = if c = a then 1 else 0 := fun a => by
      rw [← Matrix.mul_apply, mul_eq_one_comm.1 hP, Matrix.one_apply]
    simp only [← Finset.sum_neg_distrib, ← neg_mul, ← hξ', Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_comm (h _ _), ← Finset.mul_sum, h3, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h4 : ∀ a c, ∑ i, ξ i c * υ i a = P a c := fun a c => by
    simp only [h1, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_right_comm _ (P _ _), ← Finset.sum_mul, hυ', ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h4' : ∀ a c, ∑ i, ξ' i c * υ i a = 0 := fun a c => by
    simp only [h1', neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_right_comm _ (P _ _), ← Finset.sum_mul, hυ, zero_mul, Finset.sum_const_zero,
      neg_zero]
  have h5 := sum_hamiltonianCov_frame hD hD' hδ hδ' hδδ h2 hυ' hυ P T
  have h6 : ∑ i, (∑ c, (ξ i c * η c + ξ' i c * η' c)) * ∑ a, υ i a * T a =
      ∑ a, ∑ c, P a c * (η c * T a) := by
    have h7 : ∀ i, (∑ c, (ξ i c * η c + ξ' i c * η' c)) * ∑ a, υ i a * T a =
        ∑ a, ∑ c, (ξ i c * υ i a * (η c * T a) + ξ' i c * υ i a * (η' c * T a)) := fun i => by
      rw [Finset.sum_mul_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
    simp only [h7]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h4, h4', zero_mul, add_zero]
  rw [Finset.sum_sub_distrib, h6]
  simp only [mul_sub, Finset.sum_sub_distrib, ← h5]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h1, h1', neg_mul, sub_eq_add_neg]

end Family

/-- The trace of the connection form of the metric `h`, with inverse `P`, less the form `η`. -/
def ricciForm (δ : κ → Derivation S R R) (h P : Matrix κ κ R) (η : κ → R) (a : κ) : R :=
  ∑ b, ∑ c, P b c * δ a (h c b) - η a

variable (hclosed : ∀ a b c, δ c (h a b) = δ a (h c b)) (hP : h * P = 1)
  (hj : ∀ a b, j a b = ∑ c, h c a * G c b)

include hD hclosed hP hj in
/-- Hitchin's operator in a holomorphic frame. -/
theorem sum_cov_eq (s : R) :
    ∑ a, ∑ c, P a c * (D c (∑ d, j a d * D d s) - η c * ∑ d, j a d * D d s) =
      ∑ e, (D e (∑ d, G e d * D d s) + ricciForm δ h P η e * ∑ d, G e d * D d s) := by
  set U : κ → R := fun e => ∑ d, G e d * D d s with hU
  have h1 : ∀ a, ∑ d, j a d * D d s = ∑ e, h e a * U e := fun a => by
    simp only [hj, Finset.sum_mul, hU, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => mul_assoc _ _ _
  have hP' : ∀ e c, ∑ a, h e a * P a c = if e = c then 1 else 0 := fun e c => by
    rw [← Matrix.mul_apply, hP, Matrix.one_apply]
  have h2 : ∀ a c, P a c * (D c (∑ d, j a d * D d s) - η c * ∑ d, j a d * D d s) =
      ∑ e, (P a c * δ e (h c a) * U e + h e a * P a c * (D c (U e) - η c * U e)) := fun a c => by
    rw [h1, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hD, hclosed e a c]
    ring
  simp only [h2]
  have h3 : ∑ a, ∑ c, ∑ e, (P a c * δ e (h c a) * U e + h e a * P a c * (D c (U e) - η c * U e)) =
      ∑ e, ((∑ a, ∑ c, P a c * δ e (h c a)) * U e +
        ∑ c, (∑ a, h e a * P a c) * (D c (U e) - η c * U e)) := by
    have hs : ∀ X : κ → κ → κ → R, ∑ a, ∑ c, ∑ e, X a c e = ∑ e, ∑ a, ∑ c, X a c e := fun X =>
      (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
    rw [hs]
    simp only [Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
  rw [h3]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [hP', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ricciForm]
  ring

variable (hcomm : ∀ a c f, D' c (D a f) = D a (D' c f) + q * h a c * f) (hq : ∀ a, δ a q = 0)
  (hG : ∀ a b, G a b = G b a) (hG' : ∀ a b c, δ' c (G a b) = 0)
  (hR : ∀ a c, δ' c (ricciForm δ h P η a) = l * h a c)
  (hψ : ∀ c, δ' c ψ = -q * ∑ a, (δ a (j c a) + ricciForm δ h P η a * j c a))
  (hs : ∀ c, D' c s = 0)

include hD hD' hclosed hP hj hcomm hq hG hG' hR hψ hs in
/-- **The equation of Hitchin's operator.**  On a section `s` killed by the conjugate covariant
derivatives `D'`, the value of the operator is taken by `D' c` to `(2q + l) ∑ j c d * D d s`. -/
theorem conjCov_operator (c : κ) :
    D' c (∑ a, ∑ c, P a c * (D c (∑ d, j a d * D d s) - η c * ∑ d, j a d * D d s) + ψ * s) =
      (2 * q + l) * ∑ d, j c d * D d s := by
  rw [sum_cov_eq hD hclosed hP hj]
  set U : κ → R := fun e => ∑ d, G e d * D d s with hU
  have h1 : ∀ a, ∑ d, j a d * D d s = ∑ e, h e a * U e := fun a => by
    simp only [hj, Finset.sum_mul, hU, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => mul_assoc _ _ _
  have h2 : ∀ e, D' c (U e) = q * j c e * s := fun e => by
    simp only [hU, map_sum, hj, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hD', hG', hcomm, hs, map_zero, hG e d]
    ring
  have h3 : ∀ e, D' c (D e (U e) + ricciForm δ h P η e * U e) =
      q * (δ e (j c e) + ricciForm δ h P η e * j c e) * s + q * (j c e * D e s) +
        (q + l) * (h e c * U e) := fun e => by
    rw [map_add, hcomm, h2, hD', h2, hR, hD, Derivation.leibniz, hq]
    simp only [smul_eq_mul]
    ring
  rw [map_add, map_sum, hD', hs, hψ, Finset.sum_congr rfl fun e _ => h3 e, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← h1]
  ring

end Holomorphic

end FurtherTheory.Faithful
