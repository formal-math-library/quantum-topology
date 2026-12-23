/-
Representations of a quantum group by matrices that shift the weights of a vector representation.
-/
import Canon.Lemmas.Hopf.FRT.VectorRep.Weights
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.QuantumGroup.RootLattice

/-!
# From root matrices to a representation of `U_q(𝔤)`

Let `L` write the simple roots of a Cartan datum in orthogonal coordinates, with
`d_i a_ij = r (α_i, α_j)`.  Matrices `e i`, `f i` that shift the weights by `±α_i`, have the
commutator of quantum `sl₂` and commute where two roots differ by a difference of two weights
define a representation of `U_q(𝔤)` over the root lattice: all other relations hold because their
shift is too large.

* `QuantumGroup.VectorRep.rootTorus`: the exponents of the torus element of the root lattice.
* `QuantumGroup.VectorRep.qSerre_eq_zero_of_shift`: vanishing of a Serre element.
* `QuantumGroup.VectorRep.exists_rep`: the representation.
-/

open Matrix

namespace QuantumGroup

namespace VectorRep

variable {K : Type*} [Field K] {n m N : ℕ}

/-- The shift `c` is more than the difference of two weights. -/
def IsTooFar (c : Fin n → ℤ) : Prop :=
  (∃ a b e, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ 3 ≤ |c a| + |c b| + |c e|) ∨ ∃ a b, a ≠ b ∧ 3 ≤ |c a| + |c b|

/-- Being too far does not depend on the sign. -/
theorem IsTooFar.neg {c : Fin n → ℤ} (h : IsTooFar c) : IsTooFar (-c) := by
  simpa [IsTooFar, Pi.neg_apply, abs_neg] using h

/-- A matrix with a shift that is too far is zero. -/
theorem IsShift.eq_zero_of_isTooFar (hn : 2 * n ≤ N) {A : Matrix (Fin N) (Fin N) K}
    {c : Fin n → ℤ} (hA : IsShift n A c) (hc : IsTooFar c) : A = 0 := by
  rcases hc with ⟨a, b, e, hab, hae, hbe, h⟩ | ⟨a, b, hab, h⟩
  exacts [hA.eq_zero hn hab hae hbe h, hA.eq_zero_of_pair hn hab h]

/-- The Serre element of exponent `1` is the commutator. -/
theorem qSerre_one_eq {A : Type*} [Ring A] [Algebra K A] (v : Kˣ) (x y : A) :
    qSerre K v 1 x y = x * y - y * x := by
  simp [qSerre, Finset.sum_range_succ, qBinomial_zero_right, qBinomial_self, sub_eq_add_neg]

/-- A Serre element vanishes if its shift is too far, or if it is the commutator of two
commuting matrices. -/
theorem qSerre_eq_zero_of_shift (hn : 2 * n ≤ N) {A B : Matrix (Fin N) (Fin N) K}
    {c c' : Fin n → ℤ} (hA : IsShift n A c) (hB : IsShift n B c') {m : ℕ} (v : Kˣ)
    (h : IsTooFar (m • c + c') ∨ m = 1 ∧ A * B = B * A) : qSerre K v m A B = 0 := by
  rcases h with h | ⟨rfl, h⟩
  · refine Finset.sum_eq_zero fun l hl => ?_
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hs := ((hA.pow (m - l)).mul hB).mul (hA.pow l)
    rw [add_right_comm, ← add_smul, Nat.sub_add_cancel hl'] at hs
    rw [hs.eq_zero_of_isTooFar hn h, smul_zero]
  · rw [qSerre_one_eq, h, sub_self]

/-- The exponents of the torus element of an element of the root lattice. -/
def rootTorus (r : ℤ) (L : Fin n → Fin m → ℤ) (μ : Fin m →₀ ℤ) (a : Fin n) : ℤ :=
  r * ∑ i, μ i * L a i

/-- The exponents of a simple root. -/
theorem rootTorus_single (r : ℤ) (L : Fin n → Fin m → ℤ) (i : Fin m) :
    rootTorus r L (Finsupp.single i 1) = fun a => r * L a i := by
  funext a
  rw [rootTorus, Finset.sum_eq_single i (fun j _ hj => by
    rw [Finsupp.single_eq_of_ne hj, zero_mul]) (by simp), Finsupp.single_eq_same, one_mul]

/-- The exponents are additive. -/
theorem rootTorus_add (r : ℤ) (L : Fin n → Fin m → ℤ) (μ ν : Fin m →₀ ℤ) :
    rootTorus r L (μ + ν) = rootTorus r L μ + rootTorus r L ν := by
  funext a
  simp [rootTorus, add_mul, Finset.sum_add_distrib, mul_add]

/-- The exponents of the negative. -/
theorem rootTorus_neg (r : ℤ) (L : Fin n → Fin m → ℤ) (μ : Fin m →₀ ℤ) :
    rootTorus r L (-μ) = -rootTorus r L μ := by
  funext a
  simp [rootTorus, Finset.sum_neg_distrib]

/-- The pairing with a simple root in orthogonal coordinates. -/
theorem sum_rootTorus_mul (C : CartanDatum (Fin m)) (r : ℤ) (L : Fin n → Fin m → ℤ)
    (hform : ∀ i j, (C.d i : ℤ) * C.cartan i j = r * ∑ a, L a i * L a j) (μ : Fin m →₀ ℤ)
    (j : Fin m) :
    ∑ a, rootTorus r L μ a * L a j = (RootDatum.rootLattice C).pairing j μ := by
  have h : (RootDatum.rootLattice C).pairing j μ = ∑ i, μ i * ((C.d i : ℤ) * C.cartan i j) := by
    simp [RootDatum.rootLattice, Finsupp.sum_fintype]
  rw [h]
  simp only [hform, rootTorus, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

/-- Matrices of the simple roots give a representation of the quantum group of the root
lattice. -/
theorem exists_rep (hn : 2 * n ≤ N) (C : CartanDatum (Fin m)) (r : ℤ) (L : Fin n → Fin m → ℤ)
    (hform : ∀ i j, (C.d i : ℤ) * C.cartan i j = r * ∑ a, L a i * L a j) (p : Kˣ)
    (e f : Fin m → Matrix (Fin N) (Fin N) K) (he : ∀ i, IsShift n (e i) (fun a => L a i))
    (hf : ∀ i, IsShift n (f i) (-fun a => L a i))
    (hef : ∀ i, e i * f i - f i * e i =
      (((p ^ C.d i : Kˣ) : K) - ((p ^ C.d i)⁻¹ : Kˣ))⁻¹ •
        (torus p (fun a => r * L a i) - torus p (-fun a => r * L a i)))
    (hne : ∀ i j, i ≠ j →
      IsTooFar (fun a => L a i - L a j) ∨ e i * f j = f j * e i)
    (hserre : ∀ i j, i ≠ j →
      IsTooFar ((C.serreExp i j) • (fun a => L a i) + fun a => L a j) ∨
        C.serreExp i j = 1 ∧ e i * e j = e j * e i ∧ f i * f j = f j * f i) :
    ∃ π : Uq K p (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N) (Fin N) K,
      (∀ i, π (Uq.E K p (RootDatum.rootLattice C) i) = e i) ∧
      (∀ i, π (Uq.F K p (RootDatum.rootLattice C) i) = f i) ∧
      ∀ μ, π (Uq.K K p (RootDatum.rootLattice C) μ) = torus p (rootTorus r L μ) := by
  refine ⟨Uq.lift e f (fun μ => torus p (rootTorus r L μ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    fun i => Uq.lift_E .., fun i => Uq.lift_F .., fun μ => Uq.lift_K ..⟩
  · rw [show rootTorus r L 0 = 0 from funext fun a => by simp [rootTorus]]
    exact torus_zero p
  · intro μ ν
    rw [torus_mul_torus, rootTorus_add]
  · intro μ j
    rw [torus_mul (he j) p, sum_rootTorus_mul C r L hform]
  · intro μ j
    rw [torus_mul (hf j) p]
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, sum_rootTorus_mul C r L hform]
  · intro i
    rw [show (RootDatum.rootLattice C).root i = Finsupp.single i 1 from rfl, rootTorus_neg,
      rootTorus_single]
    exact hef i
  · intro i j hij
    rcases hne i j hij with h | h
    · have h1 : IsShift n (e i * f j) (fun a => L a i - L a j) := by
        simpa only [sub_eq_add_neg] using! (he i).mul (hf j)
      have h2 : IsShift n (f j * e i) (fun a => L a i - L a j) := by
        have := (hf j).mul (he i)
        rw [add_comm] at this
        simpa only [sub_eq_add_neg] using! this
      rw [h1.eq_zero_of_isTooFar hn h, h2.eq_zero_of_isTooFar hn h]
    · exact h
  · intro i j hij
    exact qSerre_eq_zero_of_shift hn (he i) (he j) _
      ((hserre i j hij).imp id fun h => ⟨h.1, h.2.1⟩)
  · intro i j hij
    refine qSerre_eq_zero_of_shift hn (hf i) (hf j) _
      ((hserre i j hij).imp (fun h => ?_) fun h => ⟨h.1, h.2.2⟩)
    simpa only [smul_neg, ← neg_add] using! h.neg

end VectorRep

end QuantumGroup
