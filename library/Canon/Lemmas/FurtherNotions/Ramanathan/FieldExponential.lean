/-
The adjoint action of exponentials over an arbitrary field of characteristic zero.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.RootExponentials
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint

/-!
# Exponentials over a field that need not be algebraically closed

Over every field of characteristic zero the point `exp (s ξ)` acts on the Lie algebra by the
exponential series of `ad ξ`, so the adjoint representation has the exponentials of the eigenvectors
of non-zero eigenvalue.

## Main results

* `HopfAlgebra.PointDerivation.adjoint_expPoint_of_field`: the action of `exp (s ξ)`.
* `HopfAlgebra.hasExponentials_of_field`: the exponentials.
-/

noncomputable section

open WithConv

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- The convolution powers of a point derivation on the coefficients of the adjoint action. -/
theorem pow_toForm_adjointCoefficient (ξ η : PointDerivation k H) (f : H) (n : ℕ) :
    (toConv (PointDerivation.toForm k H ξ) ^ n).ofConv (adjointCoefficient η f) =
      PointDerivation.toForm k H ((fun x ↦ ⁅ξ, x⁆)^[n] η) f := by
  rw [adjointCoefficient, ← toForm_convAction_adjointComodule, map_pow]
  congr 2
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply', ← lieAction_adjointComodule, ← ih]
    rfl

variable [CharZero k]

/-- Along the exponential curve of `ξ` the adjoint action is the exponential series of `ad ξ`. -/
theorem PointDerivation.adjoint_expPoint_of_field (ξ η : PointDerivation k H)
    (hξ : ∀ f, ∃ n, (invariantDerivation k H ξ)^[n] f = 0) (s : k) {N : ℕ}
    (hN : (fun x ↦ ⁅ξ, x⁆)^[N] η = 0) :
    PointDerivation.adjoint (expPoint ξ hξ s) η =
      ∑ n ∈ Finset.range N, ((n.factorial : k)⁻¹ * s ^ n) • (fun x ↦ ⁅ξ, x⁆)^[n] η := by
  refine PointDerivation.ext fun f ↦ ?_
  have hzero (n : ℕ) (hn : N ≤ n) : (fun x ↦ ⁅ξ, x⁆)^[n] η = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm, Function.iterate_add_apply, hN]
    exact Function.iterate_fixed (lie_zero ξ) m
  rw [← apply_adjointCoefficient, expPoint_apply, Polynomial.eval_eq_sum_range'
    (n := N + (expCurve ξ hξ (adjointCoefficient η f)).natDegree + 1) (by omega), map_sum,
    LinearMap.sum_apply]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun n _ ↦ ?_)
  · rw [coeff_expCurve, pow_toForm_adjointCoefficient,
      hzero n (not_lt.1 fun h ↦ hn (Finset.mem_range.2 h))]
    simp
  · rw [coeff_expCurve, pow_toForm_adjointCoefficient, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

variable (k H) in
/-- The adjoint representation realises the exponentials of the eigenvectors of non-zero
eigenvalue. -/
theorem hasExponentials_of_field :
    LieAlgebra.HasExponentials (lieAdjointRepresentation k H) := by
  intro h x a ha hx
  obtain ⟨N, hN⟩ : IsNilpotent (LieAlgebra.ad k (PointDerivation k H) x) :=
    isNilpotent_of_lie_eq_smul (H := LieAlgebra.ad k (PointDerivation k H) h) ha (by
      rw [← map_smul, ← hx, LieHom.map_lie, Ring.lie_def])
  refine ⟨N, hN, fun s ↦ ⟨toConv (expPoint x (exists_iterate_invariantDerivation_eq_zero ha hx) s),
    LinearMap.ext fun η ↦ ?_⟩⟩
  have hit (n : ℕ) : (fun y ↦ ⁅x, y⁆)^[n] η = (LieAlgebra.ad k (PointDerivation k H) x ^ n) η := by
    rw [Module.End.pow_apply]
    rfl
  rw [lieAdjointRepresentation_apply, ofConv_toConv, PointDerivation.adjoint_expPoint_of_field x η _
    s (N := N) (by rw [hit, hN, LinearMap.zero_apply]), LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [hit, LinearMap.smul_apply]

end HopfAlgebra
