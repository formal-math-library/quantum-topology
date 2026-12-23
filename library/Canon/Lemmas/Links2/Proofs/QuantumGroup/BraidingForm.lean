/-
The forms that define braidings in the proofs and the official symmetrized forms.
-/
import Canon.Other.Proofs.QuantumGroup.IntegralRepresentation
import Canon.RepresentationTheory.Categorification.TwoKacMoody.RootDatum

/-!
# Braiding forms and symmetrized forms

The braiding of the representations of a quantum group depends on a symmetric form on the weights
with `(αᵢ, μ) = dᵢ ⟨αᵢ^∨, μ⟩`.  The proofs write such a form with a common denominator: an integral
form `b` with `Canon.RootDatum.IsBraidingForm d b` stands for `b / d`.  Officially the rational form
is a `Matrix.RootDatum.SymmetrizedForm`.  On every official root datum, and on every root datum of
the proofs whose weights form a lattice, the two agree for the symmetrized forms whose square
lengths are those of the Cartan datum.

## Main statements

* `Published2.Links.BraidingForm.isBraidingForm_ofRootDatum_iff`: official root data.
* `Published2.Links.BraidingForm.isBraidingForm_iff`: root data of the proofs on a lattice.
-/

namespace Published2.Links.BraidingForm

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- The official root datum that belongs to a root datum of the proofs on a lattice: the coweights
are the functionals on the weights. -/
def toRootDatum [Module.Free ℤ X] [Module.Finite ℤ X] {D : Canon.CartanDatum I}
    (R : Canon.RootDatum D X) : (Matrix.of D.a).RootDatum X (Module.Dual ℤ X) where
  isGeneralizedCartan :=
    ⟨D.a_self, fun _ _ h => D.a_nonpos h, fun _ _ => ⟨D.a_eq_zero_symm, D.a_eq_zero_symm⟩⟩
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.id
  isPerfPair := LinearMap.IsPerfPair.id
  simpleRoot := R.root
  simpleCoroot := R.coroot
  injective_simpleRoot i j h := by
    by_contra hij
    have h1 := R.coroot_root i j
    rw [← h, R.coroot_root, D.a_self] at h1
    exact absurd (D.a_nonpos hij) (by omega)
  injective_simpleCoroot i j h := by
    by_contra hij
    have h1 := R.coroot_root i j
    rw [h, R.coroot_root, D.a_self] at h1
    exact absurd (D.a_nonpos hij) (by omega)
  pairing_simpleCoroot_simpleRoot := R.coroot_root

/-- The root datum of the proofs that belongs to an official root datum with the same Cartan
matrix: the same simple roots, and the simple coroots as functionals on the weights. -/
def ofRootDatum (D : Canon.CartanDatum I) {C : Matrix I I ℤ} (R : C.RootDatum X Y)
    (hC : ∀ i j, C i j = D.a i j) : Canon.RootDatum D X where
  root := R.simpleRoot
  coroot i := R.pairing (R.simpleCoroot i)
  coroot_root i j := (R.pairing_simpleCoroot_simpleRoot i j).trans (hC i j)

/-- On the weights of an official root datum, an integral form `b` is a braiding form with
denominator `n` exactly when `n` is positive and `b / n` is an official symmetrized form in which
the square length of the `i`-th simple root is twice the `i`-th symmetriser of the Cartan datum. -/
theorem isBraidingForm_ofRootDatum_iff (D : Canon.CartanDatum I) {C : Matrix I I ℤ}
    (R : C.RootDatum X Y) (hC : ∀ i j, C i j = D.a i j) (n : ℕ) (b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ) :
    (ofRootDatum D R hC).IsBraidingForm n b ↔ 0 < n ∧ ∃ S : R.SymmetrizedForm,
      (∀ i, S.form (R.simpleRoot i) (R.simpleRoot i) = 2 * D.d i) ∧
      ∀ μ ν, S.form μ ν = b μ ν / n := by
  constructor
  · rintro ⟨hn, hs, hr⟩
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hr' : ∀ i μ, ((b (R.simpleRoot i) μ : ℤ) : ℚ) / n =
        D.d i * R.pairing (R.simpleCoroot i) μ := fun i μ => by
      rw [div_eq_iff hn', show b (R.simpleRoot i) μ = n * (D.d i * R.pairing (R.simpleCoroot i) μ)
        from hr i μ]
      push_cast
      ring
    have hself : ∀ i, ((b (R.simpleRoot i) (R.simpleRoot i) : ℤ) : ℚ) / n = 2 * D.d i := fun i => by
      rw [hr', R.pairing_simpleCoroot_simpleRoot, hC, D.a_self]
      push_cast
      ring
    refine ⟨hn, ⟨LinearMap.mk₂ ℤ (fun μ ν => ((b μ ν : ℤ) : ℚ) / n) (fun μ μ' ν => ?_)
      (fun c μ ν => ?_) (fun μ ν ν' => ?_) (fun c μ ν => ?_), fun μ ν => ?_, fun i μ => ?_,
      fun i => ⟨D.d i, D.d_pos i, hself i⟩⟩, hself, fun μ ν => rfl⟩
    · rw [map_add, LinearMap.add_apply, Int.cast_add, add_div]
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, Int.cast_mul, mul_div_assoc, zsmul_eq_mul]
    · rw [map_add, Int.cast_add, add_div]
    · rw [map_smul, smul_eq_mul, Int.cast_mul, mul_div_assoc, zsmul_eq_mul]
    · rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, hs]
    · rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, hself, hr']
      ring
  · rintro ⟨hn, S, hself, hb⟩
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine ⟨hn, fun μ ν => ?_, fun i μ => ?_⟩
    · have h := S.symm μ ν
      rw [hb, hb, div_left_inj' hn'] at h
      exact_mod_cast h
    · have h := S.form_simpleRoot i μ
      rw [hb, hself, div_eq_iff hn', mul_div_cancel_left₀ _ (two_ne_zero' ℚ)] at h
      have h' : b (R.simpleRoot i) μ = D.d i * R.pairing (R.simpleCoroot i) μ * n := by
        exact_mod_cast h
      exact h'.trans (mul_comm _ _)

/-- **The forms agree.**  For a root datum of the proofs on a lattice, an integral form `b` is a
braiding form with denominator `n` exactly when `n` is positive and `b / n` is an official
symmetrized form in which the square length of the `i`-th simple root is twice the `i`-th
symmetriser of the Cartan datum. -/
theorem isBraidingForm_iff [Module.Free ℤ X] [Module.Finite ℤ X] {D : Canon.CartanDatum I}
    (R : Canon.RootDatum D X) (n : ℕ) (b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ) :
    R.IsBraidingForm n b ↔ 0 < n ∧ ∃ S : (toRootDatum R).SymmetrizedForm,
      (∀ i, S.form (R.root i) (R.root i) = 2 * D.d i) ∧ ∀ μ ν, S.form μ ν = b μ ν / n :=
  isBraidingForm_ofRootDatum_iff D (toRootDatum R) (fun _ _ => rfl) n b

end Published2.Links.BraidingForm
