/-
The matrices of a chart from a rational family of framed representations.
-/
import Canon.FockGoncharov.HigherTeichmuller.Chart
import Canon.Lemmas.FockGoncharov.ModuliStack.MatrixWords
import Mathlib.RingTheory.Localization.Integer

/-!
# Matrices of polynomials

A family of framed representations over an open part `Δ ≠ 0` of a torus, given by matrices, is the
family of framed representations of framed local systems whose transports and flags are given by
matrices of polynomials.

## Main statements

* `FockGoncharov.PunctureGenerators.exists_chartMatrices`: the matrices of polynomials.
-/

open Matrix MvPolynomial
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u

variable {I : Type} {Δ : MvPolynomial I ℚ} {m : ℕ}

variable {K : Type} [Field K] [CharZero K] {x : I → K}

/-- Where `Δ` does not vanish the functions on the open part `Δ ≠ 0` have values. -/
theorem exists_ringHom_away (h : aeval x Δ ≠ 0) : ∃ f : Localization.Away Δ →+* K,
    ∀ p : MvPolynomial I ℚ, f (algebraMap _ _ p) = aeval x p :=
  ⟨IsLocalization.Away.lift Δ (g := (aeval x : MvPolynomial I ℚ →ₐ[ℚ] K).toRingHom) h.isUnit,
    fun _ => IsLocalization.Away.lift_eq _ _ _⟩

/-- The value of a polynomial is that at the values of the variables. -/
theorem apply_algebraMap_eq {f : Localization.Away Δ →+* K}
    (hf : ∀ i, f (algebraMap (MvPolynomial I ℚ) _ (X i)) = x i) (p : MvPolynomial I ℚ) :
    f (algebraMap _ _ p) = aeval x p :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := f.comp (algebraMap (MvPolynomial I ℚ) _))
    (g := (aeval x : MvPolynomial I ℚ →ₐ[ℚ] K).toRingHom) (fun q => DFunLike.congr_fun
      (Subsingleton.elim ((f.comp (algebraMap _ _)).comp C) ((aeval x).toRingHom.comp C)) q)
    fun i => by simpa using hf i) p

/-- An invertible matrix of functions on the open part `Δ ≠ 0` is, up to an invertible factor, a
matrix of polynomials. -/
theorem exists_polynomialMatrix (W : GL (Fin m) (Localization.Away Δ)) :
    ∃ N : Matrix (Fin m) (Fin m) (MvPolynomial I ℚ), ∀ {K : Type} [Field K] [CharZero K] {x : I → K}
      {f : Localization.Away Δ →+* K}, (∀ i, f (algebraMap (MvPolynomial I ℚ) _ (X i)) = x i) →
        ∃ c : Kˣ, (GeneralLinearGroup.map f W * .scalar (Fin m) c : GL (Fin m) K) =
          N.map (aeval x) := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers Δ)
    fun q : Fin m × Fin m => W q.1 q.2
  choose N hN using hb
  refine ⟨.of fun i j => N (i, j), fun {K} _ _ x f hf => ?_⟩
  have hu : IsUnit (f (algebraMap (MvPolynomial I ℚ) (Localization.Away Δ) b)) :=
    (IsLocalization.map_units _ b).map f
  refine ⟨hu.unit, Matrix.ext fun i j => ?_⟩
  have h := congrArg f (hN (i, j))
  rw [apply_algebraMap_eq hf, Algebra.smul_def, map_mul] at h
  rw [map_apply, of_apply, h, mul_comm]
  simp

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {x₀ : ↥((P : Set M)ᶜ)} {g n : ℕ}
  [PathConnectedSpace ↥((P : Set M)ᶜ)]

/-- **The matrices of a chart**: a family of framed representations given by matrices over the open
part `Δ ≠ 0` of a torus is that of framed local systems given by matrices of polynomials. -/
theorem PunctureGenerators.exists_chartMatrices (S : PunctureGenerators P x₀ g n)
    (y : FramedMatrices m g n (Localization.Away Δ)) :
    ∃ (A : ∀ ⦃a b : ↥((P : Set M)ᶜ)⦄, Path a b → Matrix (Fin m) (Fin m) (MvPolynomial I ℚ))
      (B : P → ↥((P : Set M)ᶜ) → Matrix (Fin m) (Fin m) (MvPolynomial I ℚ)),
      ∀ (K : Type) [Field K] [CharZero K] (x : I → K) (f : Localization.Away Δ →+* K),
        (∀ i, f (algebraMap (MvPolynomial I ℚ) _ (X i)) = x i) →
        ∃ L : FramedLocalSystem K m P, S.Represents L (y.map f).representation ∧
          L.IsGivenByMatrices (fun _ _ γ => (A γ).map (aeval x))
            fun p z => (B p z).map (aeval x) := by
  obtain ⟨w, v, h⟩ := S.exists_words
  choose N hN using exists_polynomialMatrix (m := m) (Δ := Δ)
  refine ⟨fun _ _ γ => N (y.word (w γ)),
    fun p z => N (y.word (v z (S.index p)) * y.h (S.index p)), fun K _ _ x f hf => ?_⟩
  obtain ⟨L, hL, htr, hfl⟩ := h (y.map f).representation
    (Sum.elim (y.map f).a (Sum.elim (y.map f).b
      fun k => (y.map f).h k * (y.map f).t k * ((y.map f).h k)⁻¹))
    (y.map f).h (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  refine ⟨L, hL, fun a b γ => ?_, fun p z => ?_⟩
  · obtain ⟨c, hc⟩ := hN (y.word (w γ)) hf
    refine ⟨_, hc, (htr a b γ).trans ?_⟩
    rw [map_mul, ProjGenLinGroup.mk_scalar, mul_one, ← y.word_map]
    rfl
  · obtain ⟨c, hc⟩ := hN (y.word (v z (S.index p)) * y.h (S.index p)) hf
    refine ⟨_, hc, ?_⟩
    have e := hfl (S.index p) z
    rw [S.puncture_index] at e
    refine e.trans (Eq.trans ?_ (QuotientGroup.mk_mul_of_mem _ (blockTriangular_diagonal _)).symm)
    rw [map_mul, ← y.word_map]
    rfl

end FockGoncharov
