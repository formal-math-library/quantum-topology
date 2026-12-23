import Canon.AlgebraicTopology.Spectrum.ContinuousFunctor
import Canon.AlgebraicTopology.Spectrum.Equivariant.OrthogonalGSpectrum
import Canon.FurtherNotions.OrthogonalRing

/-!
# The sphere as an orthogonal ring spectrum

The sphere spectrum with the concatenation of vectors as its product. Its products commute up to the
exchange of two blocks of coordinates.

## Main definitions

* `FurtherTheory.sphereOrthogonalRing`: the sphere ring spectrum.
-/

open CategoryTheory OnePoint MatrixGroupSpectrum FurtherNotions
open scoped Matrix

noncomputable section

namespace FurtherTheory

namespace SphereRing

/-- The entries of a concatenation. -/
theorem concat_apply {n m k : ℕ} (h : n + m = k) (u : Fin n → ℝ) (v : Fin m → ℝ) (i : Fin k) :
    (Sum.elim u v ∘ (finSumFinEquiv.trans (finCongr h)).symm) i =
      if hi : i.1 < n then u ⟨i, hi⟩ else v ⟨i - n, by omega⟩ := by
  subst h
  induction i using Fin.addCases with
  | left i => simp
  | right i => simp

/-- The exchange of the factors of a product of spheres is the exchange of two blocks of
coordinates. -/
theorem sphereSmash_swap {n m k : ℕ} (h : n + m = k) (h' : m + n = k) (s : Equiv.Perm (Fin k))
    (hs : ∀ i, (s i : ℕ) = if (i : ℕ) < n then i + m else i - n) (x : OnePoint (Fin n → ℝ))
    (y : OnePoint (Fin m → ℝ)) :
    sphereSmash n m k h x y = OnePoint.map (s.permMatrix ℝ).mulVec (sphereSmash m n k h' y x) := by
  induction x using OnePoint.rec with
  | infty => induction y using OnePoint.rec <;> rfl
  | coe u => induction y using OnePoint.rec with
    | infty => rfl
    | coe v =>
      refine congrArg OnePoint.some ((funext fun i => ?_).trans (Matrix.permMatrix_mulVec _).symm)
      refine (concat_apply h u v i).trans (Eq.trans ?_ (concat_apply h' v u (s i)).symm)
      have := hs i
      by_cases hi : (i : ℕ) < n
      · rw [if_pos hi] at this
        rw [dif_pos hi, dif_neg (by omega)]
        exact congrArg u (Fin.ext (by simp [this]))
      · rw [if_neg hi] at this
        rw [dif_neg hi, dif_pos (by omega)]
        exact congrArg v (Fin.ext (by simp [this]))

theorem sphereSmash_zero {n : ℕ} (x : OnePoint (Fin n → ℝ)) :
    sphereSmash 0 n n (Nat.zero_add n) ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) x = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe u =>
    refine congrArg OnePoint.some (funext fun i => ?_)
    refine (concat_apply _ _ u i).trans ?_
    rw [dif_neg (Nat.not_lt_zero _)]
    rfl

end SphereRing

open SphereRing

/-- The sphere spectrum with the concatenation of vectors as an orthogonal ring spectrum. -/
def sphereOrthogonalRing : OrthogonalRing where
  toMatrixGroupSpectrum := MatrixGroupSpectrum.sphere ℝ
  μ := sphereSmash
  ι := ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
  kcont_μ n m k h :=
    ((MatrixGroupSpectrum.sphere ℝ).continuous_σ n m k h).continuousGeneratedBy
  μ_base n m k h x y := ⟨(MatrixGroupSpectrum.sphere ℝ).σ_base n m k h y,
    (MatrixGroupSpectrum.sphere ℝ).σ_infty n m k h x⟩
  μ_equivariant := (MatrixGroupSpectrum.sphere ℝ).σ_equivariant
  μ_assoc n m p k l h₁ h₂ x y z := by
    have h₀ := (MatrixGroupSpectrum.sphere ℝ).σ_base
    have h₃ := (MatrixGroupSpectrum.sphere ℝ).σ_infty
    induction y using OnePoint.rec with
    | infty =>
      exact ((congrArg (sphereSmash k p l h₂ · z) (h₃ n m k h₁ x)).trans (h₀ k p l h₂ z)).trans
        ((congrArg (sphereSmash n (m + p) l _ x) (h₀ m p (m + p) rfl z)).trans
          (h₃ n (m + p) l _ x)).symm
    | coe v => induction z using OnePoint.rec with
      | infty => exact (h₃ k p l h₂ _).trans (h₃ n (m + p) l (by omega) x).symm
      | coe w =>
        refine ((MatrixGroupSpectrum.sphere ℝ).σ_assoc n m p k l h₁ h₂ x v w).trans ?_
        refine congrArg (sphereSmash n (m + p) l _ x) (congrArg OnePoint.some (funext fun i => ?_))
        refine Eq.trans ?_ (concat_apply rfl v w i).symm
        induction i using Fin.addCases with
        | left i => simp
        | right i => simp
  μ_unit n x := ⟨sphereSmash_zero x, (MatrixGroupSpectrum.sphere ℝ).σ_zero n x⟩
  σ_eq_μ n m k h x v := congrArg (sphereSmash n m k h x) (sphereSmash_zero v).symm
  central n C hC x t := by
    refine (sphereSmash_swap rfl (Nat.add_comm 1 n) (finRotate (n + 1)) (fun i => ?_) _ _).trans ?_
    · induction i using Fin.lastCases with
      | last => simp
      | cast i => simp
    · rw [← hC]
      rfl

/-- The product of the sphere ring spectrum is commutative. -/
theorem sphereOrthogonalRing_comm (n m k : ℕ) (h : n + m = k) (h' : m + n = k)
    (x : sphereOrthogonalRing.X n) (y : sphereOrthogonalRing.X m) :
    sphereOrthogonalRing.μ n m k h x y =
      sphereOrthogonalRing.act k (OrthogonalSpectrum.blockSwap n m k h)
        (sphereOrthogonalRing.μ m n k h' y x) := by
  subst h
  refine sphereSmash_swap rfl h' _ (fun i => ?_) x y
  induction i using Fin.addCases with
  | left i => simp [Nat.add_comm]
  | right i => simp

end FurtherTheory
