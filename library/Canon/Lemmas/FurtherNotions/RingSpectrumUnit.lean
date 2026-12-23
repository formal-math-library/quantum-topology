import Canon.Lemmas.FurtherTheory.StolzTeichner.SphereOrthogonalRing

/-!
# The unit of a ring spectrum

Every orthogonal ring spectrum has a unique map from the sphere ring spectrum.

## Main definitions

* `FurtherNotions.ringSpectrumUnit`: the map from the sphere.
-/

open CategoryTheory OnePoint MatrixGroupSpectrum FurtherTheory

noncomputable section

namespace FurtherNotions

namespace RingSpectrumUnit

theorem eq_reindex {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin 0) (Fin 0) ℝ) :
    B = Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.zero_add n)))
      (finSumFinEquiv.trans (finCongr (Nat.zero_add n))) (Matrix.fromBlocks B₀ 0 0 B) := by
  have h (i : Fin n) : (finSumFinEquiv.trans (finCongr (Nat.zero_add n))).symm i = .inr i :=
    (Equiv.symm_apply_eq _).2 (Fin.ext (by simp))
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, h, h]
  rfl

theorem σ_smash (A : OrthogonalRing) {n m k : ℕ} (h : n + m = k)
    (v : OnePoint (Fin n → ℝ)) (w : OnePoint (Fin m → ℝ)) :
    A.σ 0 k k (Nat.zero_add k) A.ι (sphereSmash n m k h v w) =
      A.σ n m k h (A.σ 0 n n (Nat.zero_add n) A.ι v) w := by
  subst h
  induction v using OnePoint.rec with
  | infty =>
    refine (A.σ_infty 0 _ _ _ _).trans (Eq.symm ?_)
    exact (congrArg (A.σ n m _ rfl · w) (A.σ_infty 0 n n _ _)).trans (A.σ_base n m _ _ w)
  | coe v => induction w using OnePoint.rec with
    | infty => exact (A.σ_infty 0 _ _ _ _).trans (A.σ_infty n m _ _ _).symm
    | coe w =>
      refine Eq.trans ?_ (A.σ_assoc 0 n m n (n + m) (Nat.zero_add n) rfl A.ι v w).symm
      refine congrArg (fun u : Fin (n + m) → ℝ => A.σ 0 (n + m) _ _ A.ι u)
        (funext fun i => (SphereRing.concat_apply rfl v w i).trans ?_)
      induction i using Fin.addCases <;> simp

end RingSpectrumUnit

open RingSpectrumUnit

/-- The unit of a ring spectrum, as a map from the sphere. -/
def ringSpectrumUnit (A : OrthogonalRing) : sphereOrthogonalRing ⟶ A where
  f n v := A.σ 0 n n (Nat.zero_add n) A.ι v
  continuous_f n := (A.continuous_σ 0 n n _).comp (continuous_const.prodMk continuous_id)
  f_base n := A.σ_infty 0 n n _ _
  f_act n B v := (congrArg (A.σ 0 n n _ · _) (A.act_one 0 A.ι)).symm.trans
    (A.σ_equivariant 0 n n _ 1 B B (eq_reindex _ _) A.ι v)
  f_σ _ _ _ := σ_smash A
  f_μ n m k h v w := (σ_smash A h v w).trans (A.σ_eq_μ n m k h _ w)
  f_ι := A.σ_zero 0 A.ι

theorem eq_ringSpectrumUnit {A : OrthogonalRing} (φ : sphereOrthogonalRing ⟶ A) :
    φ = ringSpectrumUnit A := by
  have h : φ.f = (ringSpectrumUnit A).f := funext₂ fun n v =>
    (congrArg (φ.f n) (SphereRing.sphereSmash_zero v)).symm.trans
      ((φ.f_σ 0 n n _ sphereOrthogonalRing.ι v).trans (congrArg (A.σ 0 n n _ · v) φ.f_ι))
  obtain ⟨⟨f, _⟩⟩ := φ
  cases h
  rfl

end FurtherNotions
