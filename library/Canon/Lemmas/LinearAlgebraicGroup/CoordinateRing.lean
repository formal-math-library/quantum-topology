/-
The regular functions on the group of invertible matrices form its coordinate ring.
-/
import Canon.Lemmas.SharedLemmasB.ZariskiTopologies
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The coordinate ring of the general linear group

## Main results

* `LinearAlgebraicGroup.exists_algEquiv_coordinateRing`: the regular functions on `GL n K` are the
  polynomials in the entries with the determinant inverted.
-/

open MvPolynomial Matrix

namespace LinearAlgebraicGroup

variable (n : Type*) [Fintype n] [DecidableEq n] (K : Type*) [Field K] [Infinite K]

/-- **The algebra of regular functions is the coordinate ring of the general linear group**: the
polynomial ring in the matrix entries with the determinant inverted, a polynomial being sent to its
values. -/
theorem exists_algEquiv_coordinateRing :
    ∃ e : Localization.Away (mvPolynomialX n n K).det ≃ₐ[K] regularFunctions n K,
      ∀ (p : MvPolynomial (n × n) K) (g : GL n K),
        (e (algebraMap _ _ p)).1 g = eval (fun q => g.val q.1 q.2) p := by
  let φ : MvPolynomial (n × n) K →ₐ[K] regularFunctions n K := aeval fun q =>
    ⟨fun g => g.val q.1 q.2, Algebra.subset_adjoin (.inl ⟨q, rfl⟩)⟩
  have hφ : ∀ p g, (φ p).1 g = eval (fun q => g.val q.1 q.2) p := fun p g =>
    DFunLike.congr_fun (MvPolynomial.algHom_ext (f := ((Pi.evalAlgHom K _ g).comp
      (regularFunctions n K).val).comp φ) (g := aeval fun q => g.val q.1 q.2)
        fun q => by simp [φ]) p
  have hdet : ∀ v : n × n → K, eval v (mvPolynomialX n n K).det = (of fun i j => v (i, j)).det :=
    fun v => (RingHom.map_det _ _).trans (congrArg det (Matrix.ext fun i j => by simp))
  have hinj : Function.Injective φ := fun p q h => by
    refine mul_right_cancel₀ (det_mvPolynomialX_ne_zero n K) (MvPolynomial.funext fun v => ?_)
    rw [map_mul, map_mul, hdet]
    by_cases hv : (of fun i j => v (i, j)).det = 0
    · rw [hv, mul_zero, mul_zero]
    · exact congrArg (· * _) ((hφ p (.mkOfDetNeZero _ hv)).symm.trans
        ((congrFun (congrArg Subtype.val h) _).trans (hφ q _)))
  have hD : ∀ g : GL n K, (φ (mvPolynomialX n n K).det).1 g = g.val.det := fun g =>
    (hφ _ g).trans (hdet _)
  have hu : ∀ y : Submonoid.powers (mvPolynomialX n n K).det, IsUnit (φ y) := by
    rintro ⟨_, k, rfl⟩
    rw [map_pow]
    have : φ (mvPolynomialX n n K).det *
        ⟨fun g => g.val.det⁻¹, Algebra.subset_adjoin (.inr rfl)⟩ = 1 :=
      Subtype.ext <| funext fun g =>
        (congrArg (· * g.val.det⁻¹) (hD g)).trans (mul_inv_cancel₀ g.det.ne_zero)
    exact (IsUnit.of_mul_eq_one _ this).pow k
  refine ⟨AlgEquiv.ofBijective (IsLocalization.liftAlgHom hu) ⟨?_, ?_⟩, fun p g => ?_⟩
  · exact (IsLocalization.lift_injective_iff hu).2 fun x y =>
      (IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors
        (det_mvPolynomialX_ne_zero n K))).eq_iff.trans hinj.eq_iff.symm
  · refine (IsLocalization.lift_surjective_iff hu).2 fun f => ?_
    obtain ⟨m, p, hp⟩ := SharedLemmasB.Zariski.exists_polynomial_of_mem_regularFunctions f.2
    refine ⟨(p, ⟨_, m, rfl⟩), Subtype.ext (funext fun g => ?_)⟩
    refine (congrArg (f.1 g * ·) ?_).trans ((hp g).trans (hφ p g).symm)
    rw [map_pow]
    exact congrArg (· ^ m) (hD g)
  · exact (congrFun (congrArg Subtype.val (IsLocalization.lift_eq (S := Localization.Away _) hu p))
      g).trans (hφ p g)

end LinearAlgebraicGroup
