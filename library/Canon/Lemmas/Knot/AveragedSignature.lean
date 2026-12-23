/-
Averaged signatures of hermitian matrices of Laurent polynomials.
-/
import Canon.Knot.CassonGordonSignature
import Canon.Lemmas.LinearAlgebra.HermitianInertia
import Canon.Lemmas.Knot.TwistedPairing

/-!
# Averaged signatures of hermitian Laurent matrices

A matrix over `ℂ[t, t⁻¹]` that is hermitian for conjugation and `t ↦ t⁻¹` is a hermitian matrix
at every unit complex number, nonsingular at all but finitely many of them if its determinant is
not zero.  So its averaged signature exists.

## Main results

* `Knot.IsTwistedIntersectionMatrix.isHermitian_map_eval`: the values are hermitian.
* `Knot.IsCassonGordonSignature.exists_isAveragedSignature`: the averaged signature exists.
-/

open scoped LaurentPolynomial Topology ComplexConjugate
open Filter Set

noncomputable section

namespace Knot

namespace IsTwistedIntersectionMatrix

/-- Evaluation at a unit complex number carries the involution to complex conjugation. -/
theorem eval_conjugate (ζ : Circle) (f : ℂ[T;T⁻¹]) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits ζ) (conjugate f) =
      conj (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits ζ) f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [conjugate_add, map_add, map_add, map_add, hf, hg]
  | C_mul_T n a =>
    rw [conjugate_mul, conjugate_C, conjugate_T, map_mul, map_mul, map_mul,
      LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
      LaurentPolynomial.eval₂_T, RingHom.id_apply, RingHom.id_apply, zpow_neg, ← map_zpow,
      ← map_inv]
    congr 1
    exact Circle.coe_inv_eq_conj _

/-- A matrix that is hermitian for the involution has hermitian values on the circle. -/
theorem isHermitian_map_eval {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]}
    (hA : ∀ i j, conjugate (A j i) = A i j) (ζ : Circle) :
    (A.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits ζ))).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  rw [Matrix.map_apply, Matrix.map_apply, Complex.star_def, ← eval_conjugate, hA]

end IsTwistedIntersectionMatrix

namespace IsCassonGordonSignature

open IsTwistedIntersectionMatrix (conjugate eval_conjugate isHermitian_map_eval)

/-- The signature of a hermitian matrix is the number of positive minus that of negative
eigenvalues. -/
theorem hermitianSignature_eq_card_sub {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.IsHermitian) :
    hermitianSignature A = (Fintype.card {i // 0 < 1 * hA.eigenvalues i} : ℤ) -
      Fintype.card {i // 0 < (-1) * hA.eigenvalues i} := by
  simp only [hermitianSignature, hA.roots_charpoly_eq_eigenvalues, Multiset.filter_map,
    Multiset.card_map, Function.comp_def, Fintype.card_subtype, one_mul, neg_one_mul, neg_pos]
  rfl

/-- Near an argument at which the value of a hermitian matrix is nonsingular the signature of the
value is constant. -/
theorem eventually_hermitianSignature_eq {k : ℕ} {X : Type*} [TopologicalSpace X]
    {F : X → Matrix (Fin k) (Fin k) ℂ} (hF : ∀ x, (F x).IsHermitian) {x₀ : X}
    (hc : ContinuousAt F x₀) (hdet : (F x₀).det ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, hermitianSignature (F x) = hermitianSignature (F x₀) := by
  filter_upwards [Matrix.IsHermitian.eventually_card_pos_eq hF hc hdet] with x hx
  rw [hermitianSignature_eq_card_sub (hF x), hermitianSignature_eq_card_sub (hF x₀), hx.1, hx.2]

/-- The value of a Laurent polynomial at `exp (i x)` depends continuously on `x`. -/
theorem continuous_eval_exp (f : ℂ[T;T⁻¹]) : Continuous fun x : ℝ =>
    LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp x)) f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | C_mul_T n a =>
    simp only [LaurentPolynomial.eval₂_C_mul_T, ← map_zpow, ← Circle.exp_zsmul]
    exact continuous_const.mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_const_smul n)))

/-- A nonzero Laurent polynomial does not vanish at `exp (i x)` for `x ≠ θ` near `θ`. -/
theorem eventually_eval_exp_ne_zero {f : ℂ[T;T⁻¹]} (hf : f ≠ 0) (θ : ℝ) : ∀ᶠ x in 𝓝[≠] θ,
    LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp x)) f ≠ 0 := by
  obtain ⟨N, p, hp⟩ := f.exists_T_pow
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, (LaurentPolynomial.isUnit_T _).mul_left_eq_zero] at hp
    exact hf hp
  have hroot : ∀ᶠ x in 𝓝[≠] θ, ∀ z ∈ p.roots.toFinset, (Circle.exp x : ℂ) ≠ z := by
    refine (eventually_all_finset _).2 fun z _ => ?_
    by_cases hz : (Circle.exp θ : ℂ) = z
    · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (sub_lt_self θ Real.two_pi_pos)
        (lt_add_of_pos_right θ Real.two_pi_pos)), self_mem_nhdsWithin] with x hx hne h
      obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective (h.trans hz.symm))
      have h1 : (-1 : ℝ) < j := by
        by_contra hle
        nlinarith [hx.1, Real.two_pi_pos]
      have h2 : (j : ℝ) < 1 := by
        by_contra hle
        nlinarith [hx.2, Real.two_pi_pos]
      have : j = 0 := by
        have := (show ((-1 : ℤ) : ℝ) < j by exact_mod_cast h1)
        have := Int.cast_lt.1 this
        have := (show j < (1 : ℤ) by exact_mod_cast h2)
        omega
      exact hne (by simpa [this] using hj)
    · exact nhdsWithin_le_nhds
        ((continuous_subtype_val.comp Circle.exp.continuous).continuousAt.eventually_ne hz)
  filter_upwards [hroot] with x hx h0
  have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp x))) hp
  rw [map_mul, h0, zero_mul, LaurentPolynomial.eval₂_toLaurent] at this
  exact hx _ (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hp0).2 this)) rfl

/-- **The averaged signature exists.**  For a hermitian Laurent matrix with nonzero determinant
the signature of the value is constant on each side of every unit complex number near it. -/
theorem exists_isAveragedSignature {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]}
    (hA : ∀ i j, conjugate (A j i) = A i j) (hdet : A.det ≠ 0) (ζ₀ : Circle) :
    ∃ s, IsAveragedSignature A ζ₀ s := by
  set F : ℝ → Matrix (Fin k) (Fin k) ℂ := fun x =>
    A.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp x))) with hF
  obtain ⟨θ, hθ⟩ : ∃ θ, Circle.exp θ = ζ₀ := ⟨_, Circle.exp_arg ζ₀⟩
  have hcont : Continuous F := continuous_matrix fun i j => continuous_eval_exp (A i j)
  have hdetF : ∀ x, (F x).det =
      LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp x)) A.det := fun x =>
    ((LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp x))).map_det A).symm
  have hconst : ∀ {I : Set ℝ}, IsPreconnected I → (∀ x ∈ I, (F x).det ≠ 0) → ∀ y ∈ I, ∀ x ∈ I,
      hermitianSignature (F x) = hermitianSignature (F y) := fun hI hne y hy x hx =>
    hI.constant (fun z hz => (continuousAt_const.congr <|
      (eventually_hermitianSignature_eq (fun x => isHermitian_map_eval hA _) hcont.continuousAt
        (hne z hz)).mono fun _ h => h.symm).continuousWithinAt) hx hy
  obtain ⟨δ, hδ, hne⟩ : ∃ δ > 0, ∀ x, x ≠ θ → |x - θ| < δ → (F x).det ≠ 0 := by
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (eventually_eval_exp_ne_zero hdet θ))
    exact ⟨δ, hδ, fun x hx hd => by rw [hdetF]; exact h (by rwa [Real.dist_eq]) hx⟩
  refine ⟨_, θ, hermitianSignature (F (θ + δ / 2)), hermitianSignature (F (θ - δ / 2)), hθ,
    ?_, ?_, rfl⟩
  · filter_upwards [Ioo_mem_nhdsGT (show θ < θ + δ by linarith)] with x hx
    exact hconst isPreconnected_Ioo (fun z hz => hne z hz.1.ne'
      (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2])) _
      ⟨by linarith, by linarith⟩ x hx
  · filter_upwards [Ioo_mem_nhdsLT (show θ - δ < θ by linarith)] with x hx
    exact hconst isPreconnected_Ioo (fun z hz => hne z hz.2.ne
      (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2])) _
      ⟨by linarith, by linarith⟩ x hx

end IsCassonGordonSignature

end Knot
