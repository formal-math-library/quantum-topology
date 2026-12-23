/-
A closed torus has no Fuchsian homomorphism.
-/
import Canon.Lemmas.Hyperbolic.PowerQuotients
import Canon.Lemmas.FurtherNotions.FuchsianComponent.ShearProduct

/-!
# A closed torus has no Fuchsian homomorphism

Commuting independent elements of a discrete group without torsion of isometries of hyperbolic
space are translations at one point at infinity, by vectors independent over the real numbers.  So
they are not both given by real matrices, and a free abelian group of rank two has no discrete
faithful image in `PSL(2, ℝ)`.

## Main results

* `FurtherNotions.FuchsianComponent.not_real_of_discrete`: there is no such image.
-/

open ComplexConjugate Hyperbolic Matrix
open scoped MatrixGroups

namespace FurtherNotions.FuchsianComponent

/-- The squares of the first column of a matrix that conjugates a translation to a real matrix are
real multiples of the conjugate of its vector. -/
theorem im_sq_mul_eq_zero {Q : SL(2, ℂ)} {w : ℂ} {M : SL(2, ℝ)}
    (h : (SpecialLinearGroup.map (algebraMap ℝ ℂ) M : PSL(2, ℂ)) =
      (Q * translationMatrix w * Q⁻¹ : SL(2, ℂ))) (i : Fin 2) : (Q i 0 ^ 2 * w).im = 0 := by
  obtain ⟨-, h1, h2, -⟩ := conj_translationMatrix_apply Q w
  rcases (Pleated.coe_eq_coe_iff _ _).1 h with h | h <;> rw [h] at h1 h2 <;> fin_cases i
  · simp [← h1]
  · simp [← neg_eq_iff_eq_neg.2 h2]
  · simp [← h1]
  · simp [← neg_eq_iff_eq_neg.2 h2]

/-- **A free abelian group of rank two has no discrete faithful real image.** -/
theorem not_real_of_discrete {r : Multiplicative (ℤ × ℤ) →* PSL(2, ℂ)}
    (hr : Function.Injective r) (hd : DiscreteTopology r.range)
    (hreal : ∀ g, ∃ M : SL(2, ℝ),
      (SpecialLinearGroup.map (algebraMap ℝ ℂ) M : PSL(2, ℂ)) = r g) : False := by
  have hpd := finite_closedBall_of_discrete hd
  have hfree : ∀ g ∈ r.range.map pslIsometry, ∀ p : UpperHalfSpace, g p = p → g = 1 := by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ p hp
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1
      (isOfFinOrder_of_apply_eq_self hpd ⟨_, ⟨a, rfl⟩, rfl⟩ hp)
    rw [← map_pow, ← map_pow] at h
    have h1 : a ^ n = 1 := hr (pslIsometry_injective_of_moebius (by rw [h, map_one, map_one]))
    have h2 : n • a.toAdd = 0 := congrArg Multiplicative.toAdd h1
    have h3 : a = 1 := Multiplicative.toAdd.injective ((smul_eq_zero.1 h2).resolve_left hn.ne')
    rw [h3, map_one, map_one]
  let a : Multiplicative (ℤ × ℤ) := .ofAdd (1, 0)
  let b : Multiplicative (ℤ × ℤ) := .ofAdd (0, 1)
  obtain ⟨P, u, v, hu, hv, -, him⟩ := exists_translation_coordinates hfree hpd
    (a := r a) (b := r b) ⟨_, ⟨a, rfl⟩, rfl⟩ ⟨_, ⟨b, rfl⟩, rfl⟩ ((Commute.all a b).map r)
    fun m n h => by
      rw [← map_zpow r, ← map_zpow r, ← map_mul r] at h
      have h1 := congrArg Multiplicative.toAdd (hr (h.trans (map_one r).symm))
      simpa [a, b] using h1
  obtain ⟨Q, rfl⟩ := QuotientGroup.mk_surjective P
  have key : ∀ (g : Multiplicative (ℤ × ℤ)) (w : ℂ), (Q : PSL(2, ℂ))⁻¹ * r g * Q =
      (translationMatrix w : PSL(2, ℂ)) → ∀ i, (Q i 0 ^ 2 * w).im = 0 := fun g w hw => by
    obtain ⟨M, hM⟩ := hreal g
    refine im_sq_mul_eq_zero (M := M) ?_
    rw [hM, QuotientGroup.mk_mul, QuotientGroup.mk_mul, ← hw, QuotientGroup.mk_inv]
    group
  obtain ⟨i, hi⟩ : ∃ i, Q i 0 ≠ 0 := by
    by_contra! h
    have := Q.2
    rw [Matrix.det_fin_two, h 0, h 1] at this
    simp at this
  have h1 := key a u hu i
  have h2 := key b v hv i
  have h3 : ((Q i 0 ^ 2 * u) * conj (Q i 0 ^ 2 * v)).im = 0 := by
    rw [Complex.mul_im, Complex.conj_im, h1, h2, neg_zero, mul_zero, zero_mul, add_zero]
  rw [map_mul, mul_mul_mul_comm, Complex.mul_conj, Complex.im_ofReal_mul] at h3
  exact him ((mul_eq_zero.1 h3).resolve_left (by simpa using hi))

end FurtherNotions.FuchsianComponent
