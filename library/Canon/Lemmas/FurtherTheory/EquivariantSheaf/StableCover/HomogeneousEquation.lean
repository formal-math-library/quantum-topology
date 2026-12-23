import Canon.Lemmas.RingTheory.LaurentCoaction

/-!
# Homogeneous local equations

An ideal of a graded ring that is spanned by homogeneous elements and principal near a prime ideal
is generated there by one homogeneous element, on a neighbourhood that is cut out by a homogeneous
element.

## Main results

* `LaurentCoaction.exists_homogeneous_equation`
-/

open LaurentPolynomial

namespace LaurentCoaction

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {ρ : R →ₐ[k] R[T;T⁻¹]}

/-- An element is the sum of its components. -/
theorem sum_coeff (hρ : IsCoaction ρ) (r : R) :
    ∑ d ∈ (ρ r).coeff.support, (ρ r).coeff d = r := by
  refine Eq.trans ?_ (hρ.1 r)
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single (ρ r)]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [single_eq_C_mul_T, eval₂_C_mul_T, one_zpow, Units.val_one, mul_one]
  rfl

/-- The components of the product with a homogeneous element. -/
theorem coeff_mul_of_mem_piece {x : R} {i : ℤ} (hx : x ∈ piece ρ i) (r : R) (d : ℤ) :
    (ρ (r * x)).coeff (d + i) = (ρ r).coeff d * x := by
  rw [map_mul, (mem_piece ρ).1 hx, ← single_eq_C_mul_T]
  exact AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul d fun e _ => add_left_inj i

/-- If all multiples of an element by the elements of an ideal spanned by homogeneous ones are
multiples of a homogeneous element, so are those of its components. -/
theorem exists_coeff_mul_eq (hρ : IsCoaction ρ) {J : Ideal R} (hJ : ∀ r ∈ J, ∀ d, (ρ r).coeff d ∈ J)
    {f h : R} {d : ℤ} (hf : f ∈ piece ρ d) (hh : ∀ x ∈ J, ∃ c, h * x = c * f) (e : ℤ) {x : R}
    (hx : x ∈ J) : ∃ c, (ρ h).coeff e * x = c * f := by
  have h1 : ∀ i, ∃ c, (ρ h).coeff e * (ρ x).coeff i = c * f := fun i => by
    obtain ⟨c, hc⟩ := hh _ (hJ x hx i)
    refine ⟨(ρ c).coeff (e + i - d), ?_⟩
    rw [← coeff_mul_of_mem_piece (coeff_mem_piece hρ x i), hc, ← coeff_mul_of_mem_piece hf,
      sub_add_cancel]
  choose c hc using h1
  refine ⟨∑ i ∈ (ρ x).coeff.support, c i, ?_⟩
  conv_lhs => rw [← sum_coeff hρ x, Finset.mul_sum]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => hc i

/-- **Homogeneous local equations.** An ideal spanned by homogeneous elements that is principal near
a prime ideal is spanned there by a homogeneous element, on a neighbourhood that is cut out by a
homogeneous element. -/
theorem exists_homogeneous_equation (hρ : IsCoaction ρ) {J q : Ideal R} [hq : q.IsPrime]
    (hJ : ∀ r ∈ J, ∀ d, (ρ r).coeff d ∈ J) {f g : R} (hf : f ∈ J) (hg : g ∉ q)
    (h : ∀ x ∈ J, ∃ c, g * x = c * f) :
    ∃ d, ∃ f' ∈ piece ρ d, f' ∈ J ∧ ∃ e, ∃ g' ∈ piece ρ e, g' ∉ q ∧
      ∀ x ∈ J, ∃ c, g' * x = c * f' := by
  obtain ⟨d, f', hf', hfJ, s, hs, hsf⟩ : ∃ d, ∃ f' ∈ piece ρ d, f' ∈ J ∧ ∃ s ∉ q,
      ∀ x ∈ J, ∃ c, s * x = c * f' := by
    choose c hc using fun d => h _ (hJ f hf d)
    by_cases h1 : ∃ d, c d ∉ q
    · obtain ⟨d, hd⟩ := h1
      refine ⟨d, _, coeff_mem_piece hρ f d, hJ f hf d, c d * g, hq.mul_notMem hd hg,
        fun x hx => ?_⟩
      obtain ⟨b, hb⟩ := h x hx
      exact ⟨b * g, by rw [mul_assoc, hb, mul_assoc, hc]; ring⟩
    · push Not at h1
      let s := g - ∑ d ∈ (ρ f).coeff.support, c d
      have hs : s * f = 0 := by
        rw [sub_mul, Finset.sum_mul, sub_eq_zero]
        conv_lhs => rw [← sum_coeff hρ f, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => hc d
      refine ⟨0, 0, zero_mem _, zero_mem J, s * g, hq.mul_notMem (fun h2 => hg ?_) hg,
        fun x hx => ⟨0, ?_⟩⟩
      · exact (Submodule.sub_mem_iff_left q (sum_mem fun d _ => h1 d)).1 h2
      · obtain ⟨b, hb⟩ := h x hx
        rw [mul_assoc, hb, mul_left_comm, hs, mul_zero, zero_mul]
  obtain ⟨e, he⟩ : ∃ e, (ρ s).coeff e ∉ q := by
    by_contra! h1
    exact hs (sum_coeff hρ s ▸ sum_mem fun e _ => h1 e)
  exact ⟨d, f', hf', hfJ, e, _, coeff_mem_piece hρ s e, he,
    fun x hx => exists_coeff_mul_eq hρ hJ hf' hsf e hx⟩

end LaurentCoaction
