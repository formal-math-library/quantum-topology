import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Grading
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Angles

/-!
# The degree of a pair of graded Lagrangian planes is unique

The angles between two transverse Lagrangian planes do not depend on the common orthonormal basis:
the angle `π t` occurs as often as the dimension of the intersection of the second plane with the
first one turned by `π t` says.
-/

open Set Module EmbeddedKahler
open scoped Pointwise

namespace FurtherTheory.SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- The number of angles `π t` between two planes is the dimension of a space that depends on the
planes only. -/
theorem finrank_turned_inf {e : Fin d → E} {α : Fin d → ℝ} (he : LinearIndependent ℂ e)
    (hα : ∀ j, α j ∈ Ioo (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    finrank ℝ ↥((Circle.exp (Real.pi * t) : ℂ) • Submodule.span ℝ (range e) ⊓
      Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j)) =
      Fintype.card {j // α j = t} := by
  have key : (Circle.exp (Real.pi * t) : ℂ) • Submodule.span ℝ (range e) ⊓
      Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j) =
      Submodule.span ℝ (range fun j : {j // α j = t} => (Circle.exp (Real.pi * t) : ℂ) • e j) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro x ⟨hx, hx'⟩
      obtain ⟨_, hy, rfl⟩ := hx
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
      obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx'
      have h1 : ∀ j, (b j : ℂ) * Circle.exp (Real.pi * α j) = Circle.exp (Real.pi * t) * a j := by
        refine fun j => sub_eq_zero.1 (Fintype.linearIndependent_iff.1 he (fun j =>
          (b j : ℂ) * Circle.exp (Real.pi * α j) - Circle.exp (Real.pi * t) * a j) ?_ j)
        simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, Complex.coe_smul,
          ← Finset.smul_sum]
        exact sub_eq_zero.2 hb
      change (Circle.exp (Real.pi * t) : ℂ) • ∑ j, a j • e j ∈ _
      rw [Finset.smul_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_comm]
      by_cases hj : α j = t
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
      · have h2 : (a j : ℂ) = b j * Circle.exp (Real.pi * (α j - t)) := by
          rw [mul_sub, Circle.exp_sub, Circle.coe_div, mul_div_assoc', h1,
            mul_div_cancel_left₀ _ (Circle.coe_ne_zero _)]
        have h3 : b j * Real.sin (Real.pi * (α j - t)) = 0 := by
          rw [← Complex.exp_ofReal_mul_I_im, ← Complex.im_ofReal_mul, ← Circle.coe_exp, ← h2,
            Complex.ofReal_im]
        have h4 : Real.sin (Real.pi * (α j - t)) ≠ 0 := by
          rw [Ne, Real.sin_eq_zero_iff_of_lt_of_lt]
          · exact mul_ne_zero Real.pi_ne_zero (sub_ne_zero.2 hj)
          · nlinarith [Real.pi_pos, (hα j).1, ht.2]
          · nlinarith [Real.pi_pos, (hα j).2, ht.1]
        have h5 : a j = 0 := by
          rw [(mul_eq_zero.1 h3).resolve_right h4] at h2
          simpa using h2
        rw [h5, zero_smul]
        exact Submodule.zero_mem _
    · rintro _ ⟨⟨j, rfl⟩, rfl⟩
      exact ⟨Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.subset_span (mem_range_self j)),
        Submodule.subset_span ⟨j, rfl⟩⟩
  rw [key, finrank_span_eq_card]
  exact ((linearIndependent_smul he fun _ => Circle.coe_ne_zero _).restrict_scalars' ℝ).comp _
    Subtype.val_injective

/-- **The degree of a pair of graded Lagrangian planes is unique.** -/
theorem hasMaslovDegree_unique {Y : Set E} {y : E} {Λ₀ Λ₁ : Submodule ℝ E} {a₀ a₁ : ℝ} {k k' : ℤ}
    (h : HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k) (h' : HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k') :
    k = k' := by
  obtain ⟨d, e, α, he, hs, hα, rfl, rfl, hk⟩ := h
  obtain ⟨d', e', α', he', hs', hα', h0, h1, hk'⟩ := h'
  have hspan := Submodule.restrictScalars_injective ℝ ℂ E (hs.trans hs'.symm)
  obtain rfl : d = d' := by
    have h2 := finrank_span_eq_card he.linearIndependent
    rw [hspan, finrank_span_eq_card he'.linearIndependent] at h2
    simpa using h2.symm
  have hm : Finset.univ.val.map α = Finset.univ.val.map α' := by
    refine Multiset.ext' fun t => ?_
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · have h2 := finrank_turned_inf he.linearIndependent hα ht
      rw [h0, h1, finrank_turned_inf he'.linearIndependent hα' ht, Fintype.card_subtype,
        Fintype.card_subtype] at h2
      simp only [Multiset.count_map, eq_comm (a := t)]
      exact h2.symm
    · rw [Multiset.count_eq_zero.2, Multiset.count_eq_zero.2] <;>
        rw [Multiset.mem_map] <;> rintro ⟨j, -, rfl⟩
      exacts [ht (hα' j), ht (hα j)]
  have hsum : ∑ j, α j = ∑ j, α' j := congrArg Multiset.sum hm
  exact_mod_cast hk.trans (hsum ▸ hk'.symm)

end FurtherTheory.SymplecticKhovanov
