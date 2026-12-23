/-
Quotients by radicals that are C*-algebras.
-/
import Canon.Lemmas.FurtherTheory.RadicalQuotient.Operators
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

/-!
# Quotients by radicals that are C*-algebras

A representation that realises the quotient of a *-algebra by the radical of a positive linear form
exists exactly if this quotient is a C*-algebra of finite dimension.

## Main result

* `FurtherTheory.RadicalQuotient.exists_isRadicalCStarQuotient_iff`
-/

open scoped ComplexOrder

universe u

namespace FurtherTheory.RadicalQuotient

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- **The quotient by the radical is a C*-algebra.** The quotient of a *-algebra by the radical of a
linear form is realised by operators on a Hilbert space exactly if the form is positive and the
quotient is a C*-algebra of finite dimension. -/
theorem exists_isRadicalCStarQuotient_iff (f : A →ₗ[ℂ] ℂ) :
    (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π : A →ₐ[ℂ] (H →L[ℂ] H)), Subfactor.IsRadicalCStarQuotient f star π) ↔
      (∀ a, 0 ≤ f (star a * a)) ∧
        ∃ (B : Type u) (_ : CStarAlgebra B) (q : A →⋆ₐ[ℂ] B), FiniteDimensional ℂ B ∧
          Function.Surjective q ∧ ∀ a, q a = 0 ↔ ∀ b, f (a * b) = 0 := by
  constructor
  · rintro ⟨H, _, _, _, π, h⟩
    refine ⟨fun a => Complex.nonneg_iff.2 ⟨(h.nonneg a).1, (h.nonneg a).2.symm⟩, ?_⟩
    obtain ⟨S, hS, hcl⟩ := exists_starSubalgebra h
    let φ : A →⋆ₐ[ℂ] (H →L[ℂ] H) := { π with map_star' := h.map_adjoint }
    have hφ : ∀ a, φ a ∈ S := fun a => by
      rw [← SetLike.mem_coe, hS]
      exact ⟨a, rfl⟩
    have : IsClosed (S : Set (H →L[ℂ] H)) := hcl
    refine ⟨S, inferInstance, φ.codRestrict S hφ, ?_, ?_, fun a => ?_⟩
    · have := h.finiteDimensional_range
      rw [← show S.toSubalgebra = π.range from SetLike.coe_injective hS] at this
      exact this
    · rintro ⟨b, hb⟩
      rw [← SetLike.mem_coe, hS] at hb
      obtain ⟨a, rfl⟩ := hb
      exact ⟨a, rfl⟩
    · rw [← h.ker_eq_radical]
      exact Subtype.ext_iff
  · rintro ⟨hf, B, _, q, hB, hq, hker⟩
    let _ : PartialOrder B := CStarAlgebra.spectralOrder B
    have : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
    obtain ⟨s, hs⟩ := q.toAlgHom.toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 hq)
    have hF : ∀ a, f (s (q a)) = f a := fun a => by
      have h1 : q (s (q a)) = q a := LinearMap.congr_fun hs (q a)
      have h2 := (hker (s (q a) - a)).1 (by rw [map_sub, h1, sub_self]) 1
      rwa [mul_one, map_sub, sub_eq_zero] at h2
    let F : B →ₚ[ℂ] ℂ := .mk₀ (f ∘ₗ s) fun b hb => by
      obtain ⟨c, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hb
      obtain ⟨a, rfl⟩ := hq c
      have := hf a
      rwa [← hF, map_mul, map_star] at this
    have hF' : ∀ a, F (q a) = f a := hF
    have hst : ∀ (c : ℂ) (a b : A),
        star (a + c • b) = star a + (starRingEnd ℂ) c • star b := by simp
    have hpos : ∀ a, 0 ≤ (f (star a * a)).re ∧ (f (star a * a)).im = 0 := fun a =>
      ⟨(Complex.nonneg_iff.1 (hf a)).1, (Complex.nonneg_iff.1 (hf a)).2.symm⟩
    refine ⟨F.GNS, inferInstance, inferInstance, inferInstance,
      (F.gnsStarAlgHom.comp q).toAlgHom, hst, star_mul, star_star, hpos, fun a => ?_,
      map_star (F.gnsStarAlgHom.comp q), ?_⟩
    · rw [← hker]
      refine ⟨fun h => (hker a).2 fun b => ?_, fun h => ?_⟩
      · have h1 : F.gnsNonUnitalStarAlgHom (q a) (F.toPreGNS (q b)) = 0 :=
          DFunLike.congr_fun (show F.gnsStarAlgHom (q a) = 0 from h) _
        rw [F.gnsNonUnitalStarAlgHom_apply_coe, ← norm_eq_zero,
          UniformSpace.Completion.norm_coe] at h1
        have h2 := F.preGNS_norm_sq (F.leftMulMapPreGNS (q a) (F.toPreGNS (q b)))
        rw [h1, F.leftMulMapPreGNS_apply, F.ofPreGNS_toPreGNS, F.ofPreGNS_toPreGNS, ← map_mul,
          ← map_star, ← map_mul, hF', Complex.ofReal_zero, zero_pow two_ne_zero] at h2
        have h3 := form_eq_zero_of_null hst hpos h2.symm 1
        rwa [star_one, one_mul] at h3
      · change F.gnsStarAlgHom (q a) = 0
        rw [h, map_zero]
    · have : (F.gnsStarAlgHom.comp q).toAlgHom.range = F.gnsStarAlgHom.toAlgHom.range :=
        SetLike.coe_injective (hq.range_comp F.gnsStarAlgHom)
      rw [this]
      exact inferInstanceAs (FiniteDimensional ℂ (LinearMap.range F.gnsStarAlgHom.toLinearMap))

end FurtherTheory.RadicalQuotient
