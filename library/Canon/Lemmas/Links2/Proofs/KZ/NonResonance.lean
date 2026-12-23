import Canon.Lemmas.Links2.Algebra.CommutatorEigenvalue
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ComplexOperator
import Canon.Published2.NonResonance

/-!
# Non-resonant operators

The proofs on the Knizhnik–Zamolodchikov equation ask of an element `C` of an algebra that no
positive integer lies in the spectrum of the bracket with `C`. For the operators on a space of
finite dimension this is the official condition, that no nonzero integer is an eigenvalue of it.

## Main results

* `Published2.Links.KZ.isNonResonant_mat_iff`: the two conditions agree.
* `Published2.Links.KZ.endNonResonant_eq`: so do the sets of the multiples with this property.
-/

noncomputable section

open Canon.SimplePole Canon.FiniteType.KZ
open Canon.LinearExpansion (mat)

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace Published2.Links.KZ

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- **Non-resonance** of an operator on a space of finite dimension. -/
theorem isNonResonant_mat_iff (B : Module.End ℂ W) :
    IsNonResonant (mat W B) ↔ NonResonance.IsNonResonant B := by
  constructor
  · intro h n hn
    by_contra hn0
    wlog hpos : 0 < n generalizing n
    · obtain ⟨a, b, ha, hb, hab⟩ := (hasEigenvalue_commutator_iff B _).1 hn
      exact this (-n) ((hasEigenvalue_commutator_iff B _).2
        ⟨b, a, hb, ha, by rw [← neg_sub, hab, Int.cast_neg]⟩) (neg_ne_zero.2 hn0) (by omega)
    obtain ⟨X, hX⟩ := hn.exists_hasEigenvector
    lift n to ℕ using hpos.le
    obtain ⟨u, hu⟩ := h n (by exact_mod_cast hpos)
    have h0 : shifted (mat W B) n (mat W X) = 0 := by
      change (n : ℂ) • mat W X - bracket (mat W B) (mat W X) = 0
      have h1 : B * X - X * B = ((n : ℤ) : ℂ) • X := hX.apply_eq_smul
      rw [bracket_apply, ← map_mul, ← map_mul, ← map_sub, h1, map_smul, Int.cast_natCast, sub_self]
    refine hX.2 ((map_eq_zero_iff _ (mat W).injective).1 ?_)
    have h1 : (u⁻¹.1 * u.1) (mat W X) = 0 := (congrArg u⁻¹.1 (hu ▸ h0)).trans (map_zero _)
    rwa [u.inv_mul] at h1
  · intro h
    by_contra hC
    obtain ⟨m, hm, μ, hμ, e⟩ := exists_eigenvalue_of_not_mem (A := mat W B) (z := 1)
      (by rwa [nonResonantSet, Set.mem_ofPred_eq, one_smul])
    obtain ⟨r, hr, s, hs, rfl⟩ := exists_spectrum_sub_eq hμ
    rw [AlgEquiv.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hr hs
    exact hm.ne' (by exact_mod_cast h m ((hasEigenvalue_commutator_iff B _).2
      ⟨r, s, hr, hs, by rw [← one_mul (r - s), e, Int.cast_natCast]⟩))

/-- The **parameters of non-resonance** of an operator `A` are the numbers `ħ` for which `ħ A` is
non-resonant. -/
theorem endNonResonant_eq (A : Module.End ℂ W) :
    endNonResonant A = {ħ : ℂ | NonResonance.IsNonResonant (ħ • A)} := by
  ext z
  rw [Set.mem_ofPred_eq, ← isNonResonant_mat_iff, map_smul]
  rfl

end Published2.Links.KZ
