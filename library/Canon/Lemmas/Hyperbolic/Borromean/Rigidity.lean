/-
Rigidity of the Borromean group: an injective homomorphism with free and properly discontinuous
range is a conjugation on the six generators.
-/
import Canon.Lemmas.Hyperbolic.Borromean.GeneratorForms
import Canon.Lemmas.Hyperbolic.Rigidity.SixParabolics

/-!
# Rigidity of the Borromean group on its generators

The six generators `Hyperbolic.Borromean.gen` of the Borromean group are the translations by `2`
and by `4i` and four parabolic Möbius transformations, to which
`Hyperbolic.exists_conj_eq_of_injective_of_free` applies: every injective homomorphism from the
Borromean group to the isometry group of hyperbolic 3-space whose range acts freely and properly
discontinuously agrees on the six generators with the conjugation by one isometry.
-/

open Metric Set

namespace Hyperbolic

namespace Borromean

open UpperHalfSpace

/-- **Rigidity of the Borromean group on its generators.** Every injective homomorphism from the
Borromean group to the isometry group of hyperbolic 3-space whose range acts freely and such that
every closed ball meets only finitely many of its translates under the range agrees on the six
generators with the conjugation by one isometry. -/
theorem exists_conj_gen (ψ : group →* (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hinj : Function.Injective ψ)
    (hfree : ∀ g ∈ ψ.range, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ ψ.range ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite) :
    ∃ h : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ i, ψ ⟨gen i, gen_mem_group i⟩ = h * gen i * h⁻¹ := by
  obtain ⟨h, e0, e1, e2, e3, e4, e5⟩ := exists_conj_eq_of_injective_of_free ψ hinj hfree hpd
    gen_zero gen_one gen_two gen_three gen_four gen_five (gen_mem_group 0) (gen_mem_group 1)
    (gen_mem_group 2) (gen_mem_group 3) (gen_mem_group 4) (gen_mem_group 5)
  refine ⟨h, fun i => ?_⟩
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5

end Borromean

end Hyperbolic
