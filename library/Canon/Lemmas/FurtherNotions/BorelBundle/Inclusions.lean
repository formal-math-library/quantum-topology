import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.ClassicalLanglands.GLTwoBorelTorus

/-!
# The inclusions of a maximal torus, of its Borel subgroup and of the unipotent radical

The inclusions `T → B` and `B → G` are monomorphisms, and for `GL₂` the inclusion `N → B` is not
trivial.

## Main results

* `FurtherNotions.BorelBundle.mono_borelInclusion`, `FurtherNotions.BorelBundle.mono_torusInclusion`
* `FurtherNotions.BorelBundle.radicalInclusion_glTwo_ne_one`
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra
open scoped MonObj TensorProduct

namespace FurtherNotions.BorelBundle

section Inclusions

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}

instance mono_borelInclusion : Mono P.borelInclusion :=
  have : IsClosedImmersion P.borelInclusion.left :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  Over.mono_of_mono_left _

instance mono_torusInclusion : Mono P.torusInclusion :=
  have : IsClosedImmersion P.torusInclusion.left :=
    IsClosedImmersion.spec_of_surjective _ fun a => by
      obtain ⟨b, rfl⟩ := P.torus_surjective a
      exact ⟨Ideal.Quotient.mk P.borel b, rfl⟩
  Over.mono_of_mono_left _

end Inclusions

open GLTwoBorelTorus HopfPoint in
/-- The unipotent radical of the upper triangular matrices is not trivial. -/
theorem radicalInclusion_glTwo_ne_one (k : Type) [Field k] [IsAlgClosed k] :
    (glTwo k).radicalInclusion ≠ 1 := fun h => by
  have h₁ : Spec.mapMulEquiv (WithConv.toConv (Ideal.Quotient.factorₐ k
      (glTwo k).isUnipotentRadical.1.1)) = 1 := h
  have h₂ := congrArg (fun f : WithConv (G k ⧸ (glTwo k).borel →ₐ[k] G k ⧸ (glTwo k).radical) =>
    f.ofConv (Ideal.Quotient.mk _ ((1 : k) ⊗ₜ GLTwo.x 0 1)))
      (Spec.mapMulEquiv.injective (h₁.trans (map_one _).symm))
  have h₃ : Ideal.Quotient.mk (glTwo k).radical ((1 : k) ⊗ₜ GLTwo.x 0 1) = 0 :=
    h₂.trans (by simp [AlgHom.convOne_def, GLTwo.counit_x])
  have h₄ : (glTwo k).radical ≤
      RingHom.ker (dualPoint !![0, 1; 0, 0] : G k →ₐ[k] DualNumber k) := by
    refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)
    rintro _ (rfl | rfl | rfl) <;> simp [dualPoint]
  simpa [dualPoint] using congrArg TrivSqZeroExt.snd (h₄ (Ideal.Quotient.eq_zero_iff_mem.1 h₃))

end FurtherNotions.BorelBundle
