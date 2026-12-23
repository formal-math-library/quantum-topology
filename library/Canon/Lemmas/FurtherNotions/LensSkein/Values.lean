/-
The elements of the skein module of a lens space given by parallel copies of a core.
-/
import Canon.Lemmas.Skein.LensSpace
import Canon.Skein.LensSpace.SolidTori
import Canon.Skein.SolidTorusStacking

/-!
# Values of the tensor product formula for lens spaces

The tensor product formula `FurtherNotions.LensSkeinModule.tensorEquiv` sends `1 ⊗ αᵏ` to the image of
the `k`-th power of the core class under the inclusion of the second solid torus.

## Main results

* `FurtherNotions.LensSkeinModule.tensorEquiv_one_tmul`: links in the second solid torus.
* `FurtherNotions.LensSkeinModule.corePow_eq_map`: the elements `1 ⊗ αᵏ`.
* `FurtherNotions.LensSkeinModule.exists_lensSkein_equiv`: the presentation `Skein.LensSkein`.
* `FurtherNotions.LensSkeinModule.span_corePow`: the theorem of Hoste and Przytycki.
-/

open Skein Skein.Lens Skein.QuantumTorus TensorProduct
open scoped Manifold

noncomputable section

namespace FurtherNotions.LensSkeinModule

variable {a b p q : ℤ} (R : Type*) [CommRing R] (A : Rˣ) (h : a * q - b * p = -1)

/-- The tensor product formula sends `1 ⊗ y` to the class of `y` in the second solid torus. -/
theorem tensorEquiv_one_tmul (γ : SkeinAlgebra Surface.torusOrientation R A) :
    tensorEquiv R A h (LensTensor.mk R A a b p q
        (SolidTorusSkein.mk R A 1 ⊗ₜ[R] SolidTorusSkein.mk R A (torusIdentification R A γ))) =
      SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (GluedLensSpace.orientation h) R A (GluedLensSpace.second h ∘ shell) γ :=
  Classical.choose_spec ((GluedLensSpace.isTorusGluing h).existsUnique_tensorEquiv R A
    (by simp)).exists γ

/-- The element `1 ⊗ αᵏ` is the image of the `k`-th power of the core class under the inclusion of
the second solid torus. -/
theorem corePow_eq_map (k : ℕ) :
    corePow R A h k = SkeinModule.map (thickenedOrientation annulusOrientation)
      (GluedLensSpace.orientation h) R A (GluedLensSpace.second h) (annulusCoreClass R A ^ k) := by
  have hT := GluedLensSpace.isTorusGluing h
  have h1 := tensorEquiv_one_tmul R A h (torusThreaded R A (1, 0) ^ k)
  rw [map_pow, torusIdentification_torusThreaded] at h1
  refine h1.trans ?_
  rw [SkeinModule.map_comp hT.contMDiff₂ hT.injective₂ hT.preserves₂ contMDiff_shell
    injective_shell preserves_shell, LinearMap.comp_apply, map_shell_torusThreaded_one_zero_pow]
  rfl

/-- The presentation `Skein.LensSkein` by the relations of the curves `(m, n)_T` is isomorphic to the
skein module of the lens space, the class of a tensor going to its value under the tensor product
formula. -/
theorem exists_lensSkein_equiv :
    ∃ e : LensSkein R A a b p q ≃ₗ[R] SkeinModule (GluedLensSpace.orientation h) R A,
      ∀ t, e (LensSkein.mk R A a b p q t) = tensorEquiv R A h (LensTensor.mk R A a b p q t) := by
  obtain ⟨e, he⟩ := exists_lensTensor_equiv_lensSkein R A h
  exact ⟨e.symm.trans (tensorEquiv R A h), fun t => congrArg (tensorEquiv R A h)
    ((LinearEquiv.symm_apply_eq e).2 (he t).symm)⟩

/-- **The theorem of Hoste and Przytycki** for the skein module of links in the lens space
`L(p, q)`: the `⌊p/2⌋ + 1` elements `1 ⊗ αᵏ`, `0 ≤ k ≤ ⌊p/2⌋`, span it. -/
theorem span_corePow {p : ℕ} (hp : 0 < p) (h : a * q - b * p = -1) :
    Submodule.span R (Set.range fun k : Fin (p / 2 + 1) => corePow R A h k) = ⊤ := by
  obtain ⟨e, he⟩ := exists_lensSkein_equiv R A h
  have he' : ∀ k, corePow R A h k = e (LensSkein.corePow R A a b p q k) := fun k => (he _).symm
  simp_rw [he']
  rw [Set.range_comp' e, ← LinearEquiv.coe_coe, Submodule.span_image,
    lens_span_corePow R A a b q p hp h, Submodule.map_top, LinearEquiv.range]

end FurtherNotions.LensSkeinModule
