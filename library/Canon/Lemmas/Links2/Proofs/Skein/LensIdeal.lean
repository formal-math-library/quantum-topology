import Canon.Lemmas.FurtherNotions.LensSkein.TensorFormula
import Canon.Published2.LensIdeal

/-!
# The relations of a lens space in the skein algebra of the torus

The proofs write the relations of a lens space in the symmetric part of the quantum torus, which is
the skein algebra of the torus by the theorem of Frohman and Gelca.  This isomorphism carries the
official relations to those of the proofs.

## Main result

* `Published2.Links.LensIdeal.map_lensIdeal`
-/

open FurtherNotions Skein QuantumTorus

namespace Published2.Links.LensIdeal

variable (R : Type*) [CommRing R] (A : Rˣ) {a b p q : ℤ}

/-- The isomorphism of the skein algebra of the torus with the symmetric part of the quantum torus
carries the gluing map of the thickened torus to that of the quantum torus. -/
theorem torusIdentification_comp_skeinFlip (h : a * q - b * p = -1) :
    (torusIdentification R A).toLinearMap ∘ₗ skeinFlip R A a p b q =
      torusGluing R A a b p q ∘ₗ (torusIdentification R A).toLinearMap := by
  have hs (z : ℤ × ℤ) : (torusIdentification R A).symm (threaded A detForm z) =
      torusThreaded R A z :=
    (AlgEquiv.symm_apply_eq _).2 (torusIdentification_torusThreaded R A z.1 z.2).symm
  have key : (torusIdentification R A).toLinearMap ∘ₗ skeinFlip R A a p b q ∘ₗ
      (torusIdentification R A).symm.toLinearMap = torusGluing R A a b p q := by
    refine LinearMap.ext_on (span_threaded_pair R A) ?_
    rintro _ (rfl | ⟨z, rfl⟩)
    · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_one, map_torusFlip_one R A h,
        torusGluing_one]
    · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hs]
      rw [map_torusFlip_torusThreaded R A h, torusIdentification_torusThreaded,
        torusGluing_threaded]
  ext x
  rw [← key]
  simp

/-- **The relations of a lens space** in the skein algebra of the torus are those of the proofs, for
all gluing matrices of determinant `-1` and all coefficients. -/
theorem map_lensIdeal (h : a * q - b * p = -1) :
    (Published2.LensIdeal.lensIdeal R A h).map (torusIdentification R A).toLinearMap =
      Skein.lensIdeal R A a b p q := by
  have hk : (LinearMap.ker (solidTorusPush R A)).map (torusIdentification R A).toLinearMap =
      (solidTorusIdeal R A).restrictScalars R := by
    ext y
    obtain ⟨x, rfl⟩ := (torusIdentification R A).surjective y
    exact ((torusIdentification R A).injective.mem_set_image (a := x)).trans
      (Lens.map_shell_eq_zero_iff R A _ (torusIdentification_torusThreaded R A) x)
  rw [Published2.LensIdeal.lensIdeal, Submodule.map_sup, hk, ← Submodule.map_comp]
  refine congrArg (_ ⊔ ·) ((congrArg (Submodule.map · _)
    (torusIdentification_comp_skeinFlip R A h)).trans ?_)
  rw [Submodule.map_comp, hk]

end Published2.Links.LensIdeal
