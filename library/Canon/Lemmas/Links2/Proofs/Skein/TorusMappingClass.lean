import Canon.Homfly.TorusSkein
import Canon.Lemmas.SkeinStructure.TorusCurves.SlopePowerSum

/-!
# The automorphism of the skein algebra of the torus given by a matrix

The official map `Homfly.TorusAlgebra.mappingClassMap` of the skein of the thickened torus is
linear.  `SkeinStructure.mappingClassAlgEquiv` is the automorphism of the skein algebra with the
same values.

## Main result

* `eq_mappingClassAlgEquiv_iff`: the automorphism is determined by the official map.
-/

open Matrix Homfly

namespace Published2.Links.TorusMappingClass

variable {R : Type*} [CommRing R] {a z δ : R}

/-- **The automorphism of the skein algebra of the torus given by a matrix** of `SL₂(ℤ)` is the only
automorphism of the algebra whose linear map is the official map of the skein of the torus, for all
parameters of the skein. -/
theorem eq_mappingClassAlgEquiv_iff {γ : SpecialLinearGroup (Fin 2) ℤ}
    {f : FramedSkeinAlgebra Surface.torusOrientation a z δ ≃ₐ[R]
      FramedSkeinAlgebra Surface.torusOrientation a z δ} :
    f = SkeinStructure.mappingClassAlgEquiv a z δ γ ↔
      f.toLinearMap = TorusAlgebra.mappingClassMap a z δ γ := by
  rw [← SkeinStructure.mappingClassAlgEquiv_toLinearMap, AlgEquiv.toLinearMap_injective.eq_iff]

end Published2.Links.TorusMappingClass
