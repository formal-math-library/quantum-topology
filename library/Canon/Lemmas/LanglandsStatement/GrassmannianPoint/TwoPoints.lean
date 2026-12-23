import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Mathlib.Algebra.Field.Rat

/-!
# A proper scheme with two rational points

## Main results

* `LanglandsStatement.GrassmannianPoint.exists_isProper_hom_ne`
-/

open CategoryTheory AlgebraicGeometry

namespace LanglandsStatement.GrassmannianPoint

/-- Two rational points are a proper scheme with two different rational points. -/
theorem exists_isProper_hom_ne : ∃ (X : Over (Spec (CommRingCat.of ℚ)))
    (x y : testScheme (CommAlgCat.of ℚ ℚ) ⟶ X), IsProper X.hom ∧ x ≠ y := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ)))) :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  refine ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ)))),
    testHom (CommAlgCat.ofHom (AlgHom.fst ℚ ℚ ℚ)), testHom (CommAlgCat.ofHom (AlgHom.snd ℚ ℚ ℚ)),
    inferInstanceAs (IsProper (Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ))))), fun e => ?_⟩
  have e' : CommAlgCat.ofHom (AlgHom.fst ℚ ℚ ℚ) = CommAlgCat.ofHom (AlgHom.snd ℚ ℚ ℚ) :=
    congrArg Quiver.Hom.unop (algSpec.fullyFaithful.map_injective e)
  exact one_ne_zero (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom e') ((1, 0) : ℚ × ℚ))

end LanglandsStatement.GrassmannianPoint
