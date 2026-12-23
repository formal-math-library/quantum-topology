import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.ChartLocality
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.OverlapFamily

/-!
# Local systems on the charts of the projective line are Postnikov local

For a Postnikov local prestack the maps out of the de Rham prestacks of the affine line and of the
overlap of the two charts of the projective line into it are Postnikov local, as both are separated
and locally of finite type.

## Main result

* `LanglandsStatement.ProjectiveLine.isPostnikovLocal_chartSystems`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [Field k] [CharZero k]

/-- **Local systems on the charts and on their overlap are Postnikov local** when their values
are. -/
theorem isPostnikovLocal_chartSystems (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : SSet.leftFibrations W.hom)
    (h : IsPostnikovLocal W) :
    IsPostnikovLocal (mappingFibration (schemeDeRham (chartLine k)).obj W) ∧
      IsPostnikovLocal (mappingFibration
        (schemeDeRham (pullback (chartIncl k 0) (chartIncl k 1))).obj W) := by
  have : LocallyOfFiniteType (chartLine k).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      ((RingHom.finiteType_algebraMap (A := k) (B := MvPolynomial (Fin 1) k)).2 inferInstance)
  have : IsSeparated (chartLine k).hom := inferInstanceAs (IsSeparated (Spec.map _))
  obtain ⟨_, _⟩ := isSeparated_and_locallyOfFiniteType_overlap k
  exact ⟨isPostnikovLocal_mappingFibration_schemeDeRham hT _ hW h,
    isPostnikovLocal_mappingFibration_schemeDeRham hT _ hW h⟩

end LanglandsStatement.ProjectiveLine

end
