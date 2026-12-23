import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.QuasiSmoothFromBundleChart
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Proofs.BundleChart
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicGeometry

/-!
# The geometry clauses for a reductive group and its parabolic subgroups

Bundles for a reductive group and for its parabolic subgroups have charts that meet all bundles
with connection over fields.  So their stacks of local systems are quasi-smooth, with smooth
charts at all points over fields, and the one of the group has an affine atlas.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `LanglandsSpectral.isQuasiSmoothStack_localSystems_parabolic`,
  `LanglandsSpectral.nonempty_smoothChartAt_localSystems_parabolic`: the parabolic subgroups.
* `LanglandsSpectral.isQuasiSmoothStack_and_atlas_localSystems`,
  `LanglandsSpectral.isArtinStack_localSystems`,
  `LanglandsSpectral.nonempty_smoothChartAt_localSystems`: the group.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite AlgebraicGeometry DerivedGeometry
open DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands ClassicalLanglands.BunG

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG

section Parabolic

variable (H' : Type u) [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H') (Z : Prestack k)
  (η : classifyingPoints k H' ⟶ Z.obj) (hπ : HopfAlgebra.IsParabolic π)
  (hη : IsClassifyingStack k H' η)

include hπ hη

/-- **Local systems for the parabolic subgroups of a reductive group are quasi-smooth.** -/
theorem isQuasiSmoothStack_localSystems_parabolic :
    IsQuasiSmoothStack (localSystems X Z) := by
  have := hπ.finiteType
  have := hπ.smooth
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨R, _, _, _, P, hP, hfields⟩ := exists_bundleChart_of_closedSubgroup X π hπ.1 hμ
  exact (localSystems_presentation_of_bundleChart P hη hP hfields).1.isQuasiSmoothStack

/-- **Local systems for the parabolic subgroups have smooth charts at their points over fields.** -/
theorem nonempty_smoothChartAt_localSystems_parabolic (t : (localSystems X Z).points _⦋0⦌)
    (L : CommAlgCat.{u} k) (hL : IsField L)
    (ht : (localSystems X Z).proj.app _ t = constantVertex L)
    (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌)
    (hv : Nonempty (SSet.hoObj v.1.1 ≅ SSet.hoObj t)) :
    Nonempty (SmoothChartAt (localSystems X Z) v) := by
  have := hπ.finiteType
  have := hπ.smooth
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨R, _, _, _, P, hP, hfields⟩ := exists_bundleChart_of_closedSubgroup X π hπ.1 hμ
  exact (localSystems_presentation_of_bundleChart P hη hP hfields).2.2 t L hL ht v hv

end Parabolic

variable (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj) (hη : IsClassifyingStack k H η)

include hη

omit [Algebra.FiniteType k H] in
/-- **Local systems for a connected reductive group are quasi-smooth with an affine atlas.** -/
theorem isQuasiSmoothStack_and_atlas_localSystems :
    IsQuasiSmoothStack (localSystems X BG) ∧
      ∃ u : PUnit.{u + 2} → (localSystems X BG).points _⦋0⦌,
        IsSmoothAtlas (localSystems X BG) u := by
  have : Algebra.Smooth k H := hG.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨R, _, _, _, P, hP, hfields⟩ :=
    exists_bundleChart_of_closedSubgroup X (BialgHom.id k H) Function.surjective_id hμ
  have h := localSystems_presentation_of_bundleChart P hη hP hfields
  exact ⟨h.1.isQuasiSmoothStack, h.2.1⟩

omit [Algebra.FiniteType k H] in
/-- Local systems for a connected reductive group form an Artin stack with affine diagonal. -/
theorem isArtinStack_localSystems : IsArtinStack (localSystems X BG) := by
  have : Algebra.Smooth k H := hG.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨R, _, _, _, P, hP, hfields⟩ :=
    exists_bundleChart_of_closedSubgroup X (BialgHom.id k H) Function.surjective_id hμ
  exact (localSystems_presentation_of_bundleChart P hη hP hfields).1.isArtinStack

omit [Algebra.FiniteType k H] in
/-- **Local systems for a connected reductive group have smooth charts at their points over
fields.** -/
theorem nonempty_smoothChartAt_localSystems (t : (localSystems X BG).points _⦋0⦌)
    (K : CommAlgCat.{u} k) (hK : IsField K)
    (ht : (localSystems X BG).proj.app _ t = constantVertex K)
    (w : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌)
    (hw : Nonempty (SSet.hoObj w.1.1 ≅ SSet.hoObj t)) :
    Nonempty (SmoothChartAt (localSystems X BG) w) := by
  have : Algebra.Smooth k H := hG.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨R, _, _, _, P, hP, hfields⟩ :=
    exists_bundleChart_of_closedSubgroup X (BialgHom.id k H) Function.surjective_id hμ
  exact (localSystems_presentation_of_bundleChart P hη hP hfields).2.2 t K hK ht w hw

end LanglandsSpectral

end
