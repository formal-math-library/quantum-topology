/-
Bundles induced along homomorphisms of groups, on two charts.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Model
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.PointsHom
import Canon.Lemmas.SatakeTheory.VacuumChart.ReductionFamily
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.StatementNotions.InducedBundle

/-!
# Induced bundles on two charts

A map of families on two charts along a homomorphism of groups identifies the induced bundle.

## Main results

* `ClassicalLanglands.BunG.Model.exists_hom_of_familyAlong`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor LanglandsTheory.BunPicard StatementNotions
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (FamilyAlong)

namespace ClassicalLanglands.BunG.Model

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FinitePresentation k H'] {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {R : Type u} [CommRing R]
  [Algebra k R] {T : TwoChartTorsor H C.toTwoChartCurve R}
  {V : TwoChartTorsor H' C.toTwoChartCurve R}

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver
  HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

/-- A map of families along a homomorphism of groups identifies the induced bundle. -/
theorem exists_hom_of_familyAlong (M : Model T) (W : Model V) (r : FamilyAlong π T V) :
    ∃ f : (inducedBundle X (algHomEquivSpec (π : H →ₐ[k] H'))).obj W.obj ⟶ M.obj,
      f.base = 𝟙 _ := by
  obtain ⟨z, -⟩ := M.isRealisation.exists_torsorMapAlong W.isRealisation r
  have hid : X ◁ 𝟙 ((Spec (.of R)).asOver (Spec (.of k))) = 𝟙 _ := by simp
  obtain ⟨θ, ⟨-, h₂, h₃⟩, -⟩ := existsUnique_induced_desc (algHomEquivSpec (π : H →ₐ[k] H'))
    (toInducedAlong _ W.E) (toInducedAlong_proj _ _) (act_toInducedAlong _ _)
    (q := X ◁ 𝟙 ((Spec (.of R)).asOver (Spec (.of k)))) (F := M.E) z.hom
    (by rw [hid, Category.comp_id, z.hom_proj]) z.act_hom
  exact ⟨⟨𝟙 _, ⟨θ, isPullback_of_equivariant θ h₂ h₃, h₃⟩⟩, rfl⟩

end ClassicalLanglands.BunG.Model
