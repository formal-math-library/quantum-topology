import Canon.DefectTQFT.Orbifold.OrbifoldDatum
import Canon.Lemmas.DefectTQFT.Examples.ConstantTheory
import Canon.Lemmas.DefectTQFT.Orbifold.SideBordisms

/-!
# Orbifold data of the constant theory

Labels around which the defect data put the transverse spheres of their duals are an orbifold datum
of the constant theory.

## Main definitions

* `FurtherTheory.SurfaceDual.constantDatum`: the datum.
-/

noncomputable section

open CategoryTheory MonoidalCategory DefectTQFT Finset

namespace FurtherTheory.SurfaceDual

universe u v

variable {m : ℕ} {D : DefectData.{u} (m + 1 + 1)} (k : Type v) [Field k]

/-- The constant theory is symmetric. -/
instance braided_theory : (ConstantTheory.theory D k).Braided where
  braided A B := by
    refine (Category.comp_id _).trans (.trans ?_ (braiding_leftUnitor (𝟙_ (ModuleCat k))).symm)
    exact MonoidalCategory.unitors_equal

/-- Labels with their transverse spheres are an orbifold datum of the constant theory. -/
def constantDatum {A : OrbifoldLabels D} (hA : A.HasLowerSpheres) :
    OrbifoldDatum (ConstantTheory.theory D k) where
  toOrbifoldLabels := A
  isModelledAt ε := OrbifoldLabels.isModelledAt_sphereComplex hA ε
  map_move S hS hS' ε := by
    have hSc : Sᶜ.Nonempty := by
      rwa [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]
    obtain ⟨E, B, B', hE, hB, hBo, hB', hBo'⟩ :=
      OrbifoldLabels.exists_sideBordisms_of_lowerSpheres hA hS hSc ε
    exact ⟨E, B, B', hE, hB, fun _ _ => congrFun hBo _, hB', fun _ _ => congrFun hBo' _, rfl⟩

end FurtherTheory.SurfaceDual

end
