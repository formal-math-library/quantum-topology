import Canon.Lemmas.FurtherTheory.StolzTeichner.Translation

/-!
# Open pieces of the super Euclidean plane as families

An open piece of the product of a superdomain with the super Euclidean plane is a family of super
Euclidean surfaces over the superdomain, with one chart.

## Main definitions

* `FurtherTheory.CSManifold.planeFamily q hD`: this family.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.CSManifold

variable {p : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}
  {D : Opens (EuclideanSpace ℝ (Fin p) × ℂ)}

/-- The coordinates `z`, `z̄` and `θ` on an open piece of the plane. -/
def standardChart (q : ℕ) (D : Opens (EuclideanSpace ℝ (Fin p) × ℂ)) :
    PlaneChart (planeDomain q D) :=
  planeChart q D (U := D) contDiff_snd.contDiffOn

/-- An open piece of `V^{p|q} × 𝔼^{2|1}` as a family of super Euclidean surfaces. -/
def planeFamily (q : ℕ) (hD : ∀ x ∈ D, x.1 ∈ V) : EuclideanFamily (superDomain p q V) where
  total := planeDomain q D
  proj := planeProj q hD
  atlas := {standardChart q D}
  isOpenEmbedding := by
    rintro _ rfl
    exact isOpenEmbedding_planeChart contDiff_snd.contDiffOn contDiff_snd.contDiffOn le_rfl
      (fun _ h => h) (fun _ h => h) (fun _ _ => rfl) (fun _ _ => rfl) hD
  exists_chart y := ⟨_, rfl, y.2⟩
  isometricAt := by
    rintro _ rfl _ rfl y hy -
    refine isometricAt_planeChart hD contDiff_snd.contDiffOn le_rfl (τ := 0) contDiffOn_const _
      le_rfl (fun x => ?_) (fun x => ?_) (fun x => rfl) hy
    · exact congrArg (algebraMap ℂ _) (zero_add _).symm
    · exact congrArg (fun c => algebraMap ℂ _ (starRingEnd ℂ c)) (zero_add _).symm

end FurtherTheory.CSManifold

end
