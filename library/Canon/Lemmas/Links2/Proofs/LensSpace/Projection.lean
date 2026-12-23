/-
Oriented presentations of a lens space and projections of the sphere onto it.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.LensSpace.Bridge

/-!
# The two forms of the projection of the sphere onto a lens space

A presentation `π` of an oriented three-manifold `M` as the lens space `L(p, q)`
(`Skein.Lens.IsCover`) is a smooth orientation-preserving map of the unit sphere of `ℝ⁴` onto `M`
with the orbits of `(z, w) ↦ (ζ z, ζ ^ q w)` as fibres. Read on the unit sphere of `ℂ²`, it is a
projection of the sphere onto the lens space (`Manifold3.IsLensSpaceProjection`), and every
projection that preserves orientation is of this form.

## Main result

* `isCover_iff`: a map presents `M` as `L(p, q)` exactly when it preserves orientation and is a
  projection of the sphere onto the lens space.
-/

open Metric Function
open scoped Manifold ContDiff

namespace Published2.Links.LensSpace

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four
attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A smooth map of the sphere that preserves orientation is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_preserves {o : Manifold.Orientation I M}
    {π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (hπ : ContMDiff (𝓡 3) I ∞ π)
    (ho : (Manifold.sphereOrientation 3).Preserves o π) : IsLocalDiffeomorph (𝓡 3) I ∞ π := by
  intro x
  obtain ⟨A, hA, -⟩ := ho x
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  have : FiniteDimensional ℝ E := A.finiteDimensional
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint' x) (Filter.Eventually.of_forall hπ)
    (funext hA ▸ A.bijective)

/-- **The two forms of the projection.** A map `π` of the unit sphere of `ℝ⁴` presents the oriented
three-manifold `M` as the lens space `L(p, q)` exactly when it preserves orientation and, read on
the unit sphere of `ℂ²`, is the projection of the sphere onto the lens space. -/
theorem isCover_iff {p : ℕ} {q : ℤ} {o : Manifold.Orientation I M}
    {π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} :
    Skein.Lens.IsCover p q o π ↔
      Manifold3.IsLensSpaceProjection I p q (π ∘ Manifold3.complexSphereHomeomorph) ∧
        (Manifold.sphereOrientation 3).Preserves o π := by
  constructor
  · intro h
    refine ⟨⟨fun x => (Skein.Lens.complexSphereDiffeomorph.isLocalDiffeomorph x).comp I M
      (isLocalDiffeomorph_of_preserves h.contMDiff h.preserves _),
      h.surjective.comp Manifold3.complexSphereHomeomorph.surjective, fun x y => ?_⟩, h.preserves⟩
    rw [comp_apply, comp_apply, h.eq_iff]
    simp only [Skein.Lens.fstC_complexSphereHomeomorph, Skein.Lens.sndC_complexSphereHomeomorph]
    exact (Manifold3.LensSpace.mk_eq_mk_iff p q x y).symm
  · rintro ⟨h, ho⟩
    have e : π = (π ∘ Manifold3.complexSphereHomeomorph) ∘ Manifold3.complexSphereHomeomorph.symm :=
      funext fun x => congrArg π (Manifold3.complexSphereHomeomorph.apply_symm_apply x).symm
    refine ⟨?_, ?_, ho, fun x y => ?_⟩
    · rw [e]
      exact h.1.contMDiff.comp Skein.Lens.contMDiff_complexSphereHomeomorph_symm
    · exact Surjective.of_comp h.2.1
    · obtain ⟨x, rfl⟩ := Manifold3.complexSphereHomeomorph.surjective x
      obtain ⟨y, rfl⟩ := Manifold3.complexSphereHomeomorph.surjective y
      simp only [Skein.Lens.fstC_complexSphereHomeomorph, Skein.Lens.sndC_complexSphereHomeomorph]
      exact h.eq_iff_exists_zpow x y

end Published2.Links.LensSpace
