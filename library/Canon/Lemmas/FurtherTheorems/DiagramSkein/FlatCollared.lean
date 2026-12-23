/-
Flat bands with collared ends span the relative skein module of a bundle of intervals.
-/
import Canon.Lemmas.MixedLemmas.Skein.LevelSkein
import Canon.Lemmas.MixedLemmas.Skein.SectionFraming

/-!
# Flat bands with collared ends

Let framed points be in standard position with respect to half-plane charts of an oriented surface
`F` and the zero section of a bundle of intervals over `F`.  The framed links inside the zero
section whose bands are embedded in the surface and near their ends are the collars of the charts
(`Skein.RelFibred.IsCollared`) span the relative skein module: every isotopy class of smooth
relative multicurves has a member with such bands
(`MixedLemmas.Skein.exists_isCollared_section`).

## Main results

* `MixedLemmas.Skein.span_isCollared_section_eq_top`: these links span.
-/

open scoped Manifold ContDiff
open Set _root_.Skein _root_.Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type u} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {p : W → F} {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- **Flat bands with collared ends span.**  Over an oriented surface with framed points in standard
position, the relative skein module of a bundle of intervals is spanned by the links in the zero
section whose bands are embedded in the surface, have a smooth relative multicurve as their centre
lines, and are the collars of the charts near their ends. -/
theorem span_isCollared_section_eq_top (hI : Module.finrank ℝ E = 3)
    (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hsrc : ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source)
    {o : Manifold.Orientation (𝓡∂ 2) F}
    (hor : ∀ i, ∀ x ∈ (χ i).source, o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) (χ i) x)
    (oW : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) :
    Submodule.span R {x | ∃ (ε : ℝ) (n m : ℕ) (b : Fin n → ℝ × ℝ → F) (a : Fin m → ℝ × ℝ → F),
      Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} (relCoreSet b a) ∧
      IsRelLinkParam (𝓡∂ 2) univ (fun i t => (χ i).symm (halfPoint 0 t)) b a ∧
      IsCollared id χ ε a ∧
      x = Directed.RelSkeinModule.mk oW univ ξ R A (s '' (bandSet b ∪ arcSet a))} = ⊤ := by
  have key : ∀ c : Surface.SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ i 0}, ∃ K : Set W,
      (∃ C ∈ c, Directed.IsRelFramingOf I univ ξ K (s '' C)) ∧
      ∃ (ε : ℝ) (n m : ℕ) (b : Fin n → ℝ × ℝ → F) (a : Fin m → ℝ × ℝ → F),
        Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} (relCoreSet b a) ∧
        IsRelLinkParam (𝓡∂ 2) univ (fun i t => (χ i).symm (halfPoint 0 t)) b a ∧
        IsCollared id χ ε a ∧ K = s '' (bandSet b ∪ arcSet a) := fun c => by
    obtain ⟨C, hC, rfl⟩ := c.exists_mk_eq
    obtain ⟨ε, n, m, b, a, hiso, hp, hcol⟩ := exists_isCollared_section hE hst hor hC
    have hC' := hiso.isSmoothRelMulticurve hC
    refine ⟨_, ⟨_, ⟨hC', ?_⟩, isRelFramingOf_image_section hE.isSectioned
      (fun i t ht => (hst.apply_eq i t ht).symm) ⟨⟨n, m, b, a, hp, rfl⟩, n, m, b, a, hp, rfl, rfl⟩⟩,
      ε, n, m, b, a, hC', hp, hcol, rfl⟩
    exact ((Surface.SmoothRelMulticurveClass.mk_eq_mk_iff hC hC').2 hiso).symm
  choose K hK hflat using key
  rw [eq_top_iff, ← span_range_framings_eq_top hI hE hst hsrc oW R A hK]
  refine Submodule.span_mono (range_subset_iff.2 fun c => ?_)
  obtain ⟨ε, n, m, b, a, hC, hp, hcol, h⟩ := hflat c
  exact ⟨ε, n, m, b, a, hC, hp, hcol, congrArg _ h⟩

end MixedLemmas.Skein
