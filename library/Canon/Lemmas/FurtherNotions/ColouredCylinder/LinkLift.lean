/-
Framed links inside the image of an embedded open set.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.FramedLinkOpens

/-!
# Framed links inside the image of an embedded open set

* `FurtherNotions.ColouredCylinder.exists_image_eq`: a framed link inside the image of an open set,
  on which a map is an injective local diffeomorphism, is the image of a framed link.
-/

open scoped Manifold ContDiff Topology
open Function Set

noncomputable section

namespace FurtherNotions.ColouredCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- **Lifting framed links.**  Where a map is an injective local diffeomorphism on an open set
`O`, a framed link inside the image of `O` is the image of a framed link inside `O`. -/
theorem exists_image_eq {f : M → N} {O : Set M} (hO : IsOpen O)
    (hf : ∀ x ∈ O, IsLocalDiffeomorphAt I J ∞ f x) (hinj : InjOn f O) (L : Skein.FramedLink J N)
    (hL : (L : Set N) ⊆ f '' O) :
    ∃ K : Skein.FramedLink I M, (K : Set M) ⊆ O ∧ f '' (K : Set M) = L := by
  have := L.isManifold
  have hopen : IsOpen (f '' O) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    have hfO : IsLocalDiffeomorphOn I J ∞ f O := fun y => hf y y.2
    rw [← hfO.isLocalHomeomorphOn.map_nhds_eq hx]
    exact Filter.image_mem_map (hO.mem_nhds hx)
  let U : TopologicalSpace.Opens N := ⟨f '' O, hopen⟩
  obtain ⟨K, hK⟩ := L.exists_opens (U := U) hL
  choose g hgO hg using fun y : U => y.2
  have hgl : IsLocalDiffeomorph J I ∞ g := fun y => by
    have hx := hf _ (hgO y)
    have h1 : IsLocalDiffeomorphAt J I ∞ hx.localInverse (y : N) := by
      have h := hx.localInverse_isLocalDiffeomorphAt
      rwa [hg y] at h
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((Manifold.isLocalDiffeomorph_subtype_val U y).comp _ _ h1) ?_
    have h2 : ∀ᶠ z in 𝓝 (y : N), z ∈ hx.localInverse.source := by
      have h := hx.localInverse_open_source.mem_nhds hx.localInverse_mem_source
      rwa [hg y] at h
    have h3 : ∀ᶠ z in 𝓝 (y : N), hx.localInverse z ∈ O := by
      refine h1.contMDiffAt.continuousAt.preimage_mem_nhds (hO.mem_nhds ?_)
      have h := hx.localInverse_left_inv hx.localInverse_mem_target
      rw [hg y] at h
      exact (h : hx.localInverse (y : N) = g y).symm ▸ hgO y
    filter_upwards [continuous_subtype_val.continuousAt.eventually (h2.and h3)] with z hz
    exact hinj hz.2 (hgO z) ((hx.localInverse_right_inv hz.1).trans (hg z).symm)
  have hgi : Injective g := fun y z h =>
    Subtype.ext ((hg y).symm.trans ((congrArg f h).trans (hg z)))
  obtain ⟨n, b, hb, hgb⟩ := K.exists_bands_image hgl.contMDiff hgi.injOn
    (fun y _ => ((hgl y).mfderivToContinuousLinearEquiv (by simp)).injective)
    (fun y hy => by
      obtain ⟨m, c, hc, hKc⟩ := K.exists_bands
      obtain ⟨i, s, t, ht, rfl⟩ : y ∈ Skein.bandSet c := hKc ▸ hy
      exact ((hgl _).isInteriorPoint_iff (by simp)).1 (hc.2.2.2.2 i s t ht))
  refine ⟨⟨g '' (K : Set U), n, b, hb, hgb⟩, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact hgO y
  · show f '' (g '' (K : Set U)) = L
    rw [← hK, image_image]
    exact image_congr fun y _ => hg y

end FurtherNotions.ColouredCylinder
