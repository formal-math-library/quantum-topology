/-
The relative framed links that respect directions of the framed points, in a bundle of intervals.
-/
import Canon.Lemmas.FurtherNotions.LinkDirections.Value
import Canon.Lemmas.FurtherNotions.TransverseEnds.ModuleMap
import Canon.Lemmas.FurtherNotions.TransverseEnds.Regions
import Canon.Lemmas.FurtherNotions.TransverseEnds.Signs
import Canon.Lemmas.Skein.Relative.StandardBasis

/-!
# The skein module of the links that respect directions

The relative skein module has the classes of all relative framed links, whose rectangles run through
the framed points in either direction.  The skein module of the bands which respect given directions
maps to it.  In a bundle of intervals over a surface with boundary this map is injective: there is
no further relation between the classes of the links which respect the directions, because the
modules for all directions embed jointly in the module of link diagrams.

## Main results

* `FurtherNotions.LinkDirections.exists_linearMap_of_isFramedPoints`: the skein module of directed bands
  maps to the relative skein module.
* `FurtherNotions.LinkDirections.EmbedJointly.injective`: the map is injective if the modules for all
  directions embed jointly.
* `FurtherNotions.LinkDirections.exists_injective`: the map is injective in a bundle of intervals.
* `FurtherNotions.LinkDirections.free_and_basis`: the module of directed bands is free, with a basis of
  framings of relative multicurves.
-/

open scoped Manifold ContDiff
open Set Skein

universe u

namespace FurtherNotions.LinkDirections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {o : Manifold.Orientation I W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- **The transverse links span the skein module of directed bands**, in a region which can be
pushed inwards near its framed points. -/
theorem span_isDirectedRelLink_eq_top [FiniteDimensional ℝ E] {N K : Set W}
    (hN : TransverseEnds.IsPushable I N K) (hξ : IsFramedPoints I N ξ)
    (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ K) (o : Manifold.Orientation I W) (R : Type*)
    [CommRing R] (A : Rˣ) :
    Submodule.span R
      (Directed.RelSkeinModule.mk o N ξ R A '' {L | IsDirectedRelLink I N ξ L}) = ⊤ := by
  rw [eq_top_iff, ← Directed.RelSkeinModule.span_mk_eq_top]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨n, m, b, a, h, rfl⟩, rfl⟩
  have e : (fun i t => ξ i ((1 : Fin k → ℝ) i * t)) = ξ := by simp
  obtain ⟨Q, hQ⟩ := hN.exists_makesTransverse (B := ∅) (δ := 1) hξ hK (by simp) (ι := Unit)
    (fun _ => ⟨n, m, b, a⟩) (fun _ => by rwa [e]) isClosed_empty (fun _ _ _ => notMem_empty _)
    (fun _ => sdiff_empty)
  have h1 := (hQ ()).relBandIsotopic
  have h2 := (hQ ()).isRelLinkParam
  rw [e] at h1 h2
  rw [Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic _ _ _ _ _ h1]
  exact Submodule.subset_span
    ⟨_, ⟨(hQ ()).isRelLink (by simp), n, m, b, _, h2, (hQ ()).image_eq⟩, rfl⟩

/-- **The module of directed bands in the relative skein module of a manifold.**  For framed points
on the boundary of a manifold there is a linear map from the skein module of directed bands to the
relative skein module which keeps the classes of the transverse links. -/
theorem exists_linearMap_of_isFramedPoints [FiniteDimensional ℝ E] (hξ : IsFramedPoints I univ ξ)
    (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) :
    (∃ T : Directed.RelSkeinModule o univ ξ R A →ₗ[R] RelSkeinModule o univ ξ R A,
      ∀ L, IsDirectedRelLink I univ ξ L →
        T (Directed.RelSkeinModule.mk o univ ξ R A L) = RelSkeinModule.mk o univ ξ R A L) ∧
      Submodule.span R
        (Directed.RelSkeinModule.mk o univ ξ R A '' {L | IsDirectedRelLink I univ ξ L}) = ⊤ := by
  have hcomp : IsCompact (⋃ i, ξ i '' Icc (-1) 1) :=
    isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (hξ.1 i).continuousOn
  have hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ ⋃ i, ξ i '' Icc (-1) 1 := fun i t ht =>
    mem_iUnion.2 ⟨i, t, ht, rfl⟩
  have key : ∀ ζ : Fin k → ℝ → W, ζ = ξ →
      (∃ T : Directed.RelSkeinModule o univ ζ R A →ₗ[R] RelSkeinModule o univ ξ R A,
        ∀ L, Directed.IsRelLink I univ ζ L → IsRelLink I univ ξ L →
          T (Directed.RelSkeinModule.mk o univ ζ R A L) = RelSkeinModule.mk o univ ξ R A L) →
      ∃ T : Directed.RelSkeinModule o univ ξ R A →ₗ[R] RelSkeinModule o univ ξ R A,
        ∀ L, IsDirectedRelLink I univ ξ L →
          T (Directed.RelSkeinModule.mk o univ ξ R A L) = RelSkeinModule.mk o univ ξ R A L := by
    rintro ζ rfl ⟨T, hT⟩
    exact ⟨T, fun L hL => hT L hL.2 hL.1⟩
  exact ⟨key (fun i t => ξ i ((1 : Fin k → ℝ) i * t)) (by simp)
    ((TransverseEnds.isPushable_univ hcomp).exists_linearMap hξ hK (by simp) o R A),
    span_isDirectedRelLink_eq_top (TransverseEnds.isPushable_univ hcomp) hξ hK o R A⟩

/-- **The links that respect the directions.**  If the relative skein modules for all directions of
the framed points embed jointly in some module, then a linear map from the module of directed bands
to the relative skein module which keeps the classes of the relative framed links is injective. -/
theorem EmbedJointly.injective {V : Type*} [AddCommGroup V] [Module R V]
    (h : EmbedJointly I o ξ R A V) (hξ : IsFramedPoints I univ ξ)
    {T : Directed.RelSkeinModule o univ ξ R A →ₗ[R] RelSkeinModule o univ ξ R A}
    (hT : ∀ L, IsDirectedRelLink I univ ξ L →
      T (Directed.RelSkeinModule.mk o univ ξ R A L) = RelSkeinModule.mk o univ ξ R A L)
    (hspan : Submodule.span R
      (Directed.RelSkeinModule.mk o univ ξ R A '' {L | IsDirectedRelLink I univ ξ L}) = ⊤) :
    Function.Injective T := by
  obtain ⟨Φ, hinj, hcom⟩ := h
  obtain ⟨G, hG⟩ := RelSkeinModule.exists_linearMap_of_signs hξ Φ
    fun δ δ' hδ hδ' L _ hL hL' => hcom δ δ' hδ hδ' L hL hL'
  have key : ∀ ζ : Fin k → ℝ → W, ζ = ξ → ∀ f : Directed.RelSkeinModule o univ ζ R A →ₗ[R] V,
      Function.Injective f → (∀ L, IsRelLink I univ ξ L → Directed.IsRelLink I univ ζ L →
        G (RelSkeinModule.mk o univ ξ R A L) = f (Directed.RelSkeinModule.mk o univ ζ R A L)) →
      Function.Injective T := by
    rintro ζ rfl f hf hfG
    have e : G ∘ₗ T = f := LinearMap.ext_on hspan <| by
      rintro _ ⟨L, hL, rfl⟩
      rw [LinearMap.comp_apply, hT L hL]
      exact hfG L hL.1 hL.2
    refine Function.Injective.of_comp (f := G) ?_
    rw [← LinearMap.coe_comp, e]
    exact hf
  exact key (fun i t => ξ i ((1 : Fin k → ℝ) i * t)) (by simp) (Φ 1) (hinj 1 (by simp))
    fun L hL hL' => hG 1 (by simp) L hL hL'

variable {F : Type u} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {p : W → F} {s : F → W}

/-- **The skein module of directed bands in a bundle of intervals.**  Let `W` be an oriented bundle
of intervals with zero section `s` over a surface `F` every component of which meets the boundary.
For all framed points on the boundary of `W` the skein module of the bands which respect their
directions is free.  If the centres of the framed points lie on the zero section over the boundary
of `F`, the classes of any framings of the copies in the zero section of one smooth relative
multicurve in each isotopy class form a basis. -/
theorem free_and_basis (hI : Module.finrank ℝ E = 3) (o : Manifold.Orientation I W)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hF : ∀ x : F, ∃ y ∈ connectedComponent x, y ∈ (𝓡∂ 2).boundary F) (R : Type*) [CommRing R]
    (A : Rˣ) (hξ : IsFramedPoints I univ ξ) :
    Module.Free R (Directed.RelSkeinModule o univ ξ R A) ∧
      ((∀ i, ξ i 0 ∈ s '' (𝓡∂ 2).boundary F) →
        ∀ L : Surface.SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ i 0} → Set W,
          (∀ c, ∃ C ∈ c, Directed.IsRelFramingOf I univ ξ (L c) (s '' C)) →
          LinearIndependent R (fun c => Directed.RelSkeinModule.mk o univ ξ R A (L c)) ∧
          Submodule.span R (range fun c => Directed.RelSkeinModule.mk o univ ξ R A (L c)) = ⊤) := by
  refine free_and_basis_of_isStandardEnds hI o hps hF R A
    (fun ξ χ hξ hst hcol ι cls L hinj hL hsurj => ?_) hξ
  obtain ⟨Φ, hΦ⟩ := RelFibred.exists_linearMap_relShadow hI hps hξ hst hcol o R A
  obtain ⟨Q, hQ, hU, hspan⟩ := RelFibred.exists_framings_span_eq_top hI o hps R A hξ hst hcol
  exact RelFibred.linearIndependent_and_span_of_linearMap Φ hΦ hQ hU hspan cls L hinj hL hsurj

/-- **The links that respect the directions, in a bundle of intervals.**  Let `W` be an oriented
bundle of intervals over a surface every component of which meets the boundary.  For all framed
points on the boundary of `W` the skein module of the bands which respect their directions embeds in
the relative skein module. -/
theorem exists_injective (hI : Module.finrank ℝ E = 3) (o : Manifold.Orientation I W)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hF : ∀ x : F, ∃ y ∈ connectedComponent x, y ∈ (𝓡∂ 2).boundary F) (R : Type*) [CommRing R]
    (A : Rˣ) (hξ : IsFramedPoints I univ ξ) :
    ∃ T : Directed.RelSkeinModule o univ ξ R A →ₗ[R] RelSkeinModule o univ ξ R A,
      Function.Injective T ∧ ∀ L, IsDirectedRelLink I univ ξ L →
        T (Directed.RelSkeinModule.mk o univ ξ R A L) = RelSkeinModule.mk o univ ξ R A L := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hI
  obtain ⟨⟨T, hT⟩, hspan⟩ := exists_linearMap_of_isFramedPoints hξ o R A
  obtain ⟨Bd, hJ⟩ := exists_embedJointly hI o hps hF R A hξ
  exact ⟨T, hJ.injective hξ hT hspan, hT⟩

end FurtherNotions.LinkDirections
