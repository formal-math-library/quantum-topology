import Canon.Lemmas.Manifold.EtaleAtlas
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternDevelop
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternPointFamily
import Canon.Published2.FramedConfiguration

/-!
# Families of framed points on the surface of a gluing pattern

The surface of a gluing pattern is immersed in the plane by its developing map, and the proofs give
the framing of a point by a non-zero complex number, the vector read in the developed coordinate.
With the smooth structure in which the developing map is a local diffeomorphism, these families form
the official configuration space of framed points of the surface.

## Main definitions

* `Published2.Links.FactorizationHomology.tangentHomeomorph`: the tangent bundle of a manifold that
  is étale over its model space is a product.
* `Published2.Links.FactorizationHomology.pointFamilyHomeomorph`: the families of the proofs are the
  official configurations of framed points.
-/

open Filter
open scoped Manifold

noncomputable section

namespace Published2.Links.FactorizationHomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {D : M → H}
  [IsManifold I 1 M]

/-- The tangent bundle of a manifold whose charts are all restrictions of one map to the model space
is the product of the manifold and the model vector space: a tangent vector is given by its point
and its coordinates, which are the same in all charts. -/
def tangentHomeomorph (h : ∀ e ∈ atlas H M, ⇑e = D) : TangentBundle I M ≃ₜ M × E where
  toFun v := (v.proj, v.snd)
  invFun p := ⟨p.1, p.2⟩
  continuous_toFun := continuous_iff_continuousAt.2 fun v => by
    have hv := (FiberBundle.continuousAt_totalSpace E _).1 (continuousAt_id (x := v))
    refine hv.1.prodMk (hv.2.congr ?_)
    filter_upwards [hv.1.preimage_mem_nhds (chart_source_mem_nhds H v.proj)] with u hu
    exact Manifold.tangentCoordChange_of_atlas_eq (I := I) h hu u.snd
  continuous_invFun := continuous_iff_continuousAt.2 fun p => by
    refine (FiberBundle.continuousAt_totalSpace E _).2 ⟨continuousAt_fst, continuousAt_snd.congr ?_⟩
    filter_upwards [continuousAt_fst.preimage_mem_nhds (chart_source_mem_nhds H p.1)] with u hu
    exact (Manifold.tangentCoordChange_of_atlas_eq (I := I) h hu u.2).symm

variable {n : ℕ} (P : Canon.GluingPattern n)

/-- The charts of the surface of a gluing pattern: the restrictions of the developing map. -/
local instance surfaceCharts : ChartedSpace ℂ P.Surface :=
  P.isLocalHomeomorph_develop.etaleChartedSpace

local instance isManifold_surface : IsManifold 𝓘(ℝ, ℂ) 1 P.Surface :=
  Manifold.isManifold_of_atlas_eq (π := P.develop) (fun _ h => h) _ 1

/-- **Families of framed points.** The families `Canon.GluingPattern.PointFamily` of framed points
on the surface of a gluing pattern form the official ordered configuration space of framed points of
this surface. The surface has the smooth structure in which the developing map is a local
diffeomorphism, and a framing is a tangent vector read in the developed coordinate. -/
def pointFamilyHomeomorph (r : ℕ) :
    P.PointFamily r ≃ₜ FramedConfiguration.space 𝓘(ℝ, ℂ) P.Surface (Fin r) :=
  (Homeomorph.piCongrRight fun _ =>
    (tangentHomeomorph (I := 𝓘(ℝ, ℂ)) (M := P.Surface) (D := P.develop) fun _ h => h).symm).subtype
      fun _ => Iff.rfl

end Published2.Links.FactorizationHomology
