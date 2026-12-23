/-
Interior points of a domain of full dimension.
-/
import Canon.Lemmas.Manifold.DomainChart
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Interior points of a domain of full dimension

A domain `K` of a vector space `V` which has smooth coordinates in a vector space of the dimension
of `V` has the interior of the set `K` as its interior.

## Main results

* `Published2.DomainInterior.isInteriorPoint_iff_mem_interior`: a point of the manifold `K` is an
  interior point exactly when it is one of the subset `K` of `V`.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace Published2.DomainInterior

open Manifold DomainChart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {I : ModelWithCorners ℝ E H} {K : Set V}

/-- Two maps between vector spaces of the same dimension that are differentiable, and of which one
is a left inverse of the other near a point, send neighbourhoods of the point to neighbourhoods. -/
theorem image_mem_nhds_of_eventually_leftInverse {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] (hFG : finrank ℝ F = finrank ℝ G) {f : F → G} {g : G → F} {x : F}
    (hf : ContDiffAt ℝ ∞ f x) (hg : DifferentiableAt ℝ g (f x)) (hgf : ∀ᶠ y in 𝓝 x, g (f y) = y)
    {U : Set F} (hU : U ∈ 𝓝 x) : f '' U ∈ 𝓝 (f x) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have : CompleteSpace G := FiniteDimensional.complete ℝ G
  have hs : HasStrictFDerivAt f (fderiv ℝ f x) x := hf.hasStrictFDerivAt (by simp)
  have hcomp : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ F := by
    have h1 : HasFDerivAt (g ∘ f) ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x :=
      hg.hasFDerivAt.comp x hs.hasFDerivAt
    exact h1.unique ((hasFDerivAt_id x).congr_of_eventuallyEq hgf)
  have hinj : Function.Injective (fderiv ℝ f x).toLinearMap := fun v w h => by
    have h1 := congrArg (fderiv ℝ g (f x)) h
    have h2 := fun v => DFunLike.congr_fun hcomp v
    exact (h2 v).symm.trans (h1.trans (h2 w))
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hFG).1 hinj
  rw [← hs.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hsurj)]
  exact image_mem_map hU

variable (h : ∀ x : K, ∃ c : DomainChart I K, (x : V) ∈ c.source)

/-- A point of a domain `K` of full dimension is an interior point of the manifold `K` exactly when
it is an interior point of the subset `K` of the vector space. -/
theorem isInteriorPoint_iff_mem_interior (hE : finrank ℝ E = finrank ℝ V) (x : K) :
    letI := chartedSpace h
    I.IsInteriorPoint x ↔ (x : V) ∈ interior K := by
  let _ := chartedSpace h
  obtain ⟨c, hx⟩ := h x
  have hcx := c.coord_mem x ⟨x.2, hx⟩
  rw [isInteriorPoint_iff h c x hx]
  have hcoord : ContDiffAt ℝ ∞ c.coord x :=
    c.contDiffOn_coord.contDiffAt (c.isOpen_source.mem_nhds hx)
  have hparam : ContDiffAt ℝ ∞ c.param (c.coord x) :=
    c.contDiffOn_param.contDiffAt (c.isOpen_domain.mem_nhds hcx.1)
  constructor
  · intro hi
    have hU : interior (range I) ∩ c.domain ∈ 𝓝 (c.coord x) :=
      inter_mem (isOpen_interior.mem_nhds hi) (c.isOpen_domain.mem_nhds hcx.1)
    have h1 := image_mem_nhds_of_eventually_leftInverse hE hparam
      (g := c.coord) (by rw [c.param_coord x ⟨x.2, hx⟩]; exact hcoord.differentiableAt (by simp))
      (by filter_upwards [hU] with z hz using c.coord_param z ⟨hz.2, interior_subset hz.1⟩) hU
    rw [c.param_coord x ⟨x.2, hx⟩] at h1
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset h1 ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact (c.param_mem z ⟨hz.2, interior_subset hz.1⟩).1
  · intro hi
    have hU : interior K ∩ c.source ∈ 𝓝 (x : V) :=
      inter_mem (isOpen_interior.mem_nhds hi) (c.isOpen_source.mem_nhds hx)
    have h1 := image_mem_nhds_of_eventually_leftInverse hE.symm hcoord
      (hparam.differentiableAt (by simp))
      (by filter_upwards [hU] with y hy using c.param_coord y ⟨interior_subset hy.1, hy.2⟩) hU
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset h1 ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact (c.coord_mem y ⟨interior_subset hy.1, hy.2⟩).2

end Published2.DomainInterior
