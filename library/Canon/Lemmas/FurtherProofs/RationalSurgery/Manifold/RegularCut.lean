/-
Pieces of a manifold with boundary cut out along regular levels in the interior.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Cutting a manifold with boundary along regular levels

A subset `K` of a manifold `M` with boundary which, near each of its points, is either everything
or the set where a smooth function is nonnegative, with nonzero differential at its zero and the
point in the interior of `M`, is again a manifold with boundary.  Its boundary consists of the
boundary points of `M` in it and of the points of which it is no neighbourhood.  This is the
analogue of `Manifold.SubdomainChart` for an ambient manifold with boundary.

## Main definitions

* `Manifold.PieceChart I J K`: a parametrisation of an open piece of `K`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open FurtherProofs.RationalSurgery

section PieceChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- A parametrisation of the piece `K ∩ source` of the subset `K` of a manifold by the part of
the open set `domain` in the range of the model `I`, smooth up to the edge, with a smooth
retraction. -/
structure PieceChart (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (K : Set M) where
  /-- The open subset of the manifold in which `K` is parametrised. -/
  source : Set M
  /-- The open set of parameters. -/
  domain : Set E
  /-- The retraction onto the parameters. -/
  coord : M → E
  /-- The parametrisation. -/
  param : E → M
  isOpen_source : IsOpen source
  isOpen_domain : IsOpen domain
  contMDiffOn_coord : ContMDiffOn J 𝓘(ℝ, E) ∞ coord source
  contMDiffOn_param : ContMDiffOn 𝓘(ℝ, E) J ∞ param (domain ∩ range I)
  coord_mem : ∀ x ∈ K ∩ source, coord x ∈ domain ∩ range I
  param_mem : ∀ z ∈ domain ∩ range I, param z ∈ K ∩ source
  param_coord : ∀ x ∈ K ∩ source, param (coord x) = x
  coord_param : ∀ z ∈ domain ∩ range I, coord (param z) = z

namespace PieceChart

variable {I : ModelWithCorners ℝ E H} {K : Set M}

open Classical in
/-- The chart of `K` given by a parametrisation, with a point of `K` as default value. -/
def chart (c : PieceChart I J K) (p : K) : OpenPartialHomeomorph K H where
  toFun x := I.symm (c.coord x)
  invFun y :=
    if h : I y ∈ c.domain then ⟨c.param (I y), (c.param_mem _ ⟨h, mem_range_self y⟩).1⟩ else p
  source := {x | (x : M) ∈ c.source}
  target := {y | I y ∈ c.domain}
  map_source' x hx := by
    show I (I.symm (c.coord x)) ∈ c.domain
    rw [I.right_inv (c.coord_mem x ⟨x.2, hx⟩).2]
    exact (c.coord_mem x ⟨x.2, hx⟩).1
  map_target' y hy := by
    simp only [mem_ofPred_eq] at hy ⊢
    rw [dif_pos hy]
    exact (c.param_mem _ ⟨hy, mem_range_self y⟩).2
  left_inv' x hx := by
    have h := c.coord_mem x ⟨x.2, hx⟩
    have hI : I (I.symm (c.coord x)) = c.coord x := I.right_inv h.2
    rw [dif_pos (hI.symm ▸ h.1 : I (I.symm (c.coord x)) ∈ c.domain)]
    exact Subtype.ext ((congrArg c.param hI).trans (c.param_coord x ⟨x.2, hx⟩))
  right_inv' y hy := by
    simp only [mem_ofPred_eq] at hy
    rw [dif_pos hy]
    show I.symm (c.coord (c.param (I y))) = y
    rw [c.coord_param _ ⟨hy, mem_range_self y⟩, I.left_inv]
  open_source := c.isOpen_source.preimage continuous_subtype_val
  open_target := c.isOpen_domain.preimage I.continuous
  continuousOn_toFun := I.continuous_symm.comp_continuousOn
    (c.contMDiffOn_coord.continuousOn.comp continuous_subtype_val.continuousOn fun _ hx => hx)
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine (c.contMDiffOn_param.continuousOn.comp I.continuous.continuousOn
      fun y hy => ⟨hy, mem_range_self y⟩).congr fun y hy => ?_
    simp only [Function.comp_apply]
    rw [dif_pos (show I y ∈ c.domain from hy)]

/-- On its domain the chart is the retraction. -/
theorem chart_apply (c : PieceChart I J K) (p : K) {x : K} (hx : (x : M) ∈ c.source) :
    I (c.chart p x) = c.coord x :=
  I.right_inv (c.coord_mem x ⟨x.2, hx⟩).2

/-- The inverse of the chart is the parametrisation. -/
theorem chart_symm_val (c : PieceChart I J K) (p : K) {z : E} (hz : z ∈ c.domain ∩ range I) :
    ((c.chart p).symm (I.symm z) : M) = c.param z := by
  have h : I (I.symm z) ∈ c.domain := by rw [I.right_inv hz.2]; exact hz.1
  simpa [chart, h] using congrArg c.param (I.right_inv hz.2)

variable (h : ∀ x : K, ∃ c : PieceChart I J K, (x : M) ∈ c.source)

/-- The atlas on `K` of the charts given by parametrisations. -/
@[reducible]
def chartedSpace : ChartedSpace H K where
  atlas := {e | ∃ (c : PieceChart I J K) (p : K), e = c.chart p}
  chartAt x := (h x).choose.chart x
  mem_chart_source x := (h x).choose_spec
  chart_mem_atlas x := ⟨(h x).choose, x, rfl⟩

/-- The atlas given by parametrisations is smooth. -/
theorem isManifold :
    letI := chartedSpace h
    IsManifold I ∞ K := by
  let _ := chartedSpace h
  refine isManifold_of_contDiffOn I ∞ K ?_
  rintro e e' ⟨c, p, rfl⟩ ⟨c', p', rfl⟩
  have key : ∀ z ∈ I.symm ⁻¹' ((c.chart p).symm.trans (c'.chart p')).source ∩ range I,
      (z ∈ c.domain ∩ range I) ∧ c.param z ∈ c'.source := by
    rintro z ⟨⟨hz1, hz2⟩, hzr⟩
    have h1 : z ∈ c.domain ∩ range I := by
      have : I (I.symm z) ∈ c.domain := hz1
      rw [I.right_inv hzr] at this
      exact ⟨this, hzr⟩
    refine ⟨h1, ?_⟩
    have : ((c.chart p).symm (I.symm z) : M) ∈ c'.source := hz2
    rwa [c.chart_symm_val p h1] at this
  have hs : ContDiffOn ℝ ∞ (c'.coord ∘ c.param)
      ((c.domain ∩ range I) ∩ c.param ⁻¹' c'.source) :=
    contMDiffOn_iff_contDiffOn.1
      (c'.contMDiffOn_coord.comp (c.contMDiffOn_param.mono inter_subset_left) fun _ hz => hz.2)
  refine (hs.mono fun z hz => ⟨(key z hz).1, (key z hz).2⟩).congr fun z hz => ?_
  obtain ⟨h1, h2⟩ := key z hz
  have hx : (((c.chart p).symm (I.symm z) : K) : M) ∈ c'.source := by
    rwa [c.chart_symm_val p h1]
  show I (c'.chart p' ((c.chart p).symm (I.symm z))) = c'.coord (c.param z)
  rw [c'.chart_apply p' hx, c.chart_symm_val p h1]

/-- The inclusion of `K` is smooth. -/
theorem contMDiff_val :
    letI := chartedSpace h
    ContMDiff I J ∞ (Subtype.val : K → M) := by
  let _ := chartedSpace h
  have : IsManifold I ∞ K := isManifold h
  intro x
  set c := (h x).choose
  have hxs : (x : M) ∈ c.source := (h x).choose_spec
  have hx : c.coord x ∈ c.domain ∩ range I := c.coord_mem x ⟨x.2, hxs⟩
  have he : ∀ y : K, (y : M) ∈ c.source → extChartAt I x y = c.coord y :=
    fun y hy => c.chart_apply x hy
  have hsrc : ∀ᶠ y : K in 𝓝 x, (y : M) ∈ c.source :=
    continuous_subtype_val.continuousAt.eventually (c.isOpen_source.mem_nhds hxs)
  have h2 : ContMDiffWithinAt 𝓘(ℝ, E) J ∞ c.param (c.domain ∩ range I) (extChartAt I x x) := by
    rw [he x hxs]
    exact c.contMDiffOn_param _ hx
  have h3 : ContMDiffWithinAt I J ∞ (c.param ∘ extChartAt I x) {y : K | (y : M) ∈ c.source} x :=
    h2.comp x (contMDiffAt_extChartAt (I := I) (n := ∞) (x := x)).contMDiffWithinAt fun y hy => by
      show extChartAt I x y ∈ _
      rw [he y hy]
      exact c.coord_mem y ⟨y.2, hy⟩
  refine (h3.contMDiffAt hsrc).congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with y hy
  rw [Function.comp_apply, he y hy, c.param_coord y ⟨y.2, hy⟩]

/-- A map into `K` is smooth within a set as soon as it is so as a map into the manifold. -/
theorem contMDiffWithinAt_of_comp_val {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {J' : ModelWithCorners ℝ E'' H''} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H'' X] {f : X → K} {s : Set X} {x : X}
    (hf : ContMDiffWithinAt J' J ∞ ((Subtype.val : K → M) ∘ f) s x) :
    letI := chartedSpace h
    ContMDiffWithinAt J' I ∞ f s x := by
  let _ := chartedSpace h
  rw [contMDiffWithinAt_iff_target]
  refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 hf.continuousWithinAt, ?_⟩
  set c := (h (f x)).choose
  have hxs : (f x : M) ∈ c.source := (h (f x)).choose_spec
  have h2 : ContMDiffAt J 𝓘(ℝ, E) ∞ c.coord (f x : M) :=
    c.contMDiffOn_coord.contMDiffAt (c.isOpen_source.mem_nhds hxs)
  refine (h2.comp_contMDiffWithinAt x hf).congr_of_eventuallyEq ?_ (c.chart_apply (f x) hxs)
  filter_upwards [hf.continuousWithinAt.eventually (c.isOpen_source.mem_nhds hxs)] with y hy
  exact c.chart_apply (f x) hy

/-- The differential of the inclusion is injective. -/
theorem injective_mfderiv_val (x : K) :
    letI := chartedSpace h
    Function.Injective (mfderiv I J (Subtype.val : K → M) x) := by
  let _ := chartedSpace h
  have : IsManifold I ∞ K := isManifold h
  have : IsManifold I 1 K := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  set c := (h x).choose
  have hxs : (x : M) ∈ c.source := (h x).choose_spec
  have hval : MDifferentiableAt I J (Subtype.val : K → M) x :=
    (contMDiff_val h x).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt J 𝓘(ℝ, E) c.coord (x : M) :=
    (c.contMDiffOn_coord.contMDiffAt (c.isOpen_source.mem_nhds hxs)).mdifferentiableAt (by simp)
  have heq : (extChartAt I x : K → E) =ᶠ[𝓝 x] c.coord ∘ (Subtype.val : K → M) := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (c.isOpen_source.mem_nhds hxs)] with y hy
    exact c.chart_apply x hy
  obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source x)
  have hcomp : mfderiv I 𝓘(ℝ, E) (extChartAt I x) x =
      (mfderiv J 𝓘(ℝ, E) c.coord (x : M)).comp
        (mfderiv I J (Subtype.val : K → M) x) := by
    rw [heq.mfderiv_eq, mfderiv_comp x hG hval]
  intro v w hvw
  apply A.injective
  have h3 : ∀ u, A u = mfderiv I 𝓘(ℝ, E) (extChartAt I x) x u := fun u => by rw [← hA]; rfl
  rw [h3, h3, hcomp]
  exact congrArg (mfderiv J 𝓘(ℝ, E) c.coord (x : M)) hvw

/-- A point is interior exactly when a parametrisation puts it in the interior of the range of
the model. -/
theorem isInteriorPoint_iff (c : PieceChart I J K) (x : K) (hx : (x : M) ∈ c.source) :
    letI := chartedSpace h
    I.IsInteriorPoint x ↔ c.coord x ∈ interior (range I) := by
  let _ := chartedSpace h
  have : IsManifold I ∞ K := isManifold h
  have : IsManifold I 1 K := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  rw [I.isInteriorPoint_iff_of_mem_atlas one_ne_zero (e := c.chart x)
    (show c.chart x ∈ {e | ∃ (c : PieceChart I J K) (p : K), e = c.chart p} from ⟨c, x, rfl⟩) hx,
    OpenPartialHomeomorph.extend_target, interior_inter]
  have he : (c.chart x).extend I x = c.coord x := c.chart_apply x hx
  rw [he]
  refine ⟨And.right, fun hi => ⟨?_, hi⟩⟩
  rw [((c.chart x).open_target.preimage I.continuous_symm).interior_eq, mem_preimage]
  have hc := c.coord_mem x ⟨x.2, hx⟩
  show I (I.symm (c.coord x)) ∈ c.domain
  rw [I.right_inv hc.2]
  exact hc.1

end PieceChart

end PieceChart

end FurtherProofs.RationalSurgery.Manifold

end
