/-
The cobordism of a one-handle on the three-sphere as an oriented manifold with boundary.
-/
import Canon.Lemmas.HeegaardFloer.OneHandle.Trace.Ambient
import Canon.Surface.Torus

/-!
# The manifold of the cobordism

The domain cut out in `Canon.Lemmas.HeegaardFloer.OneHandle.Trace.Ambient` is a compact manifold
with boundary, oriented so that `chart 1` preserves orientation.

## Main definitions

* `FloerAnalysis.OneHandleTrace.Trace`: the manifold.
* `FloerAnalysis.OneHandleTrace.toTrace`: a point of the ambient manifold as a point of it, with a
  default.
* `FloerAnalysis.OneHandleTrace.traceOrientation`: the orientation.
-/

open scoped Manifold ContDiff Topology
open Metric Module Set Filter

noncomputable section

namespace FloerAnalysis.OneHandleTrace

instance : IsManifold (𝓡 (3 + 1)) ∞ Ambient := inferInstanceAs (IsManifold (𝓡 4) ∞ Ambient)

/-- The manifold of the cobordism. -/
abbrev Trace : Type := domain

/-- Every point of the domain has a flattening chart. -/
theorem exists_chart (x : domain) :
    ∃ c : Manifold.SubdomainChart 4 domain, (x : Ambient) ∈ c.toFlat.source := by
  rcases ((mem_domain_iff x.1).1 x.2).lt_or_eq with h | h
  · refine Manifold.SubdomainChart.exists_of_mem_interior ?_
    exact mem_interior.2 ⟨{p | 0 < cut p}, fun p hp => (mem_domain_iff p).2 hp.le,
      isOpen_lt continuous_const contMDiff_cut.continuous, h⟩
  · obtain ⟨c, hc, -⟩ := Manifold.exists_subdomainChart_superlevel (m := 3) contMDiff_cut
      mem_domain_iff (fun p hp => surjective_mfderiv_cut hp) h.symm
    exact ⟨c, hc⟩

instance : ChartedSpace (EuclideanHalfSpace 4) Trace :=
  Manifold.SubdomainChart.chartedSpace exists_chart

instance : IsManifold (𝓡∂ 4) ∞ Trace := Manifold.SubdomainChart.isManifold exists_chart

instance : CompactSpace Trace := by
  refine isCompact_iff_compactSpace.1 ?_
  have h : IsCompact ((univ : Set Circle) ×ˢ closedBall (0 : E3) 1) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  refine (h.image ambientDiffeo.continuous).of_isClosed_subset ?_ fun p hp =>
    ⟨ambientDiffeo.symm p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp.2⟩,
      ambientDiffeo.apply_symm_apply p⟩
  have hc : domain = {p | 0 ≤ cut p} := Set.ext mem_domain_iff
  rw [hc]
  exact isClosed_le continuous_const contMDiff_cut.continuous

instance : ChartedSpace (EuclideanHalfSpace (3 + 1)) Trace :=
  inferInstanceAs (ChartedSpace (EuclideanHalfSpace 4) Trace)

instance : IsManifold (𝓡∂ (3 + 1)) ∞ Trace := inferInstanceAs (IsManifold (𝓡∂ 4) ∞ Trace)

/-- The inclusion is smooth. -/
theorem contMDiff_val : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (Subtype.val : Trace → Ambient) :=
  Manifold.SubdomainChart.contMDiff_val exists_chart

/-- The inclusion has bijective differentials. -/
theorem bijective_mfderiv_val (x : Trace) :
    Function.Bijective (mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : Trace → Ambient) x) :=
  Manifold.SubdomainChart.bijective_mfderiv_val exists_chart x

/-- The boundary is the zero set of the cutting function. -/
theorem isBoundaryPoint_iff (x : Trace) : (𝓡∂ 4).IsBoundaryPoint x ↔ cut x = 0 := by
  rcases ((mem_domain_iff x.1).1 x.2).lt_or_eq with h | h
  · refine iff_of_false (fun hb => ?_) h.ne'
    refine ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).1
      (Manifold.SubdomainChart.isInteriorPoint_of_mem_interior exists_chart ?_) hb
    exact mem_interior.2 ⟨{p | 0 < cut p}, fun p hp => (mem_domain_iff p).2 hp.le,
      isOpen_lt continuous_const contMDiff_cut.continuous, h⟩
  · obtain ⟨c, hcx, hc0⟩ := Manifold.exists_subdomainChart_superlevel (m := 3) contMDiff_cut
      mem_domain_iff (fun p hp => surjective_mfderiv_cut hp) h.symm
    rw [Manifold.SubdomainChart.isBoundaryPoint_iff exists_chart c x hcx, hc0 _ hcx]

/-- The centre of the second chart lies in the domain. -/
theorem chart_neg_zero_mem : chart neg 0 ∈ domain := by
  refine ⟨?_, by simp⟩
  norm_num [outerFun, circleVec, neg]

open Classical in
/-- A point of the ambient manifold as a point of the trace, with a default value off the
domain. -/
def toTrace (p : Ambient) : Trace := if h : p ∈ domain then ⟨p, h⟩ else ⟨_, chart_neg_zero_mem⟩

/-- On the domain the point is the given one. -/
theorem val_toTrace {p : Ambient} (h : p ∈ domain) : (toTrace p : Ambient) = p := by
  rw [toTrace, dif_pos h]

section Maps

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
  {f : X → Ambient} {s : Set X} {x : X}

/-- A map into the domain is smooth as a map into the trace. -/
theorem contMDiffWithinAt_toTrace (hs : ∀ y ∈ s, f y ∈ domain) (hx : x ∈ s)
    (hf : ContMDiffWithinAt J (𝓡 4) ∞ f s x) :
    ContMDiffWithinAt J (𝓡∂ 4) ∞ (fun y => toTrace (f y)) s x :=
  Manifold.SubdomainChart.contMDiffWithinAt_of_comp_val exists_chart
    (hf.congr (fun y hy => val_toTrace (hs y hy)) (val_toTrace (hs x hx)))

/-- A map into the domain is smooth as a map into the trace. -/
theorem contMDiffAt_toTrace (hs : ∀ y, f y ∈ domain) (hf : ContMDiffAt J (𝓡 4) ∞ f x) :
    ContMDiffAt J (𝓡∂ 4) ∞ (fun y => toTrace (f y)) x :=
  contMDiffWithinAt_toTrace (fun y _ => hs y) (mem_univ x) hf

/-- A map into the trace is an immersion where a function of its value is one. -/
theorem injective_mfderiv_of_val {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : X → Trace} {L : Ambient → F} {ι : X → F} (hg : MDifferentiableAt J (𝓡∂ 4) g x)
    (hL : MDifferentiableAt (𝓡 4) 𝓘(ℝ, F) L (g x)) (hLg : ∀ y, L (g y) = ι y)
    (hι : Function.Injective (mfderiv J 𝓘(ℝ, F) ι x)) :
    Function.Injective (mfderiv J (𝓡∂ 4) g x) :=
  UnknotTrace.injective_mfderiv_of_leftInverse hg
    (hL.comp _ ((contMDiff_val (g x)).mdifferentiableAt (by simp))) (Eventually.of_forall hLg) hι

/-- A map into the trace that lies in a chart is an immersion where a function of its coordinates
is one. -/
theorem injective_mfderiv_of_coords {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (σ)
    {g : X → Trace} {φ : X → E4} {P : E4 → F} {ι : X → F} (hg : MDifferentiableAt J (𝓡∂ 4) g x)
    (hgφ : ∀ y, (g y : Ambient) = chart σ (φ y)) (hP : DifferentiableAt ℝ P (φ x))
    (hPφ : ∀ y, P (φ y) = ι y) (hι : Function.Injective (mfderiv J 𝓘(ℝ, F) ι x)) :
    Function.Injective (mfderiv J (𝓡∂ 4) g x) := by
  refine injective_mfderiv_of_val (L := P ∘ chartInv σ) hg ?_ (fun y => ?_) hι
  · rw [hgφ]
    refine MDifferentiableAt.comp _ ?_ ((contMDiffAt_chartInv σ
      (one_sub_mul_re_ne_zero σ (φ x))).mdifferentiableAt (by simp))
    rw [chartInv_chart]
    exact hP.mdifferentiableAt
  · rw [hgφ, Function.comp_apply, chartInv_chart, hPφ]

end Maps

/-- Some orientation of the ambient manifold is preserved by the first chart. -/
theorem exists_ambientOrientation : ∃ o : Manifold.Orientation (𝓡 4) Ambient,
    (Manifold.Orientation.euclidean 4).Preserves o (chart pos) := by
  let o : Manifold.Orientation (𝓡 4) Ambient :=
    Manifold.ModelChange.orientation (contMDiffOn_modelChange.of_le (by simp))
      (contMDiffOn_modelChange_symm.of_le (by simp))
      (Surface.circleOrientation.prod (Manifold.Orientation.euclidean 3))
  have hloc : ∀ y, ContMDiffAt (𝓡 4) (𝓡 4) 1 (chart pos) y := fun y =>
    (contMDiff_chart pos y).of_le (by simp)
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4) o
      (bijective_mfderiv_chart pos 0) with h | h
  · exact ⟨o, fun y => h.of_isPreconnected isPreconnected_univ (fun y _ => hloc y)
      (fun y _ => bijective_mfderiv_chart pos y) (mem_univ 0) (mem_univ y)⟩
  · exact ⟨-o, fun y => h.of_isPreconnected isPreconnected_univ (fun y _ => hloc y)
      (fun y _ => bijective_mfderiv_chart pos y) (mem_univ 0) (mem_univ y)⟩

/-- The orientation of the ambient manifold that the first chart preserves. -/
def ambientOrientation : Manifold.Orientation (𝓡 4) Ambient := exists_ambientOrientation.choose

/-- The first chart preserves orientation. -/
theorem preserves_chart_pos :
    (Manifold.Orientation.euclidean 4).Preserves ambientOrientation (chart pos) :=
  exists_ambientOrientation.choose_spec

/-- The orientation of the trace. -/
def traceOrientation : Manifold.Orientation (𝓡∂ 4) Trace :=
  ambientOrientation.comap Subtype.val (contMDiff_val.of_le (by simp)) bijective_mfderiv_val

/-- Near a point where a map into the trace is `chart 1` of a map into `ℝ⁴`, the one preserves
orientation exactly when the other does. -/
theorem preservesAt_traceOrientation_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold J 1 X]
    {o : Manifold.Orientation J X} {g : X → Trace} {φ : X → E4} {x : X}
    (hg : MDifferentiableAt J (𝓡∂ 4) g x) (hφ : MDifferentiableAt J (𝓡 4) φ x)
    (heq : ∀ᶠ y in 𝓝 x, (g y : Ambient) = chart pos (φ y)) :
    o.PreservesAt traceOrientation g x ↔
      o.PreservesAt (Manifold.Orientation.euclidean 4) φ x := by
  have hc : MDifferentiableAt (𝓡 4) (𝓡 4) (chart pos) (φ x) :=
    (contMDiff_chart pos (φ x)).mdifferentiableAt (by simp)
  have hv : MDifferentiableAt (𝓡∂ 4) (𝓡 4) (Subtype.val : Trace → Ambient) (g x) :=
    (contMDiff_val (g x)).mdifferentiableAt (by simp)
  have hV := Manifold.Orientation.preserves_comap ambientOrientation Subtype.val
    (contMDiff_val.of_le (by simp)) bijective_mfderiv_val (g x)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : o.PreservesAt ambientOrientation (Subtype.val ∘ g) x := hV.comp h hv hg
    exact Manifold.Orientation.PreservesAt.of_comp_left (preserves_chart_pos (φ x))
      (h1.congr_of_eventuallyEq heq) hc hφ
  · have h1 : o.PreservesAt ambientOrientation (chart pos ∘ φ) x :=
      Manifold.Orientation.PreservesAt.comp (preserves_chart_pos (φ x)) h hc hφ
    exact Manifold.Orientation.PreservesAt.of_comp_left hV
      (h1.congr_of_eventuallyEq (heq.mono fun y hy => hy.symm)) hv hg

end FloerAnalysis.OneHandleTrace
