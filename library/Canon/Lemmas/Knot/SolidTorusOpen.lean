/-
Embedded solid tori: invariance of domain in 3-manifolds, the dimension of the ambient space, and
the solid torus of half the radius.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Knot.StandardTube
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Embedded solid tori

The solid torus is `S¹ × D²`, the product of the unit circle with the closed unit disc of the
complex plane; its core is `S¹ × {0}` and its interior is the open solid torus `S¹ × B²`.

By invariance of domain, a continuous injective map of the solid torus into a `3`-manifold sends
the open solid torus onto an open set, so that its image is a neighbourhood of the image of the
core.  The `3`-manifold enters through its charts only, and may have a boundary.  By invariance
of dimension, the solid torus embeds in no real normed space of dimension less than `3`, and its
image has no interior point in a space of dimension more than `3`.

## Main results

* `Knot.isOpen_image_openSolidTorus`: the image of the open solid torus is open.
* `Knot.range_mem_nhdsSet_image_core`: the image of the solid torus is a neighbourhood of the
  image of its core.
* `Knot.range_mem_nhdsSet_image_core_of_chartedSpace`, for a space charted on Euclidean
  `3`-space, such as Euclidean `3`-space itself and the `3`-sphere.
* `Knot.range_mem_nhdsSet_image_core_solidTorus`, for maps of the solid torus into itself.
* `Knot.three_le_finrank_of_continuous_of_injective`: a finite-dimensional real normed space into
  which the solid torus maps continuously and injectively has dimension at least `3`.
* `Knot.finrank_le_three_of_interior_range_nonempty`: if the image of an embedding of the solid
  torus has an interior point, the dimension is at most `3`.
* `Knot.halfSolidTorus`: the map `(z, w) ↦ (z, w / 2)` of the closed solid torus onto the solid
  torus of radius `1 / 2` inside the open one, an embedding that maps the core circle onto the
  core circle.
* `Topology.IsInducing.isOpen_image_of_subset_interior_range`: the image of an open set under an
  inducing map is open if it lies in the interior of the range.
-/

open Set Metric Topology Module

/-- The image of an open set under an inducing map is open if it is contained in the interior of
the range of the map. -/
theorem Topology.IsInducing.isOpen_image_of_subset_interior_range {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsInducing f) {U : Set X}
    (hU : IsOpen U) (h : f '' U ⊆ interior (range f)) : IsOpen (f '' U) := by
  obtain ⟨V, hV, rfl⟩ := hf.isOpen_iff.1 hU
  have heq : f '' (f ⁻¹' V) = V ∩ interior (range f) := by
    rw [image_preimage_eq_inter_range]
    refine Subset.antisymm (fun x hx => ⟨hx.1, h ?_⟩) (inter_subset_inter_right V interior_subset)
    rwa [image_preimage_eq_inter_range]
  rw [heq]
  exact hV.inter isOpen_interior

namespace Knot

section Charts

variable {M H F : Type*} [TopologicalSpace M] [TopologicalSpace H] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Invariance of domain for the solid torus.** Let `M` be locally homeomorphic to a space `H`
that is mapped into a real normed space `F` of dimension `3` by a continuous injective map (so:
`M` is a `3`-manifold, possibly with boundary).  Then a continuous injective map of the solid
torus `S¹ × D²` into `M` sends the open solid torus `S¹ × B²` onto an open set. -/
theorem isOpen_image_openSolidTorus (hdim : finrank ℝ F = 3) {ι : H → F} (hι : Continuous ι)
    (hιinj : Function.Injective ι) (hM : ∀ q : M, ∃ ψ : OpenPartialHomeomorph M H, q ∈ ψ.source)
    {ν : Circle × closedBall (0 : ℂ) 1 → M} (hν : Continuous ν) (hinj : Function.Injective ν) :
    IsOpen (ν '' {p | ‖(p.2 : ℂ)‖ < 1}) := by
  have hdim' : finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℂ) = finrank ℝ F := by
    rw [hdim, finrank_prod, finrank_euclideanSpace_fin, Complex.finrank_real_complex]
  have hN : ∀ p : Circle × ball (0 : ℂ) 1,
      ∃ φ : OpenPartialHomeomorph (Circle × ball (0 : ℂ) 1) (EuclideanSpace ℝ (Fin 1) × ℂ),
        p ∈ φ.source := by
    intro p
    have : Nonempty (ball (0 : ℂ) 1) := ⟨p.2⟩
    refine ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod
      (IsOpenEmbedding.toOpenPartialHomeomorph _ isOpen_ball.isOpenEmbedding_subtypeVal), ?_⟩
    simp
  have hg : Continuous fun p : Circle × ball (0 : ℂ) 1 =>
      ν (p.1, ⟨p.2, ball_subset_closedBall p.2.2⟩) :=
    hν.comp (by fun_prop)
  have hgi : Function.Injective fun p : Circle × ball (0 : ℂ) 1 =>
      ν (p.1, ⟨p.2, ball_subset_closedBall p.2.2⟩) := by
    intro p q h
    have h' := hinj h
    exact Prod.ext (congrArg (fun x : Circle × closedBall (0 : ℂ) 1 => x.1) h')
      (Subtype.ext (congrArg (fun x : Circle × closedBall (0 : ℂ) 1 => (x.2 : ℂ)) h'))
  have h := (Brouwer.isOpenMap_of_continuous_of_injective hdim' hι hιinj hN hM hg hgi).isOpen_range
  convert h using 1
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, ⟨p.2, mem_ball_zero_iff.2 hp⟩), rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨(p.1, ⟨p.2, ball_subset_closedBall p.2.2⟩), mem_ball_zero_iff.1 p.2.2, rfl⟩

/-- Under the assumptions of `Knot.isOpen_image_openSolidTorus`, the image of the solid torus is
a neighbourhood of the image of its core circle. -/
theorem range_mem_nhdsSet_image_core (hdim : finrank ℝ F = 3) {ι : H → F} (hι : Continuous ι)
    (hιinj : Function.Injective ι) (hM : ∀ q : M, ∃ ψ : OpenPartialHomeomorph M H, q ∈ ψ.source)
    {ν : Circle × closedBall (0 : ℂ) 1 → M} (hν : Continuous ν) (hinj : Function.Injective ν) :
    range ν ∈ 𝓝ˢ (ν '' {p | (p.2 : ℂ) = 0}) := by
  have hopen := isOpen_image_openSolidTorus hdim hι hιinj hM hν hinj
  refine Filter.mem_of_superset (hopen.mem_nhdsSet.2 (image_mono fun p hp => ?_))
    (image_subset_range _ _)
  have hp' : (p.2 : ℂ) = 0 := hp
  simp [hp']

end Charts

/-- A continuous injective map of the solid torus into a space charted on Euclidean `3`-space,
such as Euclidean `3`-space itself or the `3`-sphere, sends the open solid torus onto an open
set. -/
theorem isOpen_image_openSolidTorus_of_chartedSpace {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {ν : Circle × closedBall (0 : ℂ) 1 → M}
    (hν : Continuous ν) (hinj : Function.Injective ν) :
    IsOpen (ν '' {p | ‖(p.2 : ℂ)‖ < 1}) :=
  isOpen_image_openSolidTorus (F := EuclideanSpace ℝ (Fin 3)) (by simp) continuous_id
    Function.injective_id
    (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩) hν hinj

/-- The image of a continuous injective map of the solid torus into a space charted on Euclidean
`3`-space is a neighbourhood of the image of the core circle. -/
theorem range_mem_nhdsSet_image_core_of_chartedSpace {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {ν : Circle × closedBall (0 : ℂ) 1 → M}
    (hν : Continuous ν) (hinj : Function.Injective ν) :
    range ν ∈ 𝓝ˢ (ν '' {p | (p.2 : ℂ) = 0}) :=
  range_mem_nhdsSet_image_core (F := EuclideanSpace ℝ (Fin 3)) (by simp) continuous_id
    Function.injective_id
    (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩) hν hinj

/-- The image of a continuous injective map of the solid torus into itself is a neighbourhood
of the image of the core circle: the solid torus lies in Euclidean `3`-space. -/
theorem range_mem_nhdsSet_image_core_solidTorus
    {ν : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1} (hν : Continuous ν)
    (hinj : Function.Injective ν) : range ν ∈ 𝓝ˢ (ν '' {p | (p.2 : ℂ) = 0}) :=
  range_mem_nhdsSet_image_core (F := EuclideanSpace ℝ (Fin 3)) (by simp) continuous_standardTube
    injective_standardTube (fun q => ⟨OpenPartialHomeomorph.refl _, mem_univ q⟩) hν hinj

section Shrink

/-- The map `(z, w) ↦ (z, w / 2)` of the closed solid torus `S¹ × D²` into the open solid torus
`S¹ × B²`. -/
noncomputable def halfSolidTorus (p : Circle × closedBall (0 : ℂ) 1) : Circle × ball (0 : ℂ) 1 :=
  (p.1, ⟨(p.2 : ℂ) / 2, by
    have h1 : ‖(p.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
    rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
    linarith⟩)

/-- The map `(z, w) ↦ (z, w / 2)` is an embedding of the closed solid torus into the open one. -/
theorem isEmbedding_halfSolidTorus : IsEmbedding halfSolidTorus := by
  have hc : Continuous halfSolidTorus :=
    continuous_fst.prodMk
      (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).div_const _) _)
  refine (hc.isClosedEmbedding fun p q h => ?_).isEmbedding
  have h1 : (p.2 : ℂ) / 2 = (q.2 : ℂ) / 2 :=
    congrArg (fun x : Circle × ball (0 : ℂ) 1 => (x.2 : ℂ)) h
  exact Prod.ext (congrArg (fun x : Circle × ball (0 : ℂ) 1 => x.1) h)
    (Subtype.ext (by linear_combination 2 * h1))

/-- The map `(z, w) ↦ (z, w / 2)` maps the core circle onto the core circle. -/
theorem halfSolidTorus_image_core :
    halfSolidTorus '' {p | (p.2 : ℂ) = 0} = {p | (p.2 : ℂ) = 0} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' : (q.2 : ℂ) = 0 := hq
    show (q.2 : ℂ) / 2 = 0
    rw [hq', zero_div]
  · intro hp
    have hp' : (p.2 : ℂ) = 0 := hp
    refine ⟨(p.1, ⟨0, by simp⟩), rfl, Prod.ext rfl (Subtype.ext ?_)⟩
    show (0 : ℂ) / 2 = (p.2 : ℂ)
    rw [hp', zero_div]

/-- The image of the map `(z, w) ↦ (z, w / 2)` contains every point `(z, w)` with
`|w| < 1 / 2`. -/
theorem subset_range_halfSolidTorus :
    {p : Circle × ball (0 : ℂ) 1 | ‖(p.2 : ℂ)‖ < 1 / 2} ⊆ range halfSolidTorus := by
  intro p hp
  have hp' : ‖(p.2 : ℂ)‖ < 1 / 2 := hp
  refine ⟨(p.1, ⟨2 * (p.2 : ℂ), ?_⟩), Prod.ext rfl (Subtype.ext ?_)⟩
  · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
    linarith
  · show 2 * (p.2 : ℂ) / 2 = (p.2 : ℂ)
    ring

/-- The set of the points `(z, w)` of the open solid torus with `|w| < 1 / 2` is open. -/
theorem isOpen_halfOpenSolidTorus :
    IsOpen {p : Circle × ball (0 : ℂ) 1 | ‖(p.2 : ℂ)‖ < 1 / 2} :=
  isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const

end Shrink

section Dimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite-dimensional real normed space into which the solid torus maps continuously and
injectively has dimension at least `3`. -/
theorem three_le_finrank_of_continuous_of_injective {ν : Circle × closedBall (0 : ℂ) 1 → E}
    (hν : Continuous ν) (hinj : Function.Injective ν) : 3 ≤ finrank ℝ E := by
  classical
  let g : ℝ × ℂ → E := fun x =>
    if h : x.2 ∈ closedBall (0 : ℂ) 1 then ν (Circle.exp x.1, ⟨x.2, h⟩) else 0
  have hU : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ ball (0 : ℂ) 1) := isOpen_Ioo.prod isOpen_ball
  have hne : (Ioo (-1 : ℝ) 1 ×ˢ ball (0 : ℂ) 1).Nonempty := ⟨(0, 0), by simp⟩
  have hg : ContinuousOn g (Ioo (-1 : ℝ) 1 ×ˢ ball (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Ioo (-1 : ℝ) 1 ×ˢ ball (0 : ℂ) 1).domRestrict g =
        fun x : ↥(Ioo (-1 : ℝ) 1 ×ˢ ball (0 : ℂ) 1) =>
          ν (Circle.exp x.1.1, ⟨x.1.2, ball_subset_closedBall x.2.2⟩) := by
      funext x
      exact dif_pos (ball_subset_closedBall x.2.2)
    rw [heq]
    exact hν.comp (((Circle.exp).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))
  have hgi : InjOn g (Ioo (-1 : ℝ) 1 ×ˢ ball (0 : ℂ) 1) := by
    intro x hx y hy hxy
    simp only [g] at hxy
    rw [dif_pos (ball_subset_closedBall hx.2), dif_pos (ball_subset_closedBall hy.2)] at hxy
    have h := hinj hxy
    have h1 : Circle.exp x.1 = Circle.exp y.1 :=
      congrArg (fun p : Circle × closedBall (0 : ℂ) 1 => p.1) h
    have h2 : x.2 = y.2 := congrArg (fun p : Circle × closedBall (0 : ℂ) 1 => (p.2 : ℂ)) h
    have hx1 := Circle.arg_exp (x := x.1) (by linarith [hx.1.1, Real.pi_gt_three])
      (by linarith [hx.1.2, Real.pi_gt_three])
    have hy1 := Circle.arg_exp (x := y.1) (by linarith [hy.1.1, Real.pi_gt_three])
      (by linarith [hy.1.2, Real.pi_gt_three])
    exact Prod.ext (by rw [← hx1, ← hy1, h1]) h2
  have h := Brouwer.finrank_le_of_continuousOn_injOn hU hne hg hgi
  rwa [finrank_prod, finrank_self, Complex.finrank_real_complex] at h

/-- A finite-dimensional real normed space in which the image of an embedding of the solid torus
has an interior point has dimension at most `3`. -/
theorem finrank_le_three_of_interior_range_nonempty {ν : Circle × closedBall (0 : ℂ) 1 → E}
    (hν : IsEmbedding ν) (hne : (interior (range ν)).Nonempty) : finrank ℝ E ≤ 3 := by
  classical
  let f : E → EuclideanSpace ℝ (Fin 3) := fun y =>
    if h : y ∈ range ν then standardTube (hν.toHomeomorph.symm ⟨y, h⟩) else 0
  have hf : ContinuousOn f (interior (range ν)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (interior (range ν)).domRestrict f = fun y : ↥(interior (range ν)) =>
        standardTube (hν.toHomeomorph.symm ⟨y.1, interior_subset y.2⟩) := by
      funext y
      exact dif_pos (interior_subset y.2)
    rw [heq]
    exact continuous_standardTube.comp (hν.toHomeomorph.symm.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))
  have hfi : InjOn f (interior (range ν)) := by
    intro x hx y hy hxy
    simp only [f] at hxy
    rw [dif_pos (interior_subset hx), dif_pos (interior_subset hy)] at hxy
    exact congrArg Subtype.val (hν.toHomeomorph.symm.injective (injective_standardTube hxy))
  have h := Brouwer.finrank_le_of_continuousOn_injOn isOpen_interior hne hf hfi
  simpa using h

end Dimension

end Knot
