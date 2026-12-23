import Canon.Lemmas.Knot.SeifertNormal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Disjoint smooth discs in the interior of a smooth surface

Let `F` be a subset of `ℝ³` and `C` a closed set such that `F` is a smooth surface without
boundary near every point of `F \ C`, and suppose that `F \ C` is not empty.  Then `F \ C`
contains any number of pairwise disjoint smooth discs: for every `g` there are `g` smooth maps
from the plane to `ℝ³`, with injective derivative everywhere and with values in `F \ C`, each an
open embedding of the plane into `F`, whose images are pairwise disjoint.

The discs are cut out of one chart of `ℝ³` that flattens `F` onto a plane: a disc of the plane is
the image of the whole plane under the diffeomorphism `OpenPartialHomeomorph.univBall`, and small
discs with different centres are disjoint.

## Main definitions

* `Knot.planeIncl`, `Knot.planeProj`: the inclusion of the plane `y₀ = 0` into `ℝ³` and the
  projection onto it, as continuous linear maps.
* `Knot.chartDisc φ y₀ a δ`: the disc of centre `a` and radius `δ` of the plane `y₀ = 0` through
  the point `y₀`, parametrised by the plane and carried into `ℝ³` by the inverse of the chart `φ`.

## Main results

* `Knot.exists_smooth_discs`: disjoint smooth discs in `F \ C`.
-/

open scoped Manifold ContDiff Topology
open Metric Set

namespace Knot

/-- The inclusion of the plane into `ℝ³` as the plane `y₀ = 0`: the point `(u₀, u₁)` goes to
`(0, u₀, u₁)`. -/
noncomputable def planeIncl : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- The projection of `ℝ³` onto the plane that forgets the coordinate `y₀`: the point
`(y₀, y₁, y₂)` goes to `(y₁, y₂)`. -/
noncomputable def planeProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- The points of the included plane have the coordinate `y₀ = 0`. -/
theorem planeIncl_apply_zero (u : EuclideanSpace ℝ (Fin 2)) : planeIncl u 0 = 0 := by
  simp [planeIncl]

/-- The projection undoes the inclusion of the plane. -/
theorem planeProj_planeIncl (u : EuclideanSpace ℝ (Fin 2)) : planeProj (planeIncl u) = u := by
  ext i
  fin_cases i <;> simp [planeIncl, planeProj]

/-- On the plane `y₀ = 0` the inclusion undoes the projection. -/
theorem planeIncl_planeProj {y : EuclideanSpace ℝ (Fin 3)} (hy : y 0 = 0) :
    planeIncl (planeProj y) = y := by
  ext i
  fin_cases i
  · simp [planeIncl, planeProj, hy]
  · simp [planeIncl, planeProj]
  · simp [planeIncl, planeProj]

/-- The inclusion of the plane is injective. -/
theorem planeIncl_injective : Function.Injective planeIncl :=
  Function.LeftInverse.injective planeProj_planeIncl

/-- The diffeomorphism of the plane onto a disc takes its values in the disc. -/
theorem univBall_mem_ball (a : EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin 2)) : OpenPartialHomeomorph.univBall a δ x ∈ ball a δ := by
  have h := (OpenPartialHomeomorph.univBall a δ).map_source (x := x) (by
    rw [OpenPartialHomeomorph.univBall_source]
    exact mem_univ x)
  rwa [OpenPartialHomeomorph.univBall_target a hδ] at h

/-- The diffeomorphism of the plane onto a disc is injective. -/
theorem univBall_injective (a : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    Function.Injective (OpenPartialHomeomorph.univBall a δ) := by
  intro x x' hxx'
  exact (OpenPartialHomeomorph.univBall a δ).injOn
    (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ x)
    (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ x') hxx'

/-- The derivative of the diffeomorphism of the plane onto a disc is injective. -/
theorem injective_fderiv_univBall (a : EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (fderiv ℝ (OpenPartialHomeomorph.univBall a δ) x) := by
  have h1 : HasFDerivAt (OpenPartialHomeomorph.univBall a δ)
      (fderiv ℝ (OpenPartialHomeomorph.univBall a δ) x) x :=
    ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (OpenPartialHomeomorph.univBall a δ).symm
      (fderiv ℝ (OpenPartialHomeomorph.univBall a δ).symm
        (OpenPartialHomeomorph.univBall a δ x)) (OpenPartialHomeomorph.univBall a δ x) :=
    (((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).differentiableOn
      (by simp)).differentiableAt (isOpen_ball.mem_nhds (univBall_mem_ball a hδ x))).hasFDerivAt
  have h3 := h2.comp x h1
  have h4 : HasFDerivAt ((OpenPartialHomeomorph.univBall a δ).symm ∘
      OpenPartialHomeomorph.univBall a δ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z =>
      (OpenPartialHomeomorph.univBall a δ).left_inv (by
        rw [OpenPartialHomeomorph.univBall_source]
        exact mem_univ z))
  have h5 := h3.unique h4
  exact Function.LeftInverse.injective (g := fderiv ℝ (OpenPartialHomeomorph.univBall a δ).symm
    (OpenPartialHomeomorph.univBall a δ x)) fun v =>
    congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => T v) h5

/-- The disc of centre `a` and radius `δ` of the plane `y₀ = 0` through the point `y₀`,
parametrised by the whole plane and carried into `ℝ³` by the inverse of the chart `φ`. -/
noncomputable def chartDisc
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (y₀ : EuclideanSpace ℝ (Fin 3)) (a : EuclideanSpace ℝ (Fin 2)) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  φ.symm (y₀ + planeIncl (OpenPartialHomeomorph.univBall a δ x))

section Disc

variable {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {y₀ : EuclideanSpace ℝ (Fin 3)}
  {a : EuclideanSpace ℝ (Fin 2)} {δ : ℝ}

/-- The chart carries the disc back to the plane. -/
theorem apply_chartDisc (hδ : 0 < δ) (hsub : ∀ u ∈ ball a δ, y₀ + planeIncl u ∈ φ.target)
    (x : EuclideanSpace ℝ (Fin 2)) :
    φ (chartDisc φ y₀ a δ x) = y₀ + planeIncl (OpenPartialHomeomorph.univBall a δ x) :=
  φ.right_inv (hsub _ (univBall_mem_ball a hδ x))

/-- The disc lies in the source of the chart. -/
theorem chartDisc_mem_source (hδ : 0 < δ)
    (hsub : ∀ u ∈ ball a δ, y₀ + planeIncl u ∈ φ.target) (x : EuclideanSpace ℝ (Fin 2)) :
    chartDisc φ y₀ a δ x ∈ φ.source :=
  φ.map_target (hsub _ (univBall_mem_ball a hδ x))

/-- The disc lies in the surface that the chart flattens. -/
theorem chartDisc_mem (hF : φ '' (φ.source ∩ F) = φ.target ∩ {y | y 0 = 0}) (hy₀ : y₀ 0 = 0)
    (hδ : 0 < δ) (hsub : ∀ u ∈ ball a δ, y₀ + planeIncl u ∈ φ.target)
    (x : EuclideanSpace ℝ (Fin 2)) : chartDisc φ y₀ a δ x ∈ F := by
  have h1 : y₀ + planeIncl (OpenPartialHomeomorph.univBall a δ x) ∈
      φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} :=
    ⟨hsub _ (univBall_mem_ball a hδ x), by
      show (y₀ + planeIncl (OpenPartialHomeomorph.univBall a δ x)) 0 = 0
      rw [PiLp.add_apply, hy₀, planeIncl_apply_zero, add_zero]⟩
  rw [← hF] at h1
  obtain ⟨z, ⟨hz, hzF⟩, hze⟩ := h1
  have h2 : chartDisc φ y₀ a δ x = z := by
    unfold chartDisc
    rw [← hze, φ.left_inv hz]
  rw [h2]
  exact hzF

/-- The disc is injectively parametrised. -/
theorem chartDisc_injective (hδ : 0 < δ) (hsub : ∀ u ∈ ball a δ, y₀ + planeIncl u ∈ φ.target) :
    Function.Injective (chartDisc φ y₀ a δ) := by
  intro x x' hxx'
  have h1 := congrArg φ hxx'
  rw [apply_chartDisc hδ hsub, apply_chartDisc hδ hsub] at h1
  exact univBall_injective a δ (planeIncl_injective (add_left_cancel h1))

/-- The disc is smoothly parametrised. -/
theorem contDiff_chartDisc (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hδ : 0 < δ) (hsub : ∀ u ∈ ball a δ, y₀ + planeIncl u ∈ φ.target) :
    ContDiff ℝ ∞ (chartDisc φ y₀ a δ) := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas hφ
  rw [contMDiffOn_iff_contDiffOn] at h
  refine h.comp_contDiff (contDiff_const.add (planeIncl.contDiff.comp
    OpenPartialHomeomorph.contDiff_univBall)) fun x => ?_
  exact hsub _ (univBall_mem_ball a hδ x)

/-- The parametrisation of the disc has injective derivative. -/
theorem injective_fderiv_chartDisc
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))) (hδ : 0 < δ)
    (hsub : ∀ u ∈ ball a δ, y₀ + planeIncl u ∈ φ.target) (x : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (fderiv ℝ (chartDisc φ y₀ a δ) x) := by
  have h1 : HasFDerivAt (OpenPartialHomeomorph.univBall a δ)
      (fderiv ℝ (OpenPartialHomeomorph.univBall a δ) x) x :=
    ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (fun z => y₀ + planeIncl (OpenPartialHomeomorph.univBall a δ z))
      (planeIncl.comp (fderiv ℝ (OpenPartialHomeomorph.univBall a δ) x)) x :=
    (planeIncl.hasFDerivAt.comp x h1).const_add y₀
  have hy : y₀ + planeIncl (OpenPartialHomeomorph.univBall a δ x) ∈ φ.target :=
    hsub _ (univBall_mem_ball a hδ x)
  have h3 := (differentiableAt_chart_symm hφ hy).hasFDerivAt
  have h4 : HasFDerivAt (chartDisc φ y₀ a δ)
      ((fderiv ℝ φ.symm (y₀ + planeIncl (OpenPartialHomeomorph.univBall a δ x))).comp
        (planeIncl.comp (fderiv ℝ (OpenPartialHomeomorph.univBall a δ) x))) x :=
    h3.comp x h2
  rw [h4.fderiv]
  have h5 : Function.Injective
      (fderiv ℝ φ.symm (y₀ + planeIncl (OpenPartialHomeomorph.univBall a δ x))) := by
    have h6 := fderiv_chart_comp_symm hφ (φ.map_target hy)
    rw [φ.right_inv hy] at h6
    exact Function.LeftInverse.injective h6
  exact h5.comp (planeIncl_injective.comp (injective_fderiv_univBall a hδ x))

/-- The parametrisation of the disc is an open embedding of the plane into the surface that the
chart flattens. -/
theorem isOpenEmbedding_chartDisc
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ {y | y 0 = 0}) (hy₀ : y₀ 0 = 0) (hδ : 0 < δ)
    (hsub : ∀ u ∈ ball a δ, y₀ + planeIncl u ∈ φ.target)
    (hmem : ∀ x, chartDisc φ y₀ a δ x ∈ F) :
    Topology.IsOpenEmbedding fun x => (⟨chartDisc φ y₀ a δ x, hmem x⟩ : F) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((contDiff_chartDisc hφ hδ hsub).continuous.subtype_mk _)
    (fun x x' hxx' => chartDisc_injective hδ hsub (congrArg Subtype.val hxx')) fun U hU => ?_
  -- the image of an open set is cut out of the surface by an open set of the chart
  have hsU : IsOpen (OpenPartialHomeomorph.univBall a δ '' U) :=
    (OpenPartialHomeomorph.univBall a δ).isOpen_image_of_subset_source hU (by
      rw [OpenPartialHomeomorph.univBall_source]
      exact subset_univ U)
  have hW : IsOpen {y : EuclideanSpace ℝ (Fin 3) |
      planeProj (y - y₀) ∈ OpenPartialHomeomorph.univBall a δ '' U} :=
    hsU.preimage (planeProj.continuous.comp (continuous_id.sub continuous_const))
  have himage : (fun x => (⟨chartDisc φ y₀ a δ x, hmem x⟩ : F)) '' U =
      Subtype.val ⁻¹' (φ.source ∩ φ ⁻¹' {y : EuclideanSpace ℝ (Fin 3) |
        planeProj (y - y₀) ∈ OpenPartialHomeomorph.univBall a δ '' U}) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨chartDisc_mem_source hδ hsub x, ?_⟩
      show planeProj (φ (chartDisc φ y₀ a δ x) - y₀) ∈ OpenPartialHomeomorph.univBall a δ '' U
      rw [apply_chartDisc hδ hsub, add_sub_cancel_left, planeProj_planeIncl]
      exact mem_image_of_mem _ hx
    · rintro ⟨hz, x, hx, hxz⟩
      refine ⟨x, hx, Subtype.ext ?_⟩
      have h1 : φ z ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
        rw [← hF]
        exact mem_image_of_mem _ ⟨hz, z.2⟩
      have h2 : ((φ z : EuclideanSpace ℝ (Fin 3)) - y₀) 0 = 0 := by
        rw [PiLp.sub_apply, h1.2, hy₀, sub_zero]
      have h3 : φ z = y₀ + planeIncl (OpenPartialHomeomorph.univBall a δ x) := by
        rw [hxz, planeIncl_planeProj h2, add_sub_cancel]
      show chartDisc φ y₀ a δ x = z
      unfold chartDisc
      rw [← h3, φ.left_inv hz]
  rw [himage]
  exact (φ.isOpen_inter_preimage hW).preimage continuous_subtype_val

end Disc

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}

/-- **Disjoint smooth discs in the interior of a surface.**  Let `C` be a closed subset of `ℝ³`
and `F` a set that is a smooth surface without boundary near each of its points outside `C`, with
at least one such point.  For every `g` there are `g` smooth maps of the plane into `ℝ³` with
injective derivative everywhere and with values in `F \ C`, each of them an open embedding of the
plane into `F`, such that the images of the closed unit disc are pairwise disjoint. -/
theorem exists_smooth_discs (hC : IsClosed C) (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hne : (F \ C).Nonempty) (g : ℕ) :
    ∃ (ψ : Fin g → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
      (hmem : ∀ k x, ψ k x ∈ F \ C),
      (∀ k, ContDiff ℝ ∞ (ψ k)) ∧ (∀ k x, Function.Injective (fderiv ℝ (ψ k) x)) ∧
      (∀ k, Topology.IsOpenEmbedding fun x => (⟨ψ k x, (hmem k x).1⟩ : F)) ∧
      Pairwise fun k l => Disjoint (ψ k '' closedBall 0 1) (ψ l '' closedBall 0 1) := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨φ, hφ, hpφ, hF⟩ := hint p hp
  have hy₀ : φ p 0 = 0 := by
    have h1 : φ p ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
      rw [← hF]
      exact mem_image_of_mem _ ⟨hpφ, hp.1⟩
    exact h1.2
  -- a neighbourhood of the origin of the plane that the chart carries off `C`
  have hO : IsOpen ((fun u : EuclideanSpace ℝ (Fin 2) => φ p + planeIncl u) ⁻¹'
      (φ.target ∩ φ.symm ⁻¹' Cᶜ)) :=
    (φ.isOpen_inter_preimage_symm hC.isOpen_compl).preimage
      (continuous_const.add planeIncl.continuous)
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      (fun u : EuclideanSpace ℝ (Fin 2) => φ p + planeIncl u) ⁻¹' (φ.target ∩ φ.symm ⁻¹' Cᶜ) := by
    show φ p + planeIncl 0 ∈ φ.target ∩ φ.symm ⁻¹' Cᶜ
    rw [map_zero, add_zero]
    exact ⟨φ.map_source hpφ, by
      show φ.symm (φ p) ∈ Cᶜ
      rw [φ.left_inv hpφ]
      exact hp.2⟩
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 hO 0 h0
  -- the centres and the radius of the discs
  set δ : ℝ := ρ / (3 * g + 1) with hδdef
  have hg : (0 : ℝ) < 3 * g + 1 := by positivity
  have hδ : 0 < δ := div_pos hρ hg
  set a : Fin g → EuclideanSpace ℝ (Fin 2) := fun k =>
    (3 * δ * (k : ℕ) : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) with hadef
  have hnorm : ∀ t : ℝ, ‖t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = |t| := fun t => by
    have h1 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
    rw [norm_smul, h1, mul_one, Real.norm_eq_abs]
  have hball : ∀ k : Fin g, ball (a k) δ ⊆ ball 0 ρ := by
    intro k u hu
    rw [mem_ball_zero_iff]
    rw [mem_ball, dist_eq_norm] at hu
    have h1 : ‖a k‖ = 3 * δ * (k : ℕ) := by
      rw [hadef, hnorm, abs_of_nonneg (by positivity)]
    have h2 : ((k : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast k.2
    have h3 : ρ = δ * (3 * g + 1) := by rw [hδdef, div_mul_cancel₀ _ hg.ne']
    calc ‖u‖ = ‖(u - a k) + a k‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - a k‖ + ‖a k‖ := norm_add_le _ _
      _ < δ + 3 * δ * (k : ℕ) := by rw [h1]; linarith
      _ ≤ ρ := by rw [h3]; nlinarith
  have hsub : ∀ k : Fin g, ∀ u ∈ ball (a k) δ, φ p + planeIncl u ∈ φ.target := fun k u hu =>
    (hρsub (hball k hu)).1
  have hdisj : ∀ k l : Fin g, k ≠ l → Disjoint (ball (a k) δ) (ball (a l) δ) := by
    intro k l hkl
    refine Metric.ball_disjoint_ball ?_
    have h1 : a k - a l = (3 * δ * ((k : ℕ) - (l : ℕ) : ℝ)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      rw [hadef, ← sub_smul]
      congr 1
      ring
    have h2 : (1 : ℝ) ≤ |((k : ℕ) : ℝ) - (l : ℕ)| := by
      have h3 : ((k : ℕ) : ℤ) - (l : ℕ) ≠ 0 := by
        intro h4
        exact hkl (Fin.ext (by omega))
      have h4 : (1 : ℤ) ≤ |((k : ℕ) : ℤ) - (l : ℕ)| := Int.one_le_abs h3
      exact_mod_cast h4
    rw [dist_eq_norm, h1, hnorm, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * δ)]
    nlinarith
  have hmemF : ∀ (k : Fin g) (x : EuclideanSpace ℝ (Fin 2)), chartDisc φ (φ p) (a k) δ x ∈ F :=
    fun k x => chartDisc_mem hF hy₀ hδ (hsub k) x
  have hmemC : ∀ (k : Fin g) (x : EuclideanSpace ℝ (Fin 2)), chartDisc φ (φ p) (a k) δ x ∉ C :=
    fun k x => (hρsub (hball k (univBall_mem_ball (a k) hδ x))).2
  refine ⟨fun k => chartDisc φ (φ p) (a k) δ, fun k x => ⟨hmemF k x, hmemC k x⟩,
    fun k => contDiff_chartDisc hφ hδ (hsub k),
    fun k x => injective_fderiv_chartDisc hφ hδ (hsub k) x,
    fun k => isOpenEmbedding_chartDisc hφ hF hy₀ hδ (hsub k) (hmemF k), fun k l hkl => ?_⟩
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, -, rfl⟩ ⟨x', -, hxx'⟩
  have h1 := congrArg φ hxx'
  rw [apply_chartDisc hδ (hsub l), apply_chartDisc hδ (hsub k)] at h1
  have h2 := planeIncl_injective (add_left_cancel h1)
  exact Set.disjoint_left.1 (hdisj k l hkl) (univBall_mem_ball (a k) hδ x)
    (h2 ▸ univBall_mem_ball (a l) hδ x')

end Knot
