/-
Charts of 3-manifolds in which a curve is a coordinate axis.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.SphereBall

/-!
# Charts with a curve as an axis

A one-dimensional submanifold of a 3-manifold is the first coordinate axis in charts.  They give
equations of the curve, and tell the velocities of the curves in it.

## Main definition

* `InstantonFloer.IsAxisChart`

## Main results

* `InstantonFloer.IsAxisChart.exists_hasDerivAt`: the velocity of a curve in the axis.
* `InstantonFloer.IsAxisChart.exists_equation`: a regular equation of the axis.
* `InstantonFloer.IsAxisChart.exists_isImmersion`: an immersed curve in the axis.
-/

open Function Manifold Set Topology
open scoped ContDiff

namespace InstantonFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {K : Set Y}
  {φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3))} {γ : ℝ → Y} {t : ℝ}

/-- The smooth chart `φ` carries the set `K` to the first coordinate axis. -/
def IsAxisChart (K : Set Y) (φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3))) : Prop :=
  φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ Y ∧ ∀ y ∈ φ.source, y ∈ K ↔ φ y 1 = 0 ∧ φ y 2 = 0

/-- The last two coordinates as a complex number. -/
private noncomputable def plane : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (1 : Fin 3)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (2 : Fin 3)).smulRight Complex.I

private theorem plane_apply (w : EuclideanSpace ℝ (Fin 3)) : plane w = ⟨w 1, w 2⟩ := by
  apply Complex.ext <;> simp [plane]

private theorem plane_eq_zero_iff {w : EuclideanSpace ℝ (Fin 3)} :
    plane w = 0 ↔ w 1 = 0 ∧ w 2 = 0 := by
  rw [plane_apply, Complex.ext_iff]
  rfl

namespace IsAxisChart

theorem isLocalDiffeomorphAt (h : IsAxisChart K φ) {y : Y} (hy : y ∈ φ.source) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ y :=
  (partialDiffeomorphOfChartSymm φ h.1).symm.isLocalDiffeomorphAt _ _ _ hy

/-- The velocity of a curve in the chart. -/
private theorem exists_velocity (h : IsAxisChart K φ) (ht : γ t ∈ φ.source)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t) (hγK : ∀ᶠ s in 𝓝 t, γ s ∈ K) :
    ∃ T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      Injective T ∧ T = mfderiv (𝓡 3) (𝓡 3) φ (γ t) ∧
        HasDerivAt (fun s => φ (γ s)) (T (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ))) t ∧
          plane (T (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ))) = 0 := by
  have h1 := h.isLocalDiffeomorphAt ht
  have h2 : HasDerivAt (fun s => φ (γ s))
      (mfderiv (𝓡 3) (𝓡 3) φ (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ))) t :=
    HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin 3)) (hasMFDerivAt_iff_hasFDerivAt.1
      ((h1.mdifferentiableAt (by simp)).hasMFDerivAt.comp t hγ.hasMFDerivAt))
  refine ⟨_, (h1.mfderivToContinuousLinearEquiv (by simp)).injective, rfl, h2,
    (plane.hasFDerivAt.comp_hasDerivAt t h2).unique
      ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_)⟩
  filter_upwards [hγK, hγ.continuousAt.eventually (φ.open_source.mem_nhds ht)] with s hs hs'
  exact plane_eq_zero_iff.2 ((h.2 _ hs').1 hs)

/-- **The velocity of a regular curve in the axis** does not vanish in the chart. -/
theorem exists_hasDerivAt (h : IsAxisChart K φ) (ht : γ t ∈ φ.source)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t) (hγ0 : Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t))
    (hγK : ∀ᶠ s in 𝓝 t, γ s ∈ K) : ∃ σ : ℝ, σ ≠ 0 ∧ HasDerivAt (fun s => φ (γ s) 0) σ t := by
  obtain ⟨T, hT, -, h1, h2⟩ := h.exists_velocity ht hγ hγK
  refine ⟨_, fun h0 => one_ne_zero (α := ℝ) (hγ0 (hT ?_)),
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h1⟩
  have h3 := plane_eq_zero_iff.1 h2
  have h4 : T (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) = 0 := by
    ext i
    fin_cases i
    exacts [h0, h3.1, h3.2]
  exact h4.trans ((congrArg T (map_zero (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t))).trans (map_zero T)).symm

/-- **A regular equation of the axis.**  Its derivative vanishes on the velocity of each curve in
the axis. -/
theorem exists_equation (h : IsAxisChart K φ) :
    ∃ f : Y → ℂ, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ f φ.source ∧ (∀ y ∈ φ.source, f y = 0 ↔ y ∈ K) ∧
      (∀ y ∈ φ.source, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f y)) ∧
        ∀ (γ : ℝ → Y) (t : ℝ), γ t ∈ φ.source → MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t →
          (∀ᶠ s in 𝓝 t, γ s ∈ K) →
            mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) = 0 := by
  have h1 (y : Y) (hy : y ∈ φ.source) : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (plane ∘ φ) y =
      plane.comp (mfderiv (𝓡 3) (𝓡 3) φ y) :=
    (mfderiv_comp y plane.mdifferentiableAt
      ((h.isLocalDiffeomorphAt hy).mdifferentiableAt (by simp))).trans (by
        rw [plane.mfderiv_eq]; rfl)
  refine ⟨plane ∘ φ, plane.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas h.1),
    fun y hy => plane_eq_zero_iff.trans (h.2 y hy).symm, fun y hy => ?_, fun γ t ht hγ hγK => ?_⟩
  · have h2 : Surjective plane := fun c => ⟨WithLp.toLp 2 ![0, c.re, c.im], by simp [plane_apply]⟩
    have h3 : Surjective (mfderiv (𝓡 3) (𝓡 3) φ y) :=
      ((h.isLocalDiffeomorphAt hy).mfderivToContinuousLinearEquiv (by simp)).surjective
    rw [h1 y hy]
    exact h2.comp h3
  · obtain ⟨T, -, rfl, -, h2⟩ := h.exists_velocity ht hγ hγK
    rw [h1 _ ht]
    exact h2

/-- **An immersed curve in the axis** through a given point. -/
theorem exists_isImmersion [IsManifold (𝓡 3) ∞ Y] (h : IsAxisChart K φ) {p : Y} (hp : p ∈ φ.source)
    (hpK : p ∈ K) : ∃ γ : ℝ → Y, IsImmersion 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ ∧ γ 0 = p ∧ ∀ t, γ t ∈ K := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hp)
  let e := OpenPartialHomeomorph.univBall (φ p 0) ε
  have he (t : ℝ) : e t ∈ Metric.ball (φ p 0) ε := by
    have h1 := e.map_source (x := t) (by simp [e])
    rwa [OpenPartialHomeomorph.univBall_target _ hε] at h1
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hp0 : φ p = φ p 0 • v := by
    have h1 := (h.2 p hp).1 hpK
    ext i
    fin_cases i <;> simp [v, h1]
  have hκ (t : ℝ) : e t • v ∈ φ.target := hsub (by
    rw [Metric.mem_ball, dist_eq_norm, hp0, ← sub_smul, norm_smul, PiLp.norm_single, norm_one,
      mul_one, ← dist_eq_norm]
    simpa [v] using he t)
  have hes : ContDiff ℝ ∞ e := OpenPartialHomeomorph.contDiff_univBall
  have hev : ContDiff ℝ ∞ fun t => e t • v := hes.smul contDiff_const
  have hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => φ.symm (e t • v) :=
    (contMDiffOn_symm_of_mem_maximalAtlas h.1).comp_contMDiff hev.contMDiff hκ
  refine ⟨_, (isImmersion_iff_injective_mfderiv (by simp)).2 ⟨hs, fun t => ?_⟩, ?_,
    fun t => (h.2 _ (φ.map_target (hκ t))).2 ?_⟩
  · let G : Y → ℝ := fun y => e.symm (φ y 0)
    have h1 : G ∘ (fun t => φ.symm (e t • v)) = id := funext fun t => by
      simp [G, φ.right_inv (hκ t), v, e.left_inv (x := t) (by simp [e])]
    have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G (φ.symm (e t • v)) := by
      have h3 : φ (φ.symm (e t • v)) 0 ∈ Metric.ball (φ p 0) ε := by
        simpa [φ.right_inv (hκ t), v] using he t
      have h4 : DifferentiableAt ℝ e.symm (φ (φ.symm (e t • v)) 0) :=
        ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).contDiffAt
          (Metric.isOpen_ball.mem_nhds h3)).differentiableAt (by simp)
      exact h4.mdifferentiableAt.comp (φ.symm (e t • v))
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).mdifferentiableAt.comp _
          ((h.isLocalDiffeomorphAt (φ.map_target (hκ t))).mdifferentiableAt (by simp)))
    have h3 := mfderiv_comp t h2 (hs.mdifferentiableAt (by simp))
    rw [h1, mfderiv_id] at h3
    exact Injective.of_comp (f := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G (φ.symm (e t • v))) fun a b hab =>
      (DFunLike.congr_fun h3 a).trans (hab.trans (DFunLike.congr_fun h3 b).symm)
  · simp [e, ← hp0, φ.left_inv hp]
  · simp [φ.right_inv (hκ t), v]

end IsAxisChart

end InstantonFloer
