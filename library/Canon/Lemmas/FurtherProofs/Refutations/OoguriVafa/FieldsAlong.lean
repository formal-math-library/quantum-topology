/-
Fields of tangent vectors along a map, in the coordinates of an immersed manifold.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.NormalSpaces
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Fields along a map, in coordinates

## Main results

* `FurtherProofs.OoguriVafa.mvfderiv_eq_fderiv`: the differential of a map, in a chart.
* `FurtherProofs.OoguriVafa.contMDiff_mvfderiv_field`: the differential of a smooth map sends
  smooth fields to smooth functions.
* `FurtherProofs.OoguriVafa.contMDiff_field_of_mvfderiv`: for an immersion also conversely.
-/

open Set Function Filter Manifold SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.OoguriVafa

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {e : X → V}

/-- A smooth map is smooth in the chart at a point. -/
theorem contDiffAt_comp_extChartAt_symm {n : WithTop ℕ∞} {x₀ x : X}
    (he : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) n e x) (hn : n ≤ ∞)
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source) :
    ContDiffAt ℝ n (fun y => e ((extChartAt 𝓘(ℝ, E) x₀).symm y)) (extChartAt 𝓘(ℝ, E) x₀ x) :=
  (he.comp_of_eq (((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds ((extChartAt 𝓘(ℝ, E) x₀).map_source hx))).of_le hn)
      ((extChartAt 𝓘(ℝ, E) x₀).left_inv hx)).contDiffAt

/-- The differential of a map, in the chart at a point. -/
theorem mvfderiv_eq_fderiv {x₀ x : X} (he : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 e x)
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (v : E) :
    mvfderiv 𝓘(ℝ, E) e x v =
      fderiv ℝ (fun y => e ((extChartAt 𝓘(ℝ, E) x₀).symm y)) (extChartAt 𝓘(ℝ, E) x₀ x)
        (tangentCoordChange 𝓘(ℝ, E) x x₀ x v) := by
  have h1 := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E)) (x := x) (y := x₀) (z := x)
    ⟨mem_extChartAt_source x, hx⟩
  rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h1
  have h2 := ((contDiffAt_comp_extChartAt_symm he (by simp) hx).differentiableAt
    one_ne_zero).hasFDerivAt
  have hy : (extChartAt 𝓘(ℝ, E) x₀ ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) =
    extChartAt 𝓘(ℝ, E) x₀ x := by simp
  have h3 : fderiv ℝ (fun y => e ((extChartAt 𝓘(ℝ, E) x).symm y)) (extChartAt 𝓘(ℝ, E) x x) =
      (fderiv ℝ (fun y => e ((extChartAt 𝓘(ℝ, E) x₀).symm y)) (extChartAt 𝓘(ℝ, E) x₀ x)).comp
        (tangentCoordChange 𝓘(ℝ, E) x x₀ x) := by
    refine ((HasFDerivAt.comp (extChartAt 𝓘(ℝ, E) x x) (hy ▸ h2) h1).congr_of_eventuallyEq
      ?_).fderiv.trans (by rw [hy])
    filter_upwards [(continuousAt_extChartAt_symm x).preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x₀).mem_nhds (by simpa using hx))] with y hy
    exact congrArg e ((extChartAt 𝓘(ℝ, E) x₀).left_inv hy).symm
  have h4 := (he.mdifferentiableAt one_ne_zero).mvfderiv
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ] at h4
  exact (congrArg (fun L : E →L[ℝ] V => L v) h4).trans (congrArg (fun L : E →L[ℝ] V => L v) h3)

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {K : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N] {g : N → X} {w : N → E}

/-- The differential of a smooth map, along a smooth map and in the chart at a point. -/
theorem contMDiffAt_fderiv_extChartAt (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) {p : N}
    (hg : ContMDiffAt K 𝓘(ℝ, E) ∞ g p) :
    ContMDiffAt K 𝓘(ℝ, E →L[ℝ] V) ∞ (fun q => fderiv ℝ
      (fun y => e ((extChartAt 𝓘(ℝ, E) (g p)).symm y)) (extChartAt 𝓘(ℝ, E) (g p) (g q))) p := by
  have h1 := (contDiffAt_comp_extChartAt_symm (he _) le_rfl
    (mem_extChartAt_source (g p))).fderiv_right (m := ∞) (by simp)
  exact ContMDiffAt.comp p (g := fderiv ℝ fun y => e ((extChartAt 𝓘(ℝ, E) (g p)).symm y))
    h1.contMDiffAt ((contMDiffAt_extChartAt (n := ∞)).comp p hg)

/-- The differential of a smooth map sends smooth fields to smooth functions. -/
theorem contMDiff_mvfderiv_field (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e)
    (hw : ContMDiff K 𝓘(ℝ, E).tangent ∞ fun q => (⟨g q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) :
    ContMDiff K 𝓘(ℝ, V) ∞ fun q => mvfderiv 𝓘(ℝ, E) e (g q) (w q) := fun p => by
  obtain ⟨hg, hw⟩ := contMDiff_field_iff.1 hw p
  refine ((contMDiffAt_fderiv_extChartAt he hg).clm_apply hw).congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (g p)).mem_nhds (mem_extChartAt_source (g p)))]
    with q hq
  exact mvfderiv_eq_fderiv ((he _).of_le (by simp)) hq _

/-- A field along a smooth map is smooth if an immersion sends it to a smooth function. -/
theorem contMDiff_field_of_mvfderiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) (hd : ∀ x, Injective (mvfderiv 𝓘(ℝ, E) e x))
    (hg : ContMDiff K 𝓘(ℝ, E) ∞ g)
    (hw : ContMDiff K 𝓘(ℝ, V) ∞ fun q => mvfderiv 𝓘(ℝ, E) e (g q) (w q)) :
    ContMDiff K 𝓘(ℝ, E).tangent ∞ fun q => (⟨g q, w q⟩ : TangentBundle 𝓘(ℝ, E) X) := by
  refine contMDiff_field_iff.2 fun p => ⟨hg p, ?_⟩
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) (g p)
  have hDs := contMDiffAt_fderiv_extChartAt he (hg p)
  set D : N → E →L[ℝ] V := fun q => fderiv ℝ
    (fun y => e ((extChartAt 𝓘(ℝ, E) (g p)).symm y)) (extChartAt 𝓘(ℝ, E) (g p) (g q)) with hD
  have hDp : ∀ a, mvfderiv 𝓘(ℝ, E) e (g p) a = D p a := fun a =>
    (mvfderiv_eq_fderiv ((he _).of_le (by simp)) hx a).trans
      (congrArg (D p) (tangentCoordChange_self hx))
  obtain ⟨B, hB⟩ := (D p : E →ₗ[ℝ] V).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun a b hab => hd (g p) ((hDp a).trans (hab.trans (hDp b).symm)))
  -- a left inverse of the differential at the point inverts it up to a unit nearby
  let B' : V →L[ℝ] E := LinearMap.toContinuousLinearMap B
  have hG : ContMDiffAt K 𝓘(ℝ, E →L[ℝ] E) ∞ (fun q => B'.comp (D q)) p :=
    contMDiffAt_const.clm_comp hDs
  have hG0 : B'.comp (D p) = 1 := ContinuousLinearMap.ext fun v => LinearMap.congr_fun hB v
  have hunit : ∀ᶠ q in 𝓝 p, IsUnit (B'.comp (D q)) := hG.continuousAt.eventually
    (Units.isOpen.mem_nhds (hG0 ▸ isUnit_one : IsUnit (B'.comp (D p))))
  have hinv : ContMDiffAt K 𝓘(ℝ, E →L[ℝ] E) ∞ (fun q => Ring.inverse (B'.comp (D q))) p := by
    refine ContMDiffAt.comp p (g := Ring.inverse) ?_ hG
    rw [hG0]
    exact (contDiffAt_ringInverse ℝ (n := ∞) (1 : (E →L[ℝ] E)ˣ)).contMDiffAt
  refine (hinv.clm_apply (contMDiffAt_const.clm_apply (hw p) : ContMDiffAt K 𝓘(ℝ, E) ∞
    (fun q => B' (mvfderiv 𝓘(ℝ, E) e (g q) (w q))) p)).congr_of_eventuallyEq ?_
  filter_upwards [hunit, (hg p).continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (g p)).mem_nhds hx)] with q hu hq
  rw [mvfderiv_eq_fderiv ((he _).of_le (by simp)) hq]
  exact (congrArg (fun L : E →L[ℝ] E => L _) (Ring.inverse_mul_cancel _ hu)).symm

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
