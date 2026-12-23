/-
Coordinates near a fixed point in which an involution is linear.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.FixedPoint
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Linear coordinates for involutions

Near a fixed point of an involution there are coordinates in which the involution is its derivative
at the point.

## Main result

* `FurtherProofs.Orbifold.exists_linearChart`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Metric

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : N → N} {y : N}

/-- The preferred chart at a point, in linear coordinates. -/
private theorem hasMFDerivAt_chart (L : E ≃L[ℝ] V) (y : N) :
    HasMFDerivAt I 𝓘(ℝ, V) (fun u => L (extChartAt I y u - extChartAt I y y)) y
      (L : E →L[ℝ] V) := by
  have : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by simp)
  have h0 : (mfderiv I I (chartAt H y) y : E →L[ℝ] E) = .id ℝ E :=
    ContinuousLinearMap.ext fun v =>
      (congrArg (fun A : E →L[ℝ] E => A v)
        (mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source H y))).trans
      (tangentCoordChange_self (mem_extChartAt_source (I := I) y))
  have h1 : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I y) y (ContinuousLinearMap.id ℝ E) := by
    have h := hasMFDerivAt_extChartAt (I := I) (mem_chart_source H y)
    exact h0 ▸ h
  have h2 : HasFDerivAt (fun e : E => L (e - extChartAt I y y)) (L : E →L[ℝ] V)
      (extChartAt I y y) :=
    (L.hasFDerivAt (x := extChartAt I y y - extChartAt I y y)).comp (extChartAt I y y)
      (f := fun e : E => e - extChartAt I y y)
      ((hasFDerivAt_id (extChartAt I y y)).sub_const (extChartAt I y y))
  exact h2.hasMFDerivAt.comp y h1

variable [I.Boundaryless] [CompleteSpace E] [CompleteSpace V]

/-- **Linear coordinates near a fixed point** of an involution. -/
theorem exists_linearChart (hσ : ∀ᶠ z in 𝓝 y, ContMDiffAt I I ∞ σ z)
    (hσσ : ∀ᶠ z in 𝓝 y, σ (σ z) = z) (hy : σ y = y) (L : E ≃L[ℝ] V) (a : V →ₗᵢ[ℝ] V)
    (ha : ∀ v : E, a (L v) = L ((mfderiv I I σ y : E →L[ℝ] E) v)) {O : Set N} (hO : O ∈ 𝓝 y) :
    ∃ (φ : OpenPartialHomeomorph N V) (ρ : ℝ), φ.source ⊆ O ∧ y ∈ φ.source ∧ φ y = 0 ∧
      φ.target = ball 0 ρ ∧ ContMDiffOn I 𝓘(ℝ, V) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, V) I ∞ φ.symm φ.target ∧
      ∀ u ∈ φ.source, σ u ∈ φ.source ∧ φ (σ u) = a (φ u) := by
  have hσc : ContinuousAt σ y := hσ.self_of_nhds.continuousAt
  obtain ⟨D, hDσ, hD, ha⟩ : ∃ D : E →L[ℝ] E, HasMFDerivAt I I σ y D ∧ (∀ v, D (D v) = v) ∧
      ∀ v, a (L v) = L (D v) :=
    ⟨mfderiv I I σ y, (hσ.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt,
      mfderiv_mfderiv_of_involution hσ.self_of_nhds hσσ hy, ha⟩
  have haa (v : V) : a (a v) = v := by
    rw [← L.apply_symm_apply v, ha, ha, hD]
  let x : N → V := fun u => L (extChartAt I y u - extChartAt I y y)
  let f : N → V := fun u => (1 / 2 : ℝ) • (x u + a (x (σ u)))
  have hxy : x y = 0 := by simp [x]
  have hx : HasMFDerivAt I 𝓘(ℝ, V) x y (L : E →L[ℝ] V) := hasMFDerivAt_chart L y
  have hf : HasMFDerivAt I 𝓘(ℝ, V) f y (L : E →L[ℝ] V) := by
    have h1 : HasMFDerivAt I 𝓘(ℝ, V) x (σ y) (L : E →L[ℝ] V) := by rwa [hy]
    have h2 : HasMFDerivAt I 𝓘(ℝ, V) (fun u => a (x (σ u))) y
        (a.toContinuousLinearMap ∘L (L : E →L[ℝ] V) ∘L D) :=
      a.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp y (h1.comp y hDσ)
    have h3 (v : E) : (1 / 2 : ℝ) • (L v + a (L (D v))) = L v := by
      rw [ha, hD, ← two_smul ℝ, smul_smul]
      norm_num
    exact ((hx.add h2).const_smul (1 / 2 : ℝ)).congr_mfderiv (ContinuousLinearMap.ext h3)
  have hxs : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, V) ∞ x z := by
    filter_upwards [chart_source_mem_nhds H y] with z hz
    have h1 : ContDiff ℝ ∞ fun e : E => L (e - extChartAt I y y) :=
      L.contDiff.comp (contDiff_id.sub contDiff_const)
    exact h1.contMDiff.contMDiffAt.comp z (contMDiffAt_extChartAt' hz)
  have hfs : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, V) ∞ f z := by
    have h1 : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, V) ∞ x (σ z) :=
      hσc.eventually (by rwa [hy])
    filter_upwards [hxs, h1, hσ] with z h2 h3 h4
    have h5 : ContDiff ℝ ∞ fun p : V × V => (1 / 2 : ℝ) • (p.1 + a p.2) :=
      contDiff_const.smul (contDiff_fst.add (a.toContinuousLinearMap.contDiff.comp contDiff_snd))
    exact h5.contMDiff.contMDiffAt.comp z (h2.prodMk_space (h3.comp z h4))
  obtain ⟨Φ, hyΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint hfs (by rw [hf.mfderiv]; exact L.bijective)
  let φ := Φ.toOpenPartialHomeomorph
  have hφf : EqOn f φ φ.source := hΦ
  have hφy : φ y = 0 := by
    rw [← hφf hyΦ]
    simp [f, hy, hxy]
  let P : Set N := {u | u ∈ O ∧ σ u ∈ φ.source ∧ σ (σ u) = u}
  have hP : P ∈ 𝓝 y := by
    filter_upwards [hO, hσσ, hσc.preimage_mem_nhds (by
      rw [hy]; exact φ.open_source.mem_nhds hyΦ)] with u h1 h2 h3 using ⟨h1, h3, h2⟩
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, ball (0 : V) ρ ⊆ φ.target ∩ φ.symm ⁻¹' P := by
    refine Metric.mem_nhds_iff.1 (inter_mem ?_ ?_)
    · exact φ.open_target.mem_nhds (hφy ▸ φ.map_source hyΦ)
    · have h := φ.symm.continuousAt (x := 0) (hφy ▸ φ.map_source hyΦ)
      refine h.preimage_mem_nhds ?_
      rwa [← hφy, φ.left_inv hyΦ]
  have hmem (u : N) : u ∈ ((φ.symm.restrOpen (ball 0 ρ) isOpen_ball).symm).source ↔
      u ∈ φ.source ∧ φ u ∈ ball (0 : V) ρ := by
    simp
  have htarget : ((φ.symm.restrOpen (ball 0 ρ) isOpen_ball).symm).target = ball (0 : V) ρ := by
    simpa using (subset_inter_iff.1 hball).1
  have hPu {u : N} (hu : u ∈ φ.source ∧ φ u ∈ ball (0 : V) ρ) : u ∈ P := by
    have h := (hball hu.2).2
    rwa [mem_preimage, φ.left_inv hu.1] at h
  refine ⟨(φ.symm.restrOpen (ball 0 ρ) isOpen_ball).symm, ρ, fun u hu => (hPu ((hmem u).1 hu)).1,
    (hmem y).2 ⟨hyΦ, hφy ▸ mem_ball_self hρ⟩, hφy, htarget, ?_, ?_, fun u hu => ?_⟩
  · exact Φ.contMDiffOn_toFun.mono fun u hu => ((hmem u).1 hu).1
  · rw [htarget]
    exact Φ.contMDiffOn_invFun.mono fun v hv => (hball hv).1
  · have hu' := (hmem u).1 hu
    have h := hPu hu'
    have key : φ (σ u) = a (φ u) := by
      rw [← hφf hu'.1, ← hφf h.2.1]
      change (1 / 2 : ℝ) • (x (σ u) + a (x (σ (σ u)))) = a ((1 / 2 : ℝ) • (x u + a (x (σ u))))
      rw [h.2.2, map_smul, map_add, haa, add_comm]
    refine ⟨(hmem _).2 ⟨h.2.1, ?_⟩, key⟩
    rw [key, mem_ball_zero_iff, a.norm_map]
    exact mem_ball_zero_iff.1 hu'.2

end FurtherProofs.Orbifold
