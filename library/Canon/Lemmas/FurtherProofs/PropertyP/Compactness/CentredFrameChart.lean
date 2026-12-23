/-
Charts of a framed manifold with given coordinates.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FrameChart

/-!
# Adapted charts with given coordinates

Coordinates of a framed manifold which are zero at a point, and whose differential maps the frame
there to the standard basis, are the inverse of an adapted chart on each small ball.

## Main results

* `FurtherProofs.PropertyP.continuousAt_frameCoeff`: the frame in coordinates is continuous.
* `FurtherProofs.PropertyP.exists_isFrameChart_of_mfderiv`: the chart.
-/

open scoped ContDiff Quaternion Topology
open Set Manifold Metric Filter

namespace FurtherProofs.PropertyP

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {e : Fin n → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- The frame in smooth coordinates is continuous. -/
theorem continuousAt_frameCoeff [BoundarylessManifold I M] {p : Space n → M} {W : Set (Space n)}
    (hW : IsOpen W) (hp : ContMDiffOn 𝓘(ℝ, Space n) I ∞ p W) {z : Space n} (hz : z ∈ W) :
    ContinuousAt (frameCoeff he p) z := by
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  have h := (contDiffOn_formPullback (he := he) hW hp
    (A := fun k _ => if k = i then (1 : ℍ[ℝ]) else 0) fun k => contMDiff_const).contDiffAt
      (hW.mem_nhds hz)
  have h2 : (fun y => frameCoeff he p y i j) = fun y => (formPullback he p
      (fun k _ => if k = i then (1 : ℍ[ℝ]) else 0) y (EuclideanSpace.single j 1)).re :=
    funext fun y => by
      rw [formPullback_apply]
      simp [frameCoeff]
  rw [h2]
  exact Quaternion.continuous_re.continuousAt.comp
    (h.continuousAt.clm_apply (continuousAt_const (y := EuclideanSpace.single j 1)))

/-- **Adapted charts with given coordinates.** -/
theorem exists_isFrameChart_of_mfderiv [BoundarylessManifold I M]
    (he : IsLocalFrameOn I E ∞ e univ) {r : M → Space n} {x₀ : M}
    (hr : ∀ᶠ x in 𝓝 x₀, ContMDiffAt I 𝓘(ℝ, Space n) ∞ r x) (h0 : r x₀ = 0)
    (h1 : ∀ i, mfderiv I 𝓘(ℝ, Space n) r x₀ (e i x₀) = EuclideanSpace.single i (1 : ℝ)) {θ : ℝ}
    (hθ : 0 < θ) : ∃ p : Space n → M, p 0 = x₀ ∧ (∀ᶠ x in 𝓝 x₀, p (r x) = x) ∧
      ∀ᶠ R in 𝓝[>] 0, IsFrameChart he p r R θ := by
  let b : Module.Basis (Fin n) ℝ E := he.toBasisAt (mem_univ x₀)
  let L : E ≃ₗ[ℝ] Space n := b.equiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Equiv.refl _)
  let D : E →L[ℝ] Space n := mfderiv I 𝓘(ℝ, Space n) r x₀
  have hD : (D : E →ₗ[ℝ] Space n) = L := b.ext fun i => by
    refine (congrArg D (he.toBasisAt_coe (mem_univ x₀) i)).trans ((h1 i).trans ?_)
    simp [L]
    rfl
  have hbij : Function.Bijective D := by
    rw [show ⇑D = L from congrArg DFunLike.coe hD]
    exact L.bijective
  obtain ⟨Φ, hx, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hr hbij
  obtain ⟨p, hp⟩ : ∃ p, p = Φ.invFun := ⟨_, rfl⟩
  have hpc := hp ▸ Φ.contMDiffOn_invFun
  have hpr {x : M} (hx : x ∈ Φ.source) : p (r x) = x := by
    rw [hΦ hx, hp]
    exact Φ.left_inv' hx
  have hps {z : Space n} (hz : z ∈ Φ.target) : p z ∈ Φ.source := hp ▸ Φ.map_target' hz
  have hrp {z : Space n} (hz : z ∈ Φ.target) : r (p z) = z := by
    rw [hΦ (hps hz), hp]
    exact Φ.right_inv' hz
  have h0Φ : (0 : Space n) ∈ Φ.target := by
    rw [← h0, hΦ hx]
    exact Φ.map_source' hx
  have hp0 : p 0 = x₀ := by rw [← h0, hpr hx]
  have hsmooth : ContMDiffAt 𝓘(ℝ, Space n) I ∞ p 0 := hpc.contMDiffAt (Φ.open_target.mem_nhds h0Φ)
  have hcoeff : frameCoeff he p 0 = 1 := by
    have h2 := mfderiv_comp x₀ (g := p) (h0 ▸ hsmooth.mdifferentiableAt (by simp))
      (hr.self_of_nhds.mdifferentiableAt (by simp))
    have h3 : p ∘ r =ᶠ[𝓝 x₀] id := by
      filter_upwards [Φ.open_source.mem_nhds hx] with x hx using hpr hx
    rw [h3.mfderiv_eq, mfderiv_id] at h2
    ext i j
    have key (x : M) (w : TangentSpace I x) (hx : x = x₀) (hw : (w : E) = e j x₀) :
        he.coeff i x w = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      subst hx
      have h4 := Manifold.ofFrame_apply_frame he (fun k _ => if k = i then (1 : ℝ) else 0) j x
      rw [Manifold.ofFrame_apply] at h4
      rw [show w = e j x from hw]
      simpa [Matrix.one_apply, eq_comm] using h4
    refine key _ _ hp0 ?_
    have h4 := DFunLike.congr_fun h2 (e j x₀)
    rw [ContinuousLinearMap.comp_apply, h1] at h4
    exact (congrArg (fun z => (mfderiv 𝓘(ℝ, Space n) I p z (EuclideanSpace.single j 1) : E))
      h0).symm.trans h4.symm
  have hc := continuousAt_frameCoeff (he := he) Φ.open_target hpc h0Φ
  refine ⟨p, hp0, ?_, ?_⟩
  · filter_upwards [Φ.open_source.mem_nhds hx] with x hx using hpr hx
  have hev : ∀ᶠ z in 𝓝 (0 : Space n), z ∈ Φ.target ∧ p z ∈ (chartAt H x₀).source ∧
      (∀ i j, |frameCoeff he p z i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ θ) ∧
        |(frameCoeff he p z).det - 1| ≤ 1 / 2 := by
    refine (Φ.open_target.eventually_mem h0Φ).and ((hsmooth.continuousAt.eventually
      (by rw [hp0]; exact (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))).and
        ((eventually_all.2 fun i => eventually_all.2 fun j => ?_).and ?_))
    · have h := (((continuousAt_pi.1 (continuousAt_pi.1 hc i) j).sub
        (continuousAt_const (y := (1 : Matrix (Fin n) (Fin n) ℝ) i j))).abs)
      refine (h.eventually_lt_const (u := θ) ?_).mono fun y hy => hy.le
      simpa [hcoeff] using hθ
    · have h := ((continuous_id.matrix_det.continuousAt.comp hc).sub
        (continuousAt_const (y := (1 : ℝ)))).abs
      refine (h.eventually_lt_const (u := 1 / 2) ?_).mono fun y hy => hy.le
      simp [hcoeff]
  obtain ⟨R₀, hR₀, hball⟩ := Metric.mem_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT hR₀] with R hR
  have hb (z : Space n) (hz : z ∈ ball 0 R) := hball (ball_subset_ball hR.2.le hz)
  have hsub : p '' ball 0 R ⊆ Φ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact hps (hb z hz).1
  refine ⟨hR.1, hpc.mono fun z hz => (hb z hz).1,
    (Φ.contMDiffOn_toFun.mono hsub).congr fun x hx => hΦ (hsub hx), ?_,
    fun z hz => hrp (hb z hz).1, ⟨x₀, ?_⟩, fun z hz => (hb z hz).2.2.1, fun z hz => (hb z hz).2.2.2⟩
  · rw [hp]
    exact Φ.toOpenPartialHomeomorph.symm.isOpen_image_of_subset_source isOpen_ball
      fun z hz => (hb z hz).1
  · rintro _ ⟨z, hz, rfl⟩
    exact (hb z hz).2.1

end FurtherProofs.PropertyP
