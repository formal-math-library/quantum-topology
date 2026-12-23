/-
A fan which runs through the two ends of a neck along its lines.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Frame
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanLocal
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NeckPush

/-!
# Fans in the ends of a neck

Before a handle is attached the fan of the handlebody runs through the two ends of its neck. When it
runs along the lines of the neck, the push into the handle carries it to a fan which reaches the two
sides of the middle disc along these lines.

## Main definitions

* `RunsInNeck φ Θ k x r s`: the fan `Θ` runs along the lines of the neck in the chart `φ`.

## Main results

* `RunsInNeck.exists_eq`: the points of the half space which go to the neck.
* `RunsInNeck.exists_fanVelocity_eq`: the velocity of the pushed fan.
-/

open Set Filter Kuperberg Metric Manifold3.KKT
open IsPresentedFraming (fanVelocity)
open scoped ContDiff Topology Manifold

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The signs of the two ends of a neck. -/
def neckSide : Fin 2 → ℝ := ![1, -1]

theorem neckSide_eq (i : Fin 2) : neckSide i = 1 ∨ neckSide i = -1 := by
  fin_cases i <;> simp [neckSide]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The map `Θ` of the lower half space runs through the two ends of the neck in the chart `φ`: the
maps `k i` straighten the surfaces of the ends and send the vertical lines to the lines of the neck,
and they are `Θ` in two half balls around points of the boundary plane. They cover the part of the
ends which is not farther than `s` from the surface. -/
structure RunsInNeck (φ : OpenPartialHomeomorph M VecThree) (Θ : VecThree → M)
    (k : Fin 2 → VecThree → VecThree) (x : Fin 2 → VecThree) (r s : ℝ) : Prop where
  pos : 0 < r
  plane : ∀ i, x i 2 = 0
  smooth : ∀ i, ContDiff ℝ ∞ (k i)
  det_pos : ∀ i v, 0 < (fderiv ℝ (k i) v).det
  sign_eq : ∀ i v, SignType.sign (neckCut (k i v)) = SignType.sign (v 2)
  side : ∀ i v, 0 < neckSide i * k i v 2
  mem_box : ∀ i v, k i v ∈ neckBox
  line : ∀ i v, ‖v‖ ≤ 1 → ∃ c : ℝ, 0 < c ∧
    fderiv ℝ (k i) v (EuclideanSpace.single 2 1) = -c • neckLine (neckSide i) (k i v)
  apply_eq : ∀ i v, ‖v‖ ≤ 1 → v 2 ≤ 0 → Θ (x i + r • v) = φ.symm (k i v)
  cover : ∀ q ∈ neckCore s, neckCut q ≤ 0 → ∃ i, q ∈ k i '' ball 0 1

namespace RunsInNeck

variable {h h' : M → ℝ} {φ : OpenPartialHomeomorph M VecThree} {Θ : VecThree → M}
  {k : Fin 2 → VecThree → VecThree} {x : Fin 2 → VecThree} {r s : ℝ}
  {J : VecThree → VecThree}

/-- The ends of the neck in the manifold contain neighbourhoods of their points. -/
theorem image_mem_nhds (hk : RunsInNeck φ Θ k x r s) (hφ : IsNeckChart h h' φ) (i : Fin 2)
    {w : VecThree} {O : Set VecThree} (hO : O ∈ 𝓝 w) :
    (φ.symm ∘ k i) '' O ∈ 𝓝 (φ.symm (k i w)) := by
  have h1 : map (k i) (𝓝 w) = 𝓝 (k i w) := by
    refine Manifold.map_nhds_eq_of_bijective_mfderiv ((hk.smooth i).contMDiff.contMDiffAt.of_le
      (by simp)) ?_
    rw [mfderiv_eq_fderiv]
    exact bijective_of_det_pos (hk.det_pos i w)
  rw [image_comp]
  exact φ.symm.image_mem_nhds (hφ.subset_target (hk.mem_box i w)) (h1 ▸ image_mem_map hO)

/-- **The points of the half space which go to the neck** are in the two half balls. -/
theorem exists_eq [T2Space M] (hk : RunsInNeck φ Θ k x r s) (hφ : IsNeckChart h h' φ)
    (hc : ContinuousOn Θ {v | v 2 ≤ 0}) (hinj : InjOn Θ {v | v 2 < 0})
    (hneg : ∀ v, v 2 < 0 → h (Θ v) < 0) {v q : VecThree} (hv : v 2 ≤ 0) (hq : q ∈ neckCore s)
    (hq0 : neckCut q ≤ 0) (hvq : Θ v = φ.symm q) :
    ∃ i w, ‖w‖ < 1 ∧ w 2 ≤ 0 ∧ k i w = q ∧ v = x i + r • w := by
  obtain ⟨i, w, hw, rfl⟩ := hk.cover q hq hq0
  refine ⟨i, w, mem_ball_zero_iff.1 hw, ?_, rfl, eq_of_apply_eq (κ := φ.symm ∘ k i) hc hinj hk.pos
    (hk.plane i) (hk.apply_eq i) (fun O hO => hk.image_mem_nhds hφ i hO) (fun v w hv he => ?_) hv
      (mem_ball_zero_iff.1 hw) hvq⟩
  · rwa [← sign_nonpos_iff, ← hk.sign_eq i, sign_nonpos_iff]
  · have h1 := hneg v hv
    rw [he, Function.comp_apply, hφ.apply_neg_iff (hk.mem_box i w)] at h1
    rwa [← sign_eq_neg_one_iff, ← hk.sign_eq i, sign_eq_neg_one_iff]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The points of the half balls below the surface go below the surface. -/
theorem neckCut_neg (hk : RunsInNeck φ Θ k x r s) (i : Fin 2) {w : VecThree} (hw : w 2 < 0) :
    neckCut (k i w) < 0 := by
  rwa [← sign_eq_neg_one_iff, hk.sign_eq i, sign_eq_neg_one_iff]

/-- The pushed fan in the half balls. -/
theorem neckPush_comp_eventuallyEq (hk : RunsInNeck φ Θ k x r s) (hφ : IsNeckChart h h' φ)
    (i : Fin 2) {w : VecThree} (hw : ‖w‖ < 1) :
    ∀ᶠ v in 𝓝 (x i + r • w), v 2 ≤ 0 → neckPush φ J (Θ v) =
      φ.symm (J (k i (r⁻¹ • (v - x i)))) := by
  have hA : Continuous fun v : VecThree => r⁻¹ • (v - x i) := by fun_prop
  have hr := hk.pos
  have hAw : r⁻¹ • (x i + r • w - x i) = w := by
    rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  have h1 : ∀ᶠ v in 𝓝 (x i + r • w), ‖r⁻¹ • (v - x i)‖ < 1 :=
    hA.norm.continuousAt (gt_mem_nhds (by rwa [hAw]))
  filter_upwards [h1] with v hv hv2
  have h2 : v = x i + r • (r⁻¹ • (v - x i)) := by
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  have h3 : (r⁻¹ • (v - x i)) 2 = r⁻¹ * v 2 := by simp [hk.plane i]
  have h4 := hk.apply_eq i _ hv.le (h3.trans_le (mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.2 hr.le) hv2))
  rw [← h2] at h4
  rw [h4, hφ.neckPush_apply (hk.mem_box i _)]

/-- **The velocity of the pushed fan** is a negative multiple of the direction of the lines of the
neck. -/
theorem exists_fanVelocity_eq [IsManifold (𝓡 3) ∞ M] (hk : RunsInNeck φ Θ k x r s)
    (hφ : IsNeckChart h h' φ) (hJ : IsNeckSqueeze s J) (hs : 0 < s)
    (G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (i : Fin 2) {w : VecThree} (hw : ‖w‖ < 1)
    (hw2 : w 2 < 0) : ∃ m : ℝ, 0 < m ∧ fanVelocity G (neckPush φ J ∘ Θ) (x i + r • w) =
      -m • ((G (φ.symm (J (k i w)))).symm (mfderiv (𝓡 3) (𝓡 3) φ.symm (J (k i w))
        (neckLine (neckSide i) (J (k i w)))) : VecThree) := by
  have hq := hk.neckCut_neg i hw2
  have hb := hk.mem_box i w
  have hr := hk.pos
  have hAw : r⁻¹ • (x i + r • w - x i) = w := by
    rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  obtain ⟨c, hc, hline⟩ := hk.line i w hw.le
  obtain ⟨c', hc', hline'⟩ := (hJ.line _ (neckSide_eq i) _ (hk.side i w) hq).2 hb.2
  have he : neckPush φ J ∘ Θ =ᶠ[𝓝 (x i + r • w)]
      fun v => φ.symm (J (k i (r⁻¹ • (v - x i)))) := by
    have h2 : Continuous fun v : VecThree => v 2 := by fun_prop
    have h3 : (x i + r • w) 2 < 0 := by
      have : (x i + r • w) 2 = r * w 2 := by simp [hk.plane i]
      exact this.trans_lt (mul_neg_of_pos_of_neg hr hw2)
    filter_upwards [hk.neckPush_comp_eventuallyEq hφ (J := J) i hw,
      h2.continuousAt (gt_mem_nhds h3)] with v h4 h5 using h4 (le_of_lt h5)
  refine ⟨r⁻¹ * c * c', by positivity, ?_⟩
  have hd : HasMFDerivAt (𝓡 3) (𝓡 3) (neckPush φ J ∘ Θ) (x i + r • w)
      ((mfderiv (𝓡 3) (𝓡 3) φ.symm (J (k i w)) : VecThree →L[ℝ] VecThree).comp
        ((fderiv ℝ J (k i w)).comp ((fderiv ℝ (k i) w).comp (r⁻¹ • .id ℝ VecThree)))) := by
    have h1 : HasFDerivAt (fun v : VecThree => r⁻¹ • (v - x i)) (r⁻¹ • .id ℝ VecThree)
        (x i + r • w) := ((hasFDerivAt_id (x i + r • w)).sub_const (x i)).const_smul r⁻¹
    have h2 : HasFDerivAt (k i) (fderiv ℝ (k i) w) (r⁻¹ • (x i + r • w - x i)) := by
      rw [hAw]
      exact ((hk.smooth i).differentiable (by simp) w).hasFDerivAt
    have h3 : HasFDerivAt J (fderiv ℝ J (k i w)) (k i (r⁻¹ • (x i + r • w - x i))) := by
      rw [hAw]
      exact ((hJ.smooth _ hq).1.differentiableAt (by simp)).hasFDerivAt
    have h4 : ∀ q, q = J (k i w) → HasMFDerivAt (𝓡 3) (𝓡 3) φ.symm q
        (mfderiv (𝓡 3) (𝓡 3) φ.symm (J (k i w)) : VecThree →L[ℝ] VecThree) := by
      rintro _ rfl
      have h5 := contMDiffOn_symm_of_mem_maximalAtlas hφ.mem_maximalAtlas
      exact ((h5.contMDiffAt (φ.open_target.mem_nhds (hφ.subset_target
        (hJ.mem_neckBox hs hq.le hb)))).mdifferentiableAt (by simp)).hasMFDerivAt
    have h5 := h2.comp (f := fun v => r⁻¹ • (v - x i)) (x i + r • w) h1
    have h6 := h3.comp (f := fun v => k i (r⁻¹ • (v - x i))) (x i + r • w) h5
    exact ((h4 _ (by simp only [Function.comp_apply, hAw])).comp (x i + r • w)
      h6.hasMFDerivAt).congr_of_eventuallyEq he
  have h1 : (mfderiv (𝓡 3) (𝓡 3) (neckPush φ J ∘ Θ) (x i + r • w) (EuclideanSpace.single 2 1) :
      VecThree) = -(r⁻¹ * c * c') • (mfderiv (𝓡 3) (𝓡 3) φ.symm (J (k i w))
        (neckLine (neckSide i) (J (k i w))) : VecThree) := by
    have h2 : ∀ L : VecThree →L[ℝ] VecThree, L (fderiv ℝ J (k i w) (fderiv ℝ (k i) w
        (r⁻¹ • EuclideanSpace.single 2 1))) = -(r⁻¹ * c * c') • L
          (neckLine (neckSide i) (J (k i w))) := fun L => by
      simp only [map_smul, hline, hline', smul_smul]
      congr 1
      ring
    rw [hd.mfderiv]
    exact h2 _
  have h2 : ∀ p p' : M, p = p' → ∀ u u' : VecThree, u = -(r⁻¹ * c * c') • u' →
      ((G p).symm u : VecThree) = -(r⁻¹ * c * c') • ((G p').symm u' : VecThree) := by
    rintro p _ rfl u u' rfl
    exact map_smul (G p).symm _ _
  exact h2 _ _ (he.self_of_nhds.trans (by simp only [hAw])) _ _ h1

end RunsInNeck

end FurtherProofs.KuperbergFramed

end
