/-
The pushed fan in the neck of a handle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanCurve
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NeckFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NeckLine

/-!
# The fan in the neck

A frame which is constant in the chart of a neck, with the second coordinate direction as its first
vector, does not point against the fan which is pushed into the neck. The fan arrives at the wall of
the neck along the normal, and at the middle disc from both sides.
-/

open Set Filter Kuperberg Metric Manifold3.KKT Manifold
open IsPresentedFraming (fanVelocity planeVelocity)
open scoped ContDiff Topology Manifold

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h h' : M → ℝ}
  {φ : OpenPartialHomeomorph M VecThree} {Θ : VecThree → M} {k : Fin 2 → VecThree → VecThree}
  {x : Fin 2 → VecThree} {r s : ℝ} {J : VecThree → VecThree}
  {G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The frame `G` is constant in the chart `φ` on the set `K`: its first vector is the second
coordinate direction. -/
def IsChartFrame (φ : OpenPartialHomeomorph M VecThree) (K : Set VecThree)
    (G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) : Prop :=
  ∀ q ∈ K, ∀ v : VecThree,
    G (φ.symm q) v = mfderiv (𝓡 3) (𝓡 3) φ.symm q (!₂[v 2, v 0, v 1] : VecThree)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The components of a vector in this frame. -/
theorem IsChartFrame.symm_apply {K : Set VecThree} (hG : IsChartFrame φ K G) {q : VecThree}
    (hq : q ∈ K) (u : VecThree) :
    ((G (φ.symm q)).symm (mfderiv (𝓡 3) (𝓡 3) φ.symm q u) : VecThree) = !₂[u 1, u 2, u 0] := by
  have h1 : u = !₂[(!₂[u 1, u 2, u 0] : VecThree) 2, (!₂[u 1, u 2, u 0] : VecThree) 0,
      (!₂[u 1, u 2, u 0] : VecThree) 1] := by
    ext i
    fin_cases i <;> rfl
  rw [LinearEquiv.symm_apply_eq, hG q hq]
  exact congrArg (mfderiv (𝓡 3) (𝓡 3) φ.symm q : VecThree → VecThree) h1

/-- The point to which a point of the core is pushed is in the core. -/
theorem IsNeckSqueeze.mem_neckCore (hJ : IsNeckSqueeze s J) (hs : 0 < s) {q : VecThree}
    (hq : q ∈ neckCore s) (hq0 : neckCut q ≤ 0) : J q ∈ neckCore s :=
  (hJ.eq_or_mem_neckCore hs hq0).elim (fun h => h.symm ▸ hq) id

/-- The height in the core is less than one. -/
theorem mul_le_one_of_mem_neckCore {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {q : VecThree}
    (hq : q ∈ neckCore s) : ε * q 2 ≤ 1 := by
  have h1 := abs_le.1 hq.2.2
  rcases hε with rfl | rfl <;> linarith [h1.1, h1.2]

/-- Permuted coordinates. -/
theorem norm_rotated (u : VecThree) : ‖(!₂[u 1, u 2, u 0] : VecThree)‖ = ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  congr 1
  simp
  ring

/-- **The frame does not point against the pushed fan** in the neck. -/
theorem RunsInNeck.lt_norm_fanVelocity [T2Space M] (hk : RunsInNeck φ Θ k x r s)
    (hφ : IsNeckChart h h' φ) (hJ : IsNeckSqueeze s J) (hs : 0 < s)
    (hG : IsChartFrame φ (neckCore s) G) (hc : ContinuousOn Θ {v | v 2 ≤ 0})
    (hinj : InjOn Θ {v | v 2 < 0})
    (hneg : ∀ v, v 2 < 0 → h (Θ v) < 0) {v : VecThree} (hv : v 2 < 0)
    (hvc : Θ v ∈ φ.symm '' neckCore s) :
    -1 * fanVelocity G (neckPush φ J ∘ Θ) v 0 < ‖fanVelocity G (neckPush φ J ∘ Θ) v‖ := by
  obtain ⟨q, hq, hqv⟩ := hvc
  have hqb := neckCore_subset s hq
  have hq0 : neckCut q < 0 := (hφ.apply_neg_iff hqb).1 (hqv ▸ hneg v hv)
  obtain ⟨i, w, hw, hw2, rfl, rfl⟩ := hk.exists_eq hφ hc hinj hneg hv.le hq hq0.le hqv.symm
  have hw2' : w 2 < 0 := by rwa [← sign_eq_neg_one_iff, ← hk.sign_eq i, sign_eq_neg_one_iff]
  obtain ⟨m, hm, he⟩ := hk.exists_fanVelocity_eq hφ hJ hs G i hw hw2'
  have hJq := hJ.mem_neckCore hs hq hq0.le
  have h1 : J (k i w) ∈ {q | neck q < 0 ∧ q 2 ≠ 0} := hJ.image ▸ mem_image_of_mem J hq0
  have h2 := (hJ.line _ (neckSide_eq i) _ (hk.side i w) hq0).1
  rw [hG.symm_apply hJq] at he
  rw [he, norm_smul, norm_neg, Real.norm_of_nonneg hm.le, norm_rotated]
  have h3 := neckLine_one_lt_norm (neckSide_eq i) h1.1.le h2.le
    (mul_le_one_of_mem_neckCore (neckSide_eq i) hJq) (q := J (k i w)) (by
    intro h
    exact h1.2 (by rw [h]; rfl))
  have h4 : (-m • (!₂[neckLine (neckSide i) (J (k i w)) 1, neckLine (neckSide i) (J (k i w)) 2,
      neckLine (neckSide i) (J (k i w)) 0] : VecThree)) 0 =
        -m * neckLine (neckSide i) (J (k i w)) 1 := rfl
  rw [h4]
  nlinarith

/-- The direction of the lines of the neck, read in a framing, is continuous. -/
theorem continuousAt_neckLine (hφ : IsNeckChart h h' φ) (hG : IsFraming o G) (ε : ℝ) {q : VecThree}
    (hq : q ∈ neckBox) : ContinuousAt (fun q => ((G (φ.symm q)).symm
      (mfderiv (𝓡 3) (𝓡 3) φ.symm q (neckLine ε q)) : VecThree)) q := by
  have h1 := continuousAt_tangentMap (I := 𝓡 3) (I' := 𝓡 3) (f := φ.symm)
    (p := ⟨q, neckLine ε q⟩) (((contMDiffOn_symm_of_mem_maximalAtlas
      hφ.mem_maximalAtlas).contMDiffAt (φ.open_target.mem_nhds (hφ.subset_target hq))).of_le
        (by simp))
  have h2 : Continuous fun q : VecThree => (⟨q, neckLine ε q⟩ : TangentBundle (𝓡 3) VecThree) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
      (continuous_id.prodMk (contDiff_neckLine ε).continuous)
  exact hG.continuous_symm.continuousAt.comp (h1.comp (f := fun q : VecThree =>
    (⟨q, neckLine ε q⟩ : TangentBundle (𝓡 3) VecThree)) h2.continuousAt)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The points of the neck to which the pushed fan sends the points of the half balls. -/
theorem RunsInNeck.tendsto_neckPoint (hk : RunsInNeck φ Θ k x r s) (hJ : IsNeckSqueeze s J)
    {i : Fin 2} {w : VecThree} (hw2 : w 2 = 0) :
    (∀ v : VecThree, 0 < -1 * v 2 → (r⁻¹ • (v - x i)) 2 < 0) ∧
      Tendsto (fun v : VecThree => J (k i (r⁻¹ • (v - x i))))
        (𝓝[{v | 0 < -1 * v 2}] (x i + r • w)) (𝓝 (J (k i w))) := by
  have hq0 : neckCut (k i w) = 0 := by
    rw [← sign_eq_zero_iff, hk.sign_eq i, sign_eq_zero_iff, hw2]
  have hr := hk.pos
  have hA : Continuous fun v : VecThree => r⁻¹ • (v - x i) := by fun_prop
  have hA2 : ∀ v : VecThree, 0 < -1 * v 2 → (r⁻¹ • (v - x i)) 2 < 0 := fun v hv => by
    have h3 : (r⁻¹ • (v - x i)) 2 = r⁻¹ * v 2 := by simp [hk.plane i]
    rw [h3]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hr) (by linarith)
  refine ⟨hA2, Tendsto.comp (hJ.continuousOn _ hq0.le) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)⟩
  · have h1 := ((hk.smooth i).continuous.comp hA).tendsto (x i + r • w)
    simp only [Function.comp_apply, add_sub_cancel_left, inv_smul_smul₀ hr.ne'] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact (hk.neckCut_neg i (hA2 v hv)).le

/-- **The pushed fan arrives** in the neck along its lines. -/
theorem RunsInNeck.tendsto_fanVelocity (hk : RunsInNeck φ Θ k x r s)
    (hφ : IsNeckChart h h' φ) (hJ : IsNeckSqueeze s J) (hs : 0 < s) (hG : IsFraming o G)
    (hGc : IsChartFrame φ (neckCore s) G) {i : Fin 2} {w : VecThree} (hw : ‖w‖ < 1) (hw2 : w 2 = 0)
    (hq : k i w ∈ neckCore s) (hL : neckLine (neckSide i) (J (k i w)) ≠ 0) :
    Tendsto (fun v => ‖fanVelocity G (neckPush φ J ∘ Θ) v‖⁻¹ •
        fanVelocity G (neckPush φ J ∘ Θ) v) (𝓝[{v | 0 < -1 * v 2}] (x i + r • w))
      (𝓝 (-‖neckLine (neckSide i) (J (k i w))‖⁻¹ • !₂[neckLine (neckSide i) (J (k i w)) 1,
        neckLine (neckSide i) (J (k i w)) 2, neckLine (neckSide i) (J (k i w)) 0])) := by
  have hq0 : neckCut (k i w) = 0 := by
    rw [← sign_eq_zero_iff, hk.sign_eq i, sign_eq_zero_iff, hw2]
  have hJq := hJ.mem_neckCore hs hq hq0.le
  set U : VecThree → VecThree := fun q => (G (φ.symm q)).symm
    (mfderiv (𝓡 3) (𝓡 3) φ.symm q (neckLine (neckSide i) q)) with hU
  have hUc : ContinuousAt U (J (k i w)) :=
    continuousAt_neckLine hφ hG _ (neckCore_subset s hJq)
  have hUJ : U (J (k i w)) = !₂[neckLine (neckSide i) (J (k i w)) 1,
      neckLine (neckSide i) (J (k i w)) 2, neckLine (neckSide i) (J (k i w)) 0] :=
    hGc.symm_apply hJq _
  have hr := hk.pos
  have hA : Continuous fun v : VecThree => r⁻¹ • (v - x i) := by fun_prop
  have hAw : r⁻¹ • (x i + r • w - x i) = w := by
    rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  obtain ⟨hA2, h1⟩ := hk.tendsto_neckPoint hJ (i := i) hw2
  have h2 : Tendsto (fun v : VecThree => -‖U (J (k i (r⁻¹ • (v - x i))))‖⁻¹ •
      U (J (k i (r⁻¹ • (v - x i))))) (𝓝[{v | 0 < -1 * v 2}] (x i + r • w))
      (𝓝 (-‖U (J (k i w))‖⁻¹ • U (J (k i w)))) := by
    have h3 := hUc.tendsto.comp h1
    exact (h3.norm.inv₀ (by rwa [hUJ, norm_rotated, norm_ne_zero_iff])).neg.smul h3
  rw [hUJ, norm_rotated] at h2
  refine h2.congr' ?_
  have h3 : ∀ᶠ v in 𝓝 (x i + r • w), ‖r⁻¹ • (v - x i)‖ < 1 :=
    hA.norm.continuousAt (gt_mem_nhds (by rwa [hAw]))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h3] with v hv hv1
  obtain ⟨m, hm, he⟩ := hk.exists_fanVelocity_eq hφ hJ hs G i hv1 (hA2 v hv)
  rw [smul_inv_smul₀ hr.ne', add_sub_cancel] at he
  have h4 : fanVelocity G (neckPush φ J ∘ Θ) v = -m • U (J (k i (r⁻¹ • (v - x i)))) := he
  rw [h4, norm_smul, norm_neg, Real.norm_of_nonneg hm.le, smul_smul, mul_inv]
  congr 1
  field_simp

end FurtherProofs.KuperbergFramed

end
