/-
The pushed fan at the wall and at the middle disc of a neck.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Handle.NeckArrival

/-!
# The fan at the wall and at the middle disc of a neck

The fan which is pushed into a neck arrives at the wall along the normal, and it is transverse to
the middle disc.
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

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The lines of the neck are orthogonal to the curves in its wall**, in a frame which is constant
in the chart. -/
theorem inner_neckLine_eq_zero (hφ : IsNeckChart h h' φ) (hG : IsChartFrame φ (neckCore s) G)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {q : VecThree} (hq : q ∈ neckCore s) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) (hc' : ∀ t, h' (c t) = 0) (hc0 : c 0 = φ.symm q) :
    inner ℝ (!₂[neckLine ε q 1, neckLine ε q 2, neckLine ε q 0] : VecThree)
      ((G (φ.symm q)).symm (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ))) = 0 := by
  have hqb := neckCore_subset s hq
  have hqt := hφ.subset_target hqb
  have hneck : ∀ᶠ t in 𝓝 0, neck (φ (c t)) = 0 := by
    have h1 := hφ.image_neckBox_mem_nhds (mem_image_of_mem φ.symm hq)
    filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds (hc0.symm ▸ h1)] with t ht
    obtain ⟨q', hq', he⟩ := ht
    have h2 := hφ.sign_neck q' hq'
    rw [he, hc' t, sign_zero, eq_comm, sign_eq_zero_iff] at h2
    rwa [← he, φ.right_inv (hφ.subset_target hq')]
  have hφc : φ (c 0) = q := by rw [hc0, φ.right_inv hqt]
  have hcs : c 0 ∈ φ.source := hc0 ▸ φ.map_target hqt
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) φ (c 0) :=
    (((contMDiffOn_of_mem_maximalAtlas hφ.mem_maximalAtlas).contMDiffAt
      (φ.open_source.mem_nhds hcs)).mdifferentiableAt (by simp))
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) φ.symm q :=
    (((contMDiffOn_symm_of_mem_maximalAtlas hφ.mem_maximalAtlas).contMDiffAt
      (φ.open_target.mem_nhds hqt)).mdifferentiableAt (by simp))
  obtain ⟨D, hD⟩ : ∃ D : ℝ →L[ℝ] VecThree, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (φ ∘ c) 0 D :=
    ⟨_, h1.hasMFDerivAt.comp 0 (hc.mdifferentiableAt (by simp)).hasMFDerivAt⟩
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) c 0
      ((mfderiv (𝓡 3) (𝓡 3) φ.symm q : VecThree →L[ℝ] VecThree).comp D) := by
    have h4 : ∀ q', q' = q → HasMFDerivAt (𝓡 3) (𝓡 3) φ.symm q'
        (mfderiv (𝓡 3) (𝓡 3) φ.symm q : VecThree →L[ℝ] VecThree) := by
      rintro _ rfl
      exact h2.hasMFDerivAt
    refine ((h4 _ hφc).comp 0 hD).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds hcs)] with t ht using (φ.left_inv ht).symm
  have h4 : fderiv ℝ neck q (D 1) = 0 := by
    have h5 : HasFDerivAt neck (fderiv ℝ neck q) ((φ ∘ c) 0) := by
      rw [Function.comp_apply, hφc]
      exact (contDiff_neck.differentiable (by simp) q).hasFDerivAt
    have h6 := (h5.comp 0 hD.hasFDerivAt).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ))
      (by filter_upwards [hneck] with t ht using ht.symm)
    exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (h6.unique (hasFDerivAt_const (0 : ℝ) (0 : ℝ)))
  have h5 : ((G (φ.symm q)).symm (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ)) : VecThree) =
      !₂[D 1 1, D 1 2, D 1 0] := by
    rw [← hG.symm_apply hq (D 1), h3.mfderiv]
    rfl
  have h6 : neck q = 0 := by
    have := hneck.self_of_nhds
    rwa [hφc] at this
  rw [h5, neckLine_of_neck_eq_zero hε h6]
  rw [fderiv_neck] at h4
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  linear_combination (ε * q 2 - 2) * h4

/-- The boundary plane as a set of vectors. -/
def planeVec : EuclideanSpace ℝ (Fin 2) →L[ℝ] VecThree :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p 0, p 1, 0]
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c p => by
        ext i
        fin_cases i <;> simp }

theorem planeVec_apply (p : EuclideanSpace ℝ (Fin 2)) : planeVec p = !₂[p 0, p 1, 0] :=
  rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The plane of the half ball goes to the surface of the end. -/
theorem RunsInNeck.fderiv_neckCut (hk : RunsInNeck φ Θ k x r s) (i : Fin 2) {w u : VecThree}
    (hw : w 2 = 0) (hu : u 2 = 0) : fderiv ℝ neckCut (k i w) (fderiv ℝ (k i) w u) = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => neckCut (k i (w + t • u)))
      (fderiv ℝ neckCut (k i w) (fderiv ℝ (k i) w u)) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => w + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w
    have h3 : HasFDerivAt (k i) (fderiv ℝ (k i) w) (w + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero]
      exact ((hk.smooth i).differentiable (by simp) w).hasFDerivAt
    have h4 : HasFDerivAt neckCut (fderiv ℝ neckCut (k i w)) (k i (w + (0 : ℝ) • u)) := by
      rw [zero_smul, add_zero]
      exact (contDiff_neckCut.differentiable (by simp) _).hasFDerivAt
    exact h4.comp_hasDerivAt 0 (h3.comp_hasDerivAt 0 h2)
  refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_))
  rw [← sign_eq_zero_iff, hk.sign_eq i, sign_eq_zero_iff]
  simp [hw, hu]

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The pushed fan at the middle disc** is smooth along the boundary plane, and transverse to the
disc. -/
theorem RunsInNeck.planeVelocity_eq (hk : RunsInNeck φ Θ k x r s) (hφ : IsNeckChart h h' φ)
    (hJ : IsNeckSqueeze s J) (hs : 0 < s) (hGc : IsChartFrame φ (neckCore s) G) {i : Fin 2}
    {w : VecThree} (hw : ‖w‖ < 1) (hw2 : w 2 = 0) (hq : k i w ∈ neckCore s)
    (hn : neck (J (k i w)) < 0) :
    ContMDiffAt (𝓡 2) (𝓡 3) 1 (fun p : EuclideanSpace ℝ (Fin 2) =>
        (neckPush φ J ∘ Θ) !₂[p 0, p 1, 0]) !₂[(x i + r • w) 0, (x i + r • w) 1] ∧
      ∀ u : EuclideanSpace ℝ (Fin 2),
        planeVelocity G (neckPush φ J ∘ Θ) (x i + r • w) u 1 = 0 ∧
          (planeVelocity G (neckPush φ J ∘ Θ) (x i + r • w) u = 0 → u = 0) := by
  have hq0 : neckCut (k i w) = 0 := by
    rw [← sign_eq_zero_iff, hk.sign_eq i, sign_eq_zero_iff, hw2]
  have hJq := hJ.mem_neckCore hs hq hq0.le
  obtain ⟨J', hJ', hJe, hJd⟩ := hJ.disc _ (neckSide_eq i) _ (hk.side i w) hq0 hn
  have hr := hk.pos
  have hAw : r⁻¹ • (x i + r • w - x i) = w := by
    rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  have hx2 : (x i + r • w) 2 = 0 := by simp [hk.plane i, hw2]
  have hp : planeVec !₂[(x i + r • w) 0, (x i + r • w) 1] = x i + r • w := by
    rw [planeVec_apply]
    ext j
    fin_cases j
    · rfl
    · rfl
    · exact hx2.symm
  have he : (fun p : EuclideanSpace ℝ (Fin 2) => (neckPush φ J ∘ Θ) !₂[p 0, p 1, 0]) =ᶠ[
      𝓝 !₂[(x i + r • w) 0, (x i + r • w) 1]]
        fun p => φ.symm (J' (k i (r⁻¹ • (planeVec p - x i)))) := by
    have h1 := planeVec.continuous.tendsto !₂[(x i + r • w) 0, (x i + r • w) 1]
    rw [hp] at h1
    have h2 : Tendsto (fun p => k i (r⁻¹ • (planeVec p - x i)))
        (𝓝 !₂[(x i + r • w) 0, (x i + r • w) 1]) (𝓝 (k i w)) := by
      have h3 : Continuous fun v : VecThree => k i (r⁻¹ • (v - x i)) :=
        (hk.smooth i).continuous.comp (by fun_prop)
      have h4 := (h3.tendsto (x i + r • w)).comp h1
      rwa [hAw] at h4
    filter_upwards [h1.eventually (hk.neckPush_comp_eventuallyEq hφ (J := J) i hw),
      h2.eventually hJe] with p h3 h4
    have h5 : (r⁻¹ • (planeVec p - x i)) 2 = 0 := by simp [planeVec_apply, hk.plane i]
    rw [← h4 (by rw [← sign_eq_zero_iff, hk.sign_eq i, sign_eq_zero_iff, h5]),
      ← h3 (by simp [planeVec_apply])]
    rfl
  have hJJ : J' (k i w) = J (k i w) := (hJe.self_of_nhds hq0).symm
  have hs1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ.symm (J (k i w)) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ.mem_maximalAtlas).contMDiffAt
      (φ.open_target.mem_nhds (hφ.subset_target (neckCore_subset s hJq)))
  have h1 : ∀ q, q = J (k i w) → ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ.symm q ∧
      HasMFDerivAt (𝓡 3) (𝓡 3) φ.symm q
        (mfderiv (𝓡 3) (𝓡 3) φ.symm (J (k i w)) : VecThree →L[ℝ] VecThree) := by
    rintro _ rfl
    exact ⟨hs1, (hs1.mdifferentiableAt (by simp)).hasMFDerivAt⟩
  have hA : HasFDerivAt (fun p => r⁻¹ • (planeVec p - x i)) (r⁻¹ • planeVec)
      !₂[(x i + r • w) 0, (x i + r • w) 1] :=
    (planeVec.hasFDerivAt.sub_const (x i)).const_smul r⁻¹
  have hAp : r⁻¹ • (planeVec !₂[(x i + r • w) 0, (x i + r • w) 1] - x i) = w := by rw [hp, hAw]
  have h2 : HasFDerivAt (k i) (fderiv ℝ (k i) w)
      (r⁻¹ • (planeVec !₂[(x i + r • w) 0, (x i + r • w) 1] - x i)) := by
    rw [hAp]
    exact ((hk.smooth i).differentiable (by simp) w).hasFDerivAt
  have h3 : HasFDerivAt J' (fderiv ℝ J' (k i w))
      (k i (r⁻¹ • (planeVec !₂[(x i + r • w) 0, (x i + r • w) 1] - x i))) := by
    rw [hAp]
    exact (hJ'.differentiableAt (by simp)).hasFDerivAt
  have h4 := h3.comp (f := fun p => k i (r⁻¹ • (planeVec p - x i))) _
    (h2.comp (f := fun p => r⁻¹ • (planeVec p - x i)) _ hA)
  have h5 := ((h1 (J' (k i (r⁻¹ • (planeVec !₂[(x i + r • w) 0, (x i + r • w) 1] - x i))))
    (by rw [hAp, hJJ])).2.comp (f := fun p => J' (k i (r⁻¹ • (planeVec p - x i)))) _
      h4.hasMFDerivAt).congr_of_eventuallyEq he
  refine ⟨?_, fun u => ?_⟩
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ he
    have h6 : ContMDiffAt (𝓡 2) (𝓡 3) 1 (fun p => J' (k i (r⁻¹ • (planeVec p - x i))))
        !₂[(x i + r • w) 0, (x i + r • w) 1] := by
      have h7 : ContDiff ℝ 1 fun p => k i (r⁻¹ • (planeVec p - x i)) :=
        ((hk.smooth i).of_le (by simp)).comp ((planeVec.contDiff.sub contDiff_const).const_smul r⁻¹)
      refine ContDiffAt.contMDiffAt (ContDiffAt.comp _ ?_ h7.contDiffAt)
      rwa [hAp]
    exact ((h1 _ (by rw [hAp, hJJ])).1.of_le (by simp)).comp _ h6
  · set y : VecThree := fderiv ℝ J' (k i w) (fderiv ℝ (k i) w (r⁻¹ • planeVec u)) with hy
    have h6 : planeVelocity G (neckPush φ J ∘ Θ) (x i + r • w) u = !₂[y 1, y 2, y 0] := by
      rw [← hGc.symm_apply hJq y]
      have h8 : (neckPush φ J ∘ Θ) (x i + r • w) = φ.symm (J (k i w)) := by
        have h9 := he.self_of_nhds
        simp only [hAp, hJJ] at h9
        exact (congrArg (neckPush φ J ∘ Θ) hp.symm).trans h9
      have h9 : ∀ p p' : M, p = p' → ∀ u u' : VecThree, u = u' →
          ((G p).symm u : VecThree) = (G p').symm u' := by
        rintro p _ rfl u _ rfl
        rfl
      exact h9 _ _ h8 _ _ (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] VecThree => L u)
        h5.mfderiv)
    have h7 := hJd _ (hk.fderiv_neckCut i hw2 (u := r⁻¹ • planeVec u) (by simp [planeVec_apply]))
    rw [h6]
    refine ⟨h7.1, fun h8 => ?_⟩
    have h9 : y = 0 := by
      have h10 := fun j => congrArg (fun v : VecThree => v j) h8
      ext j
      fin_cases j
      exacts [h10 2, h10 0, h10 1]
    have h10 := (injective_iff_map_eq_zero _).1 (bijective_of_det_pos (hk.det_pos i w)).1 _
      (h7.2 h9)
    have h11 := (smul_eq_zero.1 h10).resolve_left (inv_ne_zero hr.ne')
    have h12 := fun j => congrArg (fun v : VecThree => v j) h11
    ext j
    fin_cases j
    exacts [h12 0, h12 1]

/-- **The arrival of the pushed fan** at a point of the neck other than the base point. -/
theorem RunsInNeck.exists_arrival [T2Space M] (hk : RunsInNeck φ Θ k x r s)
    (hφ : IsNeckChart h h' φ) (hJ : IsNeckSqueeze s J) (hs : 0 < s) (hG : IsFraming o G)
    (hGc : IsChartFrame φ (neckCore s) G) (hc : ContinuousOn Θ {v | v 2 ≤ 0})
    (hinj : InjOn Θ {v | v 2 < 0}) (hneg : ∀ v, v 2 < 0 → h (Θ v) < 0) {y : VecThree} (hy : y 2 = 0)
    (hyc : Θ y ∈ φ.symm '' neckCore s) (hy0 : h (Θ y) ≤ 0)
    (hne : neckPush φ J (Θ y) ≠ φ.symm !₂[0, -1, 0]) : ∃ ν : VecThree,
      Tendsto (fun v => ‖fanVelocity G (neckPush φ J ∘ Θ) v‖⁻¹ •
        fanVelocity G (neckPush φ J ∘ Θ) v) (𝓝[{v | 0 < -1 * v 2}] y) (𝓝 ν) ∧ -1 * ν 0 < 1 ∧
      (∀ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c → (∀ t, h' (c t) = 0) →
        c 0 = (neckPush φ J ∘ Θ) y → inner ℝ ν ((G ((neckPush φ J ∘ Θ) y)).symm
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ))) = 0) ∧
      (h' ((neckPush φ J ∘ Θ) y) < 0 →
        ContMDiffAt (𝓡 2) (𝓡 3) 1 (fun p : EuclideanSpace ℝ (Fin 2) =>
          (neckPush φ J ∘ Θ) !₂[p 0, p 1, 0]) !₂[y 0, y 1] ∧
        ∀ (u : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ),
          planeVelocity G (neckPush φ J ∘ Θ) y u = ρ • ν → u = 0) := by
  obtain ⟨q, hq, hqy⟩ := hyc
  have hqb := neckCore_subset s hq
  have hq0' : neckCut q ≤ 0 := (hφ.apply_nonpos_iff hqb).1 (hqy ▸ hy0)
  obtain ⟨i, w, hw, -, rfl, rfl⟩ := hk.exists_eq hφ hc hinj hneg hy.le hq hq0' hqy.symm
  have hr := hk.pos
  have hw2 : w 2 = 0 := by
    have h1 : (x i + r • w) 2 = r * w 2 := by simp [hk.plane i]
    exact (mul_eq_zero.1 (h1.symm.trans hy)).resolve_left hr.ne'
  have hJq := hJ.mem_neckCore hs hq hq0'
  have hJ0 := hJ.mul_nonneg_of_pos (neckSide_eq i) hq0' (hk.side i w)
  have hJ1 := mul_le_one_of_mem_neckCore (neckSide_eq i) hJq
  have hP : (neckPush φ J ∘ Θ) (x i + r • w) = φ.symm (J (k i w)) := by
    rw [Function.comp_apply, ← hqy, hφ.neckPush_apply hqb]
  have hne' : J (k i w) ≠ !₂[0, -1, 0] := fun h1 => hne (hP.trans (congrArg φ.symm h1))
  have hlt := neckLine_one_lt_norm (neckSide_eq i) hJq.1 hJ0 hJ1 hne'
  have hL : neckLine (neckSide i) (J (k i w)) ≠ 0 := fun h1 => by
    rw [h1] at hlt
    simp at hlt
  have hL' := norm_pos_iff.2 hL
  refine ⟨_, hk.tendsto_fanVelocity hφ hJ hs hG hGc hw hw2 hq hL, ?_, fun c hcs hc0 hcy => ?_,
    fun hneg' => ?_⟩
  · have h1 : (-‖neckLine (neckSide i) (J (k i w))‖⁻¹ • (!₂[neckLine (neckSide i) (J (k i w)) 1,
        neckLine (neckSide i) (J (k i w)) 2, neckLine (neckSide i) (J (k i w)) 0] : VecThree)) 0 =
          -‖neckLine (neckSide i) (J (k i w))‖⁻¹ * neckLine (neckSide i) (J (k i w)) 1 := rfl
    have h2 : ∀ a b : ℝ, -1 * (-a * b) = a * b := fun a b => by ring
    rw [h1, h2, inv_mul_lt_iff₀ hL', mul_one]
    exact hlt
  · have h1 : ∀ p p' : M, p = p' → ∀ ν u : VecThree,
        inner ℝ ν ((G p).symm u : VecThree) = inner ℝ ν ((G p').symm u : VecThree) := by
      rintro p _ rfl ν u
      rfl
    refine (h1 _ _ hP _ _).trans ?_
    rw [inner_smul_left]
    exact mul_eq_zero_of_right _ (inner_neckLine_eq_zero hφ hGc (neckSide_eq i) hJq hcs hc0
      (hcy.trans hP))
  · have h1 : neck (J (k i w)) < 0 := by
      rwa [hP, ← sign_eq_neg_one_iff, hφ.sign_neck _ (neckCore_subset s hJq),
        sign_eq_neg_one_iff] at hneg'
    obtain ⟨h2, h3⟩ := hk.planeVelocity_eq hφ hJ hs hGc hw hw2 hq h1
    refine ⟨h2, fun u ρ he => (h3 u).2 ?_⟩
    have h4 := mul_neckLine_two_pos (neckSide_eq i) hJq.1 hJ0 hJ1 (.inl h1.ne)
    have h5 : neckLine (neckSide i) (J (k i w)) 2 ≠ 0 := fun h => by
      rw [h, mul_zero] at h4
      exact h4.false
    have h6 := (h3 u).1
    rw [he] at h6 ⊢
    have h7 : ρ * (-‖neckLine (neckSide i) (J (k i w))‖⁻¹ *
        neckLine (neckSide i) (J (k i w)) 2) = 0 := h6
    rw [(mul_eq_zero.1 h7).resolve_right (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero hL'.ne')) h5),
      zero_smul]

end FurtherProofs.KuperbergFramed

end
