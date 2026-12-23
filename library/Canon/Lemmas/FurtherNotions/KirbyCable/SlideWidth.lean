/-
The tube of a handle slide is not reflected at its crossings with the spheres of the cut.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideCrossings

/-!
# The width of the tube of a handle slide at a crossing

Where the tube round the component over which another one slides crosses a sphere of the cut, it
runs radially out of a foot.  The tube is drawn with the orientation of the picture, so the places
of the tube and those of the leg grow in the same direction above the foot and in opposite
directions below it.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.IsCrossing.width_pos`: this.
-/

open Set Function Filter Topology RibbonGraphB FurtherNotions.KirbySlide
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A box that is drawn with growing distance in the directions of a leg has the orientation of the
picture only if its places grow to the right above the foot and to the left below it. -/
theorem outward_mul_pos_of_det_pos {H : ℝ} (hH : 0 < H) {top : Bool} {p₀ : Space} {p w : ℝ}
    {c : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ} (hq : q.1 = 0) (hc : DifferentiableAt ℝ c q) (h0 : 0 < c q)
    (h3 : 0 < fderiv ℝ c q (0, 0, 1))
    (hdet : let D := fderiv ℝ (toCube H ∘ fun q : ℝ × ℝ × ℝ =>
        p₀ + c q • boxVector top (1 / 2 + q.1 / 4, p + w * (q.2.1 - 3 / 4))) q
      0 < det3 (D (1, 0, 0)) (D (0, 1, 0)) (D (0, 0, 1))) : 0 < outward top * w := by
  let B : ℝ × ℝ × ℝ → Space := fun q => boxVector top (1 / 2 + q.1 / 4, p + w * (q.2.1 - 3 / 4))
  have hBd : ContDiff ℝ ∞ B := (contDiff_boxVector top).comp (by fun_prop)
  have hB : ∀ v, fderiv ℝ B q v = !₂[4 * (w * v.2.1), -v.1, 0] := fun v => by
    have h := fun i => (hasFDerivWithinAt_euclidean.1
      (hBd.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt i).hasFDerivAt
        Filter.univ_mem
    ext i
    fin_cases i
    · exact DFunLike.congr_fun ((h 0).unique
        ((((hasFDerivAt_snd.fst.sub_const (3 / 4)).const_mul w).const_add p).const_mul 4
          |>.sub_const 2)) v
    · refine (DFunLike.congr_fun ((h 1).unique
        ((((hasFDerivAt_fst.mul_const (4 : ℝ)⁻¹).const_add (1 / 2)).const_mul 4).const_sub 2))
          v).trans ?_
      simp
    · exact DFunLike.congr_fun ((h 2).unique (hasFDerivAt_const (outward top) q)) v
  have hP : ∀ v, fderiv ℝ (toCube H ∘ fun q => p₀ + c q • B q) q v =
      fderiv ℝ (toCube H) (p₀ + c q • B q)
        (c q • !₂[4 * (w * v.2.1), -v.1, 0] + fderiv ℝ c q v • B q) := fun v => by
    have h1 : HasFDerivAt (fun q => p₀ + c q • B q) _ q :=
      (hc.hasFDerivAt.smul (hBd.differentiable (by simp) q).hasFDerivAt).const_add p₀
    rw [(((contDiff_toCube H).differentiable (by simp) _).hasFDerivAt.comp q h1).fderiv, ← hB]
    rfl
  have h : 0 < det3 (fderiv ℝ (toCube H ∘ fun q => p₀ + c q • B q) q _)
    (fderiv ℝ (toCube H ∘ fun q => p₀ + c q • B q) q _)
    (fderiv ℝ (toCube H ∘ fun q => p₀ + c q • B q) q _) := hdet
  have e0 : B q 0 = 4 * (p + w * (q.2.1 - 3 / 4)) - 2 := rfl
  have e1 : B q 1 = 0 := by
    show 2 - 4 * (1 / 2 + q.1 / 4) = 0
    rw [hq]
    norm_num
  have e2 : B q 2 = outward top := rfl
  simp only [hP, fderiv_toCube, det3, PiLp.add_apply, PiLp.smul_apply, e0, e1, e2] at h
  have hα : 0 < 1 / (1 + (p₀ 1 + c q • (0 : ℝ)) ^ 2) / Real.pi := by positivity
  have hβ : 0 < 1 / (1 + (p₀ 0 + c q • (4 * (p + w * (q.2.1 - 3 / 4)) - 2)) ^ 2) / Real.pi := by
    positivity
  have hγ : 0 < (H + 2)⁻¹ := by positivity
  generalize 1 / (1 + (p₀ 1 + c q • (0 : ℝ)) ^ 2) / Real.pi = α at h hα
  generalize 1 / (1 + (p₀ 0 + c q • (4 * (p + w * (q.2.1 - 3 / 4)) - 2)) ^ 2) / Real.pi = β at h hβ
  have key := mul_pos four_pos (mul_pos (mul_pos hα hβ) (mul_pos hγ (mul_pos (mul_pos h0 h0) h3)))
  refine pos_of_mul_pos_right (h.trans_eq ?_) key.le
  simp [div_eq_mul_inv]
  ring

namespace OneHandlebody.StraightSlide

variable {s t : ℕ} {V : OneHandlebody s t} {S : V.StraightSlide} {φ : AttachingMap} {f : Bool}
  {p w l u : ℝ} {R : ℝ × ℝ × ℝ → ℝ}

/-- **The tube is not reflected at a crossing.** -/
theorem IsCrossing.width_pos (h : S.IsCrossing φ f p w l u R)
    (hup : ∀ φ ∈ V.region.feet, IsUpright φ) : 0 < outward (V.legSide φ) * w := by
  let q₀ : ℝ × ℝ × ℝ := (0, 3 / 4, u)
  let m : ℝ × ℝ × ℝ → Space := fun q =>
    R q • boxDirection (V.legSide φ) (1 / 2 + q.1 / 4, p + w * (q.2.1 - 3 / 4))
  have hy : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hu : u ∈ Icc l u := right_mem_Icc.2 h.lt.le
  have hq := h.mem_trace.filter_mono
    (nhds_le_nhdsSet (show q₀ ∈ ({(0 : ℝ)} ×ˢ Icc 0 1 ×ˢ Icc l u : Set _) from ⟨rfl, hy, hu⟩))
  obtain ⟨r, hr, hφ⟩ := hup φ h.mem_feet
  have hlt : ∀ᶠ q in 𝓝 q₀, cutRadius (fun _ => S.radius) φ f < R q :=
    hq.self_of_nhds.1.continuousAt.eventually (lt_mem_nhds (h.lt_upper _ hy))
  have hcut : ∀ᶠ q in 𝓝 q₀, φ f (mirror f (m q)) ∈ V.cut (cutRadius fun _ => S.radius) ∧
      φ f (mirror f (m q)) = S.drawn q ∧ φ f (mirror f (m q)) = φ f 0 + r • m q := by
    filter_upwards [hq, hlt] with q h1 h2
    have hn : ‖mirror f (m q)‖ = R q := by
      rw [norm_mirror, norm_smul, norm_boxDirection, mul_one, Real.norm_of_nonneg]
      linarith [h1.2.1.1]
    have h3 := apply_mem_cut S.isCut h.mem_feet (hn.trans_le h1.2.1.2.le)
      (h2.trans_eq hn.symm) h1.2.2.1.1
    refine ⟨h3, eq_drawn h3 h1.2.2, ?_⟩
    rw [hφ f _ (mem_closedBall_zero_iff.2 (hn.trans_le h1.2.1.2.le)), mirror_mirror]
  have hfree : q₀ ∈ S.free := by
    refine ⟨by simp [q₀], by simp [q₀], ⟨?_, ?_⟩, ?_⟩
    · linarith [h.upper_mem.1]
    · linarith [h.upper_mem.2]
    · rw [← mem_compl_iff, ← S.image_cut_eq]
      have h1 := hcut.self_of_nhds.1
      exact ⟨_, h1, (Region.mem_trace_iff_point (cut_le_outside S.isCut h1)).1
        hq.self_of_nhds.2.2⟩
  let n : ℝ × ℝ → ℝ := fun z =>
    (√((4 * (p + w * (z.2 - 3 / 4)) - 2) ^ 2 + (2 - 4 * (1 / 2 + z.1 / 4)) ^ 2 + 1))⁻¹
  let A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ _).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ _))
  have hn : Differentiable ℝ n :=
    (Differentiable.sqrt (by fun_prop) fun _ => by positivity).inv fun _ => by positivity
  have hn0 : 0 < n (A q₀) := by positivity
  have hR := hq.self_of_nhds.1.differentiableAt (by simp)
  have hc : HasFDerivAt (fun q => R q * (r * n (A q))) _ q₀ :=
    hR.hasFDerivAt.mul (((hn (A q₀)).hasFDerivAt.comp q₀ A.hasFDerivAt).const_mul r)
  refine outward_mul_pos_of_det_pos V.height_pos (p₀ := φ f 0) (p := p)
    (c := fun q => R q * (r * n (A q))) (q := q₀) rfl hc.differentiableAt ?_ ?_ ?_
  · have := hq.self_of_nhds.2.1.1
    have h1 : 0 < R q₀ := by linarith
    positivity
  · have h1 : A (0, 0, 1) = 0 := rfl
    have h2 := h.deriv_pos _ hy u hu
    rw [hc.fderiv]
    simp [h1]
    positivity
  · have h1 := det_drawn_pos hfree
    have h2 : toCube V.height ∘ S.drawn =ᶠ[𝓝 q₀] toCube V.height ∘ fun q =>
        φ f 0 + (R q * (r * n (A q))) • boxVector (V.legSide φ)
          (1 / 2 + q.1 / 4, p + w * (q.2.1 - 3 / 4)) := by
      filter_upwards [hcut] with q h1
      rw [comp_apply, comp_apply, ← h1.2.1, h1.2.2, mul_smul, mul_smul, smul_comm (R q)]
      rfl
    rwa [h2.fderiv_eq] at h1

end OneHandlebody.StraightSlide

end FurtherNotions.RelativeHandlebody

end
