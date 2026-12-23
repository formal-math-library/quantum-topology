/-
The spheres of the band are crossed along the link of a homogeneous field.
-/
import Canon.Lemmas.Lasagna.Twist.Handle.Band
import Canon.Lemmas.Lasagna.SupportedIsotopy

/-!
# The spheres of the band

A surface on the handle whose framing on the band is the image of a homogeneous field crosses the
spheres of radius between `4/5` and `1` of the meridian ball along the circles framed by it.

## Main results

* `Lasagna.StandardHandle.crosses_band`: the crossings.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace Lasagna.StandardHandle

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere of radius `ρ` lies on the shell where the unit sphere does. -/
theorem smul_mem_bandShell_iff {ρ : ℝ} (hρ : ρ ∈ Icc (4 / 5 : ℝ) 1) (q : sphere (0 : E4) 1) :
    ρ • (q : E4) ∈ bandShell ↔ (q : E4) ∈ bandShell := by
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have hn : ‖ρ • (q : E4)‖ = ρ := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ0.le]
  constructor
  · rintro ⟨h3, h, -, -⟩
    simp only [PiLp.smul_apply, smul_eq_mul] at h3 h
    refine ⟨(mul_eq_zero.1 h3).resolve_left hρ0.ne', ?_, by norm_num, by norm_num⟩
    have e : ρ ^ 2 * ((q : E4) 1 ^ 2 + (q : E4) 2 ^ 2 - 9 / 16 * (q : E4) 0 ^ 2) = 0 := by
      linear_combination h
    have := (mul_eq_zero.1 e).resolve_left (by positivity)
    linarith
  · rintro ⟨h3, h, -, -⟩
    refine ⟨by simp [h3], ?_, hn.symm ▸ hρ.1, hn.symm ▸ hρ.2⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination ρ ^ 2 * h

/-- **The spheres of the band are crossed.** -/
theorem crosses_band {b b' : Ball (Manifold.Orientation.euclidean 4)} (hb : IsBand b) {ρ : ℝ}
    (hρ : ρ ∈ Icc (4 / 5 : ℝ) 1) (hb' : ∀ x, b'.toFun x = b.toFun (ρ • x)) {e : Fin 2 → Bool}
    {K : SphereLink} (hKt : K.tangents = (bandCircles e).link.tangents)
    (hKc : ∀ q : sphere (0 : E4) 1, q ∈ K.carrier ↔ (q : E4) ∈ bandShell) {w : E4 → E4}
    (hKf : ∀ v ∈ K.framing, ∃ i t, tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) v =
      ⟨(bandCircles e).point i t, w ((bandCircles e).point i t)⟩)
    (hw : ∀ x, 0 < ρ → w (ρ • x) = ρ • w x) {T : Surface (𝓡 4) E4} (hT : T.carrier = carrier)
    (hfr : ∀ i t (a : ℝ), 0 < a →
      ((⟨b.toFun (ρ • (bandCircles e).point i t),
        fderiv ℝ b.toFun (ρ • (bandCircles e).point i t) (ρ • (bandCircles e).point i t)⟩ :
          TangentBundle (𝓡 4) E4),
      (⟨b.toFun (ρ • (bandCircles e).point i t),
        fderiv ℝ b.toFun (ρ • (bandCircles e).point i t)
          (ρ • a • (bandCircles e).velocity i t)⟩ : TangentBundle (𝓡 4) E4)) ∈ T.frames)
    (hn : ∀ x ∈ bandShell,
      (⟨b.toFun x, fderiv ℝ b.toFun x (w x)⟩ : TangentBundle (𝓡 4) E4) ∈ T.normal) :
    T.Crosses b' K := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set C := bandCircles e
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have hsphere : ∀ q : sphere (0 : E4) 1, ‖ρ • (q : E4)‖ = ρ := fun q => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ0.le]
  have hd : ∀ q : sphere (0 : E4) 1, HasFDerivAt b'.toFun
      ((fderiv ℝ b.toFun (ρ • (q : E4))).comp (ρ • ContinuousLinearMap.id ℝ E4)) (q : E4) := by
    intro q
    obtain ⟨U, hU, hcU, hs, -⟩ := b.exists_open'
    have hq : ρ • (q : E4) ∈ U := hcU (mem_closedBall_zero_iff.2 ((hsphere q).le.trans hρ.2))
    have hdb := ((contMDiffOn_iff_contDiffOn.1 hs).contDiffAt
      (hU.mem_nhds hq)).differentiableAt (by simp)
    rw [funext hb']
    exact hdb.hasFDerivAt.comp _ ((hasFDerivAt_id (q : E4)).const_smul ρ)
  have htm : ∀ (v : TangentBundle (𝓡 3) (sphere (0 : E4) 1)) (y : E4),
      tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) v = ⟨v.proj, y⟩ →
      tangentMap (𝓡 3) (𝓡 4) b'.sphereMap v =
        ⟨b.toFun (ρ • (v.proj : E4)), fderiv ℝ b.toFun (ρ • (v.proj : E4)) (ρ • y)⟩ := by
    intro v y hy
    rw [show b'.sphereMap = b'.toFun ∘ ((↑) : sphere (0 : E4) 1 → E4) from rfl,
      tangentMap_comp_at (I := 𝓡 3) v (mdifferentiableAt_iff_differentiableAt.2
        (hd v.proj).differentiableAt)
        (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _), hy,
      tangentMap_euclidean_apply]
    exact Bundle.TotalSpace.ext (hb' _) (heq_of_eq (by rw [(hd v.proj).fderiv]; rfl))
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨hz, q, rfl⟩
      refine ⟨q, (hKc q).2 ((smul_mem_bandShell_iff hρ q).1 ?_), rfl⟩
      have hz' : b.toFun (ρ • (q : E4)) ∈ carrier := by
        rw [hT] at hz
        exact hb' q ▸ hz
      exact (mem_bandShell_iff (hρ.1.trans_eq (hsphere q).symm) ((hsphere q).le.trans hρ.2)).2
        ((hb.mem_iff _ ((hsphere q).le.trans hρ.2)).1 hz')
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, mem_range_self q⟩
      have hx := (smul_mem_bandShell_iff hρ q).2 ((hKc q).1 hq)
      show b'.toFun q ∈ T.carrier
      rw [hT, hb', hb.mem_iff _ hx.2.2.2]
      exact (mem_bandShell_iff hx.2.2.1 hx.2.2.2).1 hx
  · rw [hKt] at hv
    obtain ⟨i, t, a, ha, rfl⟩ := hv
    have hval : tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4)
        (⟨C.curve i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (C.curve i) t (1 : ℝ)⟩ :
          TangentBundle (𝓡 3) (sphere (0 : E4) 1)) = ⟨C.curve i t, a • C.velocity i t⟩ := by
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      exact (map_smul (mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) (C.curve i t)) a
        _).trans (congrArg (a • ·) (C.mfderiv_coe_curve i t))
    have hP : ((C.curve i t : sphere (0 : E4) 1) : E4) = C.point i t := C.coe_sweep_zero i t
    refine ⟨C.point i t, ?_, ?_⟩
    · rw [hP, real_inner_self_eq_norm_sq, C.norm_sq_point]
      exact one_pos
    rw [htm _ _ hval]
    dsimp only
    rw [hP, hb', mfderiv_eq_fderiv, (hP ▸ hd (C.curve i t) : HasFDerivAt b'.toFun _ _).fderiv]
    refine Eq.subst (motive := fun z : E4 =>
      ((⟨b.toFun (ρ • C.point i t), z⟩ : TangentBundle (𝓡 4) E4),
        (⟨b.toFun (ρ • C.point i t),
          fderiv ℝ b.toFun (ρ • C.point i t) (ρ • a • C.velocity i t)⟩ :
            TangentBundle (𝓡 4) E4)) ∈ T.frames) ?_ (hfr i t a ha)
    rfl
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨i, t, hval⟩ := hKf v hv
    have hp : (v.proj : E4) = C.point i t := congrArg Bundle.TotalSpace.proj hval
    rw [htm v (w (C.point i t)) (by rw [hval, hp]), hp, ← hw _ hρ0]
    exact hn _ (point_mem_bandShell e i t hρ.1 hρ.2)

end Lasagna.StandardHandle

end
