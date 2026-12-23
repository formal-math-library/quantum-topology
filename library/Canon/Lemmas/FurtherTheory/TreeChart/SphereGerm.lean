/-
Diffeomorphisms of `ℝ⁴` that fix the three-sphere and extend a germ along a part of it.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereGerm
import Canon.Lemmas.Manifold.GermExtension

/-!
# Germs along a part of the sphere

A germ of a smooth map of `ℝ⁴` along a compact part of the unit sphere, which fixes the sphere and
keeps its two sides, is that of a diffeomorphism of `ℝ⁴` that fixes the whole sphere and moves
points near the part only: the segment from the identity to the germ is an isotopy.

## Main results

* `FurtherTheory.TreeChart.exists_supportedFamily_extending_sphereGerm`: the extension.
* `FurtherTheory.TreeChart.norm_lt_one_iff`: families that fix the sphere keep the ball.
-/

open Set Function Filter Metric
open scoped ContDiff Topology InnerProductSpace

noncomputable section

namespace FurtherTheory.TreeChart

/-- `ℝ⁴`. -/
abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A map that fixes the sphere near a point has the tangent vectors there as fixed vectors of its
differential. -/
theorem fderiv_eq_of_tangent {g : R4 → R4} {x : R4} (hx : ‖x‖ = 1) (hg : DifferentiableAt ℝ g x)
    (hs : ∀ᶠ y in 𝓝 x, ‖y‖ = 1 → g y = y) {v : R4} (hv : ⟪x, v⟫_ℝ = 0) : fderiv ℝ g x v = v := by
  set n : R4 → R4 := fun y => ‖y‖⁻¹ • y with hn
  have hnx : n x = x := by simp [hn, hx]
  have hd := FloerLinks.LinkedBall.hasFDerivAt_normalise hx
  have hcomp := (hnx.symm ▸ hg.hasFDerivAt : HasFDerivAt g (fderiv ℝ g x) (n x)).comp x hd
  have h0 : x ≠ 0 := fun h => by simp [h] at hx
  have heq : g ∘ n =ᶠ[𝓝 x] n := by
    have hc : Tendsto n (𝓝 x) (𝓝 x) := by
      have := hd.continuousAt.tendsto
      rwa [show ‖x‖⁻¹ • x = x from hnx] at this
    filter_upwards [hc.eventually hs, isOpen_compl_singleton.mem_nhds h0] with y hy hy0
    exact hy (norm_smul_inv_norm hy0)
  have h := DFunLike.congr_fun (hcomp.unique (hd.congr_of_eventuallyEq heq)) v
  simpa [hv] using h

/-- **Extension of a germ along a part of the sphere**, fixing the sphere. -/
theorem exists_supportedFamily_extending_sphereGerm {C W O : Set R4} (hC : IsCompact C)
    (hW : IsOpen W) (hCW : C ⊆ W) (hCS : C ⊆ sphere 0 1) {g : R4 → R4} (hg : ContDiffOn ℝ ∞ g W)
    (hfix : ∀ x ∈ W, ‖x‖ = 1 → g x = x) (hpos : ∀ x ∈ C, 0 < ⟪x, fderiv ℝ g x x⟫_ℝ)
    (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ Θ : ℝ → R4 → R4, Manifold.IsSupportedFamily O Θ ∧ (∀ t x, ‖x‖ = 1 → Θ t x = x) ∧
      ∀ᶠ x in 𝓝ˢ C, Θ 1 x = g x := by
  have hC1 : ∀ x ∈ C, ‖x‖ = 1 := fun x hx => mem_sphere_zero_iff_norm.1 (hCS hx)
  set f : ℝ → R4 → R4 := fun s x => (1 - s) • x + s • g x with hf
  have hfix' : ∀ s, ∀ x ∈ W, ‖x‖ = 1 → f s x = x := fun s x hx h1 => by
    simp only [f, hfix x hx h1]
    module
  have hat : ∀ x ∈ C, HasFDerivAt g (fderiv ℝ g x) x := fun x hx =>
    ((hg.contDiffAt (hW.mem_nhds (hCW hx))).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨Θ, τ, hΘ, -, -, hΘf, -, -, hτ1, -, hag⟩ :=
    Manifold.exists_supportedFamily_extending_fixing (f := f) hC hW hCW
      ((contDiff_const.sub contDiff_fst).smul contDiff_snd |>.contDiffOn.add
        (contDiff_fst.contDiffOn.smul (hg.comp contDiff_snd.contDiffOn fun p hp => hp.2)))
      (fun y _ => by simp [f]) hO (V := ∅) isOpen_empty (fun _ y hy => absurd hy.1 (notMem_empty y))
      (fun s _ a ha b hb e => by
        rwa [hfix' s a (hCW ha) (hC1 a ha), hfix' s b (hCW hb) (hC1 b hb)] at e)
      (fun s hs x hx => by
        have hd : HasFDerivAt (f s) ((1 - s) • ContinuousLinearMap.id ℝ R4 + s • fderiv ℝ g x) x :=
          ((hasFDerivAt_id x).const_smul (1 - s)).add ((hat x hx).const_smul s)
        rw [hd.fderiv]
        have htan : ∀ v, ⟪x, v⟫_ℝ = 0 → fderiv ℝ g x v = v := fun v hv =>
          fderiv_eq_of_tangent (hC1 x hx) (hat x hx).differentiableAt
            (by filter_upwards [hW.mem_nhds (hCW hx)] with y hy using hfix y hy) hv
        have hinj : Injective ((1 - s) • ContinuousLinearMap.id ℝ R4 + s • fderiv ℝ g x) := by
          rw [injective_iff_map_eq_zero]
          intro v hv
          have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hC1 x hx, one_pow]
          set a := ⟪x, v⟫_ℝ with ha
          have hw : ⟪x, v - a • x⟫_ℝ = 0 := by
            rw [inner_sub_right, inner_smul_right, hxx, mul_one, sub_self]
          have hgv : fderiv ℝ g x v = v - a • x + a • fderiv ℝ g x x := by
            conv_lhs => rw [← sub_add_cancel v (a • x), map_add, map_smul, htan _ hw]
          simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, hgv] at hv
          have h1 := congrArg (fun w => ⟪x, w⟫_ℝ) hv
          simp only [inner_add_right, inner_smul_right, inner_zero_right, hw, ← ha] at h1
          have h2 : a * ((1 - s) + s * ⟪x, fderiv ℝ g x x⟫_ℝ) = 0 := by linarith
          have hp := hpos x hx
          have h3 : 0 < (1 - s) + s * ⟪x, fderiv ℝ g x x⟫_ℝ := by
            rcases hs.1.eq_or_lt with rfl | h0
            · simp
            · nlinarith [mul_pos h0 hp, hs.2]
          have h4 : a = 0 := (mul_eq_zero.1 h2).resolve_right h3.ne'
          rw [h4] at hv
          simpa [← add_smul] using hv
        exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩)
      (fun s _ x hx => Or.inl (by rw [hfix' s x (hCW hx) (hC1 x hx)]; exact hCO hx))
      (A₀ := sphere 0 1) isClosed_sphere
      (fun s _ x hx => hfix' s x hx.2 (mem_sphere_zero_iff_norm.1 hx.1))
      (fun s _ x hx _ => hCS hx)
  refine ⟨Θ, hΘ, fun t x hx => hΘf t x (mem_sphere_zero_iff_norm.2 hx), ?_⟩
  filter_upwards [hag] with x hx
  rw [hx 1, hτ1]
  simp [f]

/-- A family that fixes the sphere keeps the ball. -/
theorem norm_lt_one_iff {O : Set R4} {Θ : ℝ → R4 → R4} (hΘ : Manifold.IsSupportedFamily O Θ)
    (hfix : ∀ t x, ‖x‖ = 1 → Θ t x = x) (t : ℝ) (x : R4) : ‖Θ t x‖ < 1 ↔ ‖x‖ < 1 := by
  have hne : ∀ y, ‖y‖ ≠ 1 → ∀ s, ‖Θ s y‖ ≠ 1 := fun y hy s h => hy <| by
    have e : Θ s (Θ s y) = Θ s y := hfix s _ h
    rwa [(hΘ.bijective s).1 e] at h
  have hc : ∀ y, Continuous fun s => ‖Θ s y‖ := fun y =>
    (hΘ.1.continuous.comp (continuous_id.prodMk continuous_const)).norm
  have key : ∀ y, ‖y‖ ≠ 1 → (‖Θ t y‖ < 1 ↔ ‖y‖ < 1) := fun y hy => by
    by_contra h
    have h0 : ‖Θ 0 y‖ = ‖y‖ := by rw [hΘ.2.1]
    have hm : (1 : ℝ) ∈ (fun s => ‖Θ s y‖) '' uIcc 0 t := by
      refine intermediate_value_uIcc (hc y).continuousOn ?_
      simp only [h0, mem_uIcc]
      rcases lt_or_ge ‖y‖ 1 with h1 | h1 <;> rcases lt_or_ge ‖Θ t y‖ 1 with h2 | h2
      · exact absurd (by simp [h1, h2]) h
      · exact Or.inl ⟨h1.le, h2⟩
      · exact Or.inr ⟨h2.le, h1⟩
      · exact absurd (by simp [not_lt.2 h1, not_lt.2 h2]) h
    obtain ⟨s, -, hs⟩ := hm
    exact hne y hy s hs
  rcases eq_or_ne ‖x‖ 1 with h | h
  · rw [hfix t x h]
  · exact key x h

end FurtherTheory.TreeChart

end
