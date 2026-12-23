/-
An isotopy of the plane keeps the orientation of lines that it takes onto crossing curves.
-/
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.Orientation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Lines taken onto crossing curves

If the end of an isotopy of the plane takes, near a point, two crossing lines increasingly onto
two differentiable curves that cross transversally, the velocities of the curves are a positive
basis exactly when the directions of the lines are.  The crossings of a drawing on a link are an
example: the segments there are straight and the shadows of the link need not be.

## Main results

* `FloerLinks.DiscArcs.det2_pos_iff_of_curves`: the statement.
-/

open Filter Topology Set FoamCat
open FoamCat.DrawingCode (frameEquiv frameEquiv_apply det_frameMap frameMap
  isOrientationPreservingAt_of_axes isOrientationPreservingAt_of_isotopy)
open GlFoam

noncomputable section

namespace FloerLinks.DiscArcs

/-- Near the point the map takes the line through it along `U` into the curve, increasingly and
with nothing else onto the curve. -/
def FollowsCurve (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (p U : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  (∃ σ : ℝ → ℝ, Tendsto σ (𝓝 0) (𝓝 0) ∧
    ∀ᶠ a in 𝓝 (0 : ℝ), g (p + a • U) = γ (σ a) ∧ 0 ≤ σ a * a) ∧
  ∀ᶠ c in 𝓝 (0 : ℝ), ∃ a : ℝ, g.symm (γ c) = p + a • U

/-- **An isotopy of the plane keeps the orientation of lines taken onto crossing curves.** -/
theorem det2_pos_iff_of_curves {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (ψ : PlaneIsotopy)
    (hg : ∀ x, ψ.toFun 1 x = g x) {p U V U' V' : ℝ × ℝ} (hd : det2 U V ≠ 0)
    (hd' : det2 U' V' ≠ 0) {γ γ' : ℝ → ℝ × ℝ} (hγc : Continuous γ) (hγc' : Continuous γ')
    (hγ : HasStrictDerivAt γ U' 0) (hγ' : HasStrictDerivAt γ' V' 0) (h0 : γ 0 = g p)
    (h0' : γ' 0 = g p) (hU : FollowsCurve g p U γ) (hV : FollowsCurve g p V γ') :
    0 < det2 U V ↔ 0 < det2 U' V' := by
  set A := frameEquiv hd
  set A' := frameEquiv hd'
  set g₀ : ℝ × ℝ → ℝ × ℝ := fun v => g (p + v) - g p
  set G : ℝ × ℝ → ℝ × ℝ := fun v => A'.symm (g₀ (A v))
  have hG : Continuous G := A'.symm.continuous.comp
    ((g.continuous.comp (continuous_const.add A.continuous)).sub continuous_const)
  have hG0 : G 0 = 0 := by simp [G, g₀]
  have hax : ∀ a : ℝ, A (a, 0) = a • U ∧ A (0, a) = a • V := fun a => by simp [A]
  -- the two curves as coordinates
  set φ : ℝ × ℝ → ℝ × ℝ := fun z => A'.symm (γ z.1 + γ' z.2 - (g p + g p))
  have hφc : Continuous φ := A'.symm.continuous.comp
    (((hγc.comp continuous_fst).add (hγc'.comp continuous_snd)).sub continuous_const)
  have hφ0 : φ 0 = 0 := by simp [φ, h0, h0']
  have hφ : HasStrictFDerivAt φ
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) 0 := by
    have h1 := (hγ.hasStrictFDerivAt.comp (0 : ℝ × ℝ)
        (f := Prod.fst (β := ℝ)) hasStrictFDerivAt_fst).add
      (hγ'.hasStrictFDerivAt.comp (0 : ℝ × ℝ) (f := Prod.snd (α := ℝ)) hasStrictFDerivAt_snd)
    refine ((A'.symm : (ℝ × ℝ) →L[ℝ] ℝ × ℝ).hasStrictFDerivAt.comp (0 : ℝ × ℝ)
      (h1.sub_const (g p + g p))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun z => A'.symm_apply_eq.2 ?_
    simp [A']
  have hφid : HasFDerivAt φ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := hφ.hasFDerivAt
  -- the map in these coordinates, continued continuously
  set Φ := hφ.toOpenPartialHomeomorph φ
  have h0s : (0 : ℝ × ℝ) ∈ Φ.source := hφ.mem_toOpenPartialHomeomorph_source
  have h0t : (0 : ℝ × ℝ) ∈ Φ.target := by
    have := hφ.image_mem_toOpenPartialHomeomorph_target
    rwa [hφ0] at this
  have hΦ : ∀ z, Φ z = φ z := fun _ => rfl
  have hsymm0 : Φ.symm 0 = 0 := by
    have := Φ.left_inv h0s
    rwa [hΦ, hφ0] at this
  obtain ⟨ε, hε, hsub⟩ : ∃ ε > 0, Metric.closedBall (0 : ℝ × ℝ) ε ⊆ G ⁻¹' Φ.target :=
    Metric.nhds_basis_closedBall.mem_iff.1
      (hG.continuousAt.preimage_mem_nhds (by rw [hG0]; exact Φ.open_target.mem_nhds h0t))
  set cl : ℝ × ℝ → ℝ × ℝ := fun v => (max (-ε) (min ε v.1), max (-ε) (min ε v.2))
  have hclc : Continuous cl := by fun_prop
  have hclmem : ∀ v, cl v ∈ G ⁻¹' Φ.target := fun v => hsub <| by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩ <;> rw [Real.norm_eq_abs, abs_le] <;>
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), cl v = v := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hε] with v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    obtain ⟨h1, h2⟩ : |v.1| < ε ∧ |v.2| < ε :=
      ⟨(norm_fst_le v).trans_lt hv, (norm_snd_le v).trans_lt hv⟩
    rw [abs_lt] at h1 h2
    simp only [cl]
    rw [min_eq_right h1.2.le, min_eq_right h2.2.le, max_eq_right h1.1.le, max_eq_right h2.1.le]
  set H : ℝ × ℝ → ℝ × ℝ := fun v => Φ.symm (G (cl v))
  have hH : Continuous H :=
    Φ.continuousOn_symm.comp_continuous (hG.comp hclc) fun v => hclmem v
  have hH0 : H 0 = 0 := by simp only [H, hcl.self_of_nhds, hG0, hsymm0]
  have hGH : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), φ (H v) = G v := by
    filter_upwards [hcl] with v hv
    rw [← hΦ, show Φ (H v) = G (cl v) from Φ.right_inv (hclmem v), hv]
  -- what is known near the point
  have hfst : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), (H v).1 = 0 → v.1 = 0 := by
    have ht : Tendsto (fun v => (H v).2) (𝓝 0) (𝓝 0) := by
      simpa [hH0, Function.comp_def] using (continuous_snd.comp hH).tendsto 0
    filter_upwards [hGH, ht.eventually hV.2] with v hv ⟨a, ha⟩ h
    have e : g₀ (A v) = γ' (H v).2 - g p := A'.symm.injective (by
      rw [show A'.symm (g₀ (A v)) = G v from rfl, ← hv]
      simp [φ, h, h0])
    simp only [g₀, sub_left_inj] at e
    have e' : A v = A (0, a) := by
      rw [(hax a).2, ← add_right_inj p, ← g.symm_apply_apply (p + A v), e, ha]
    rw [A.injective e']
  have hsnd : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), (H v).2 = 0 → v.2 = 0 := by
    have ht : Tendsto (fun v => (H v).1) (𝓝 0) (𝓝 0) := by
      simpa [hH0, Function.comp_def] using (continuous_fst.comp hH).tendsto 0
    filter_upwards [hGH, ht.eventually hU.2] with v hv ⟨a, ha⟩ h
    have e : g₀ (A v) = γ (H v).1 - g p := A'.symm.injective (by
      rw [show A'.symm (g₀ (A v)) = G v from rfl, ← hv]
      simp [φ, h, h0'])
    simp only [g₀, sub_left_inj] at e
    have e' : A v = A (a, 0) := by
      rw [(hax a).1, ← add_right_inj p, ← g.symm_apply_apply (p + A v), e, ha]
    rw [A.injective e']
  have hsrc : Φ.source ∈ 𝓝 (0 : ℝ × ℝ) := Φ.open_source.mem_nhds h0s
  have hax₁ : ∀ᶠ a in 𝓝 (0 : ℝ), 0 ≤ (H (a, 0)).1 * a := by
    obtain ⟨σ, hσ, hσU⟩ := hU.1
    have hi : Tendsto (fun a : ℝ => (a, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto' 0 0 rfl
    have hj : Tendsto (fun a => (σ a, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
      ((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) (0 : ℝ × ℝ) rfl).comp hσ
    filter_upwards [hσU, hi.eventually hcl, hj.eventually hsrc] with a ⟨ha, hs⟩ hca hja
    have e : G (a, 0) = φ (σ a, 0) := by simp [G, g₀, φ, (hax a).1, ha, h0']
    simp only [H, hca, e, ← hΦ, Φ.left_inv hja]
    exact hs
  have hax₂ : ∀ᶠ b in 𝓝 (0 : ℝ), 0 ≤ (H (0, b)).2 * b := by
    obtain ⟨σ, hσ, hσV⟩ := hV.1
    have hi : Tendsto (fun a : ℝ => ((0 : ℝ), a)) (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_id).tendsto' 0 0 rfl
    have hj : Tendsto (fun a => ((0 : ℝ), σ a)) (𝓝 0) (𝓝 0) :=
      ((continuous_const.prodMk continuous_id).tendsto' (0 : ℝ) (0 : ℝ × ℝ) rfl).comp hσ
    filter_upwards [hσV, hi.eventually hcl, hj.eventually hsrc] with a ⟨ha, hs⟩ hca hja
    have e : G (0, a) = φ (0, σ a) := by simp [G, g₀, φ, (hax a).2, ha, h0]
    simp only [H, hca, e, ← hΦ, Φ.left_inv hja]
    exact hs
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.1 (hfst.and hsnd)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.1 (hax₁.and hax₂)
  have hHop : IsOrientationPreservingAt H 0 :=
    isOrientationPreservingAt_of_axes hH hH0 (lt_min hδ₁ hδ₂)
      (fun v hv => (hball₁ (hv.trans_le (min_le_left _ _))).1)
      (fun v hv => (hball₁ (hv.trans_le (min_le_left _ _))).2)
      (fun a ha => (hball₂ (y := a) (by
        simpa [Real.dist_eq] using ha.trans_le (min_le_right δ₁ δ₂))).1)
      fun b hb => (hball₂ (y := b) (by
        simpa [Real.dist_eq] using hb.trans_le (min_le_right δ₁ δ₂))).2
  have hφop : IsOrientationPreservingAt φ (H 0) := by
    rw [hH0]
    exact isOrientationPreservingAt_of_hasFDerivAt_id hφid
      (Eventually.of_forall fun y => hφc.continuousAt)
  have hGop : IsOrientationPreservingAt G 0 :=
    (IsOrientationPreservingAt.comp (g := H) (x := 0) hφop hHop).congr hGH
  -- the map itself, in the coordinates of the first frame alone
  set g₁ : ℝ × ℝ → ℝ × ℝ := A.symm ∘ g₀ ∘ A
  have hg₁ : IsOrientationPreservingAt g₁ 0 := by
    have h := (isOrientationPreservingAt_iff_zero.1
      (isOrientationPreservingAt_of_isotopy ψ hg p)).conj A.symm
    rwa [A.symm_apply_eq.2 (map_zero A).symm] at h
  have hinj : Function.Injective g₁ := A.symm.injective.comp
    ((show Function.Injective g₀ from fun v w h =>
      add_left_cancel (g.injective (sub_left_inj.1 h))).comp A.injective)
  have hc₁ : Continuous g₁ := A.symm.continuous.comp
    ((g.continuous.comp (continuous_const.add A.continuous)).sub continuous_const)
  set M : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := A.trans A'.symm
  have hMg : M ∘ g₁ = G := funext fun v => by simp [M, g₁, G]
  have hm : LinearMap.det (M.toLinearEquiv : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) * det2 U' V' = det2 U V := by
    rw [← det_frameMap U' V', ← det_frameMap U V, mul_comm, ← LinearMap.det_comp]
    exact congrArg _ (LinearMap.ext fun v => A'.apply_symm_apply (A v))
  have hne : LinearMap.det (M.toLinearEquiv : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) ≠ 0 :=
    M.toLinearEquiv.isUnit_det'.ne_zero
  have hpos : 0 < LinearMap.det (M.toLinearEquiv : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) :=
    lt_of_le_of_ne (le_of_not_gt fun hneg =>
      LocalDegree.not_isOrientationPreservingAt_comp_of_det_neg isOpen_univ hc₁.continuousOn
        hinj.injOn (mem_univ 0) M hneg hg₁ (by rw [hMg]; exact hGop)) hne.symm
  rw [← hm]
  exact ⟨fun h => pos_of_mul_pos_right h hpos.le, fun h => mul_pos hpos h⟩

end FloerLinks.DiscArcs

end
