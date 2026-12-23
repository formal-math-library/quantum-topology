/-
Slit functions with one slit have common bends off the slit.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Slit.Proofs.Plug

/-!
# Common bends of slit functions

Two slit functions on a closed three-manifold with one slit that agree near the slit have lower
sides with common bends off the slit: bends in charts that miss the slit and flows that fix a
neighbourhood of it.

## Main results

* `FurtherProofs.ContactClass.IsSlitFunction.exists_bends`
-/

noncomputable section

open Set Filter Function Complex HandleCalculus
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

open Canon Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]

section Scale

variable {f g : M → ℝ} {x : M} {c : ℝ}

/-- A positive multiple has the critical points of a function. -/
private theorem isCriticalPoint_scale (hc : 0 < c) (hg : g =ᶠ[𝓝 x] fun y => c * f y) :
    IsCriticalPoint (𝓡 3) g x ↔ IsCriticalPoint (𝓡 3) f x := by
  have key : ∀ {a : ℝ} {u v : M → ℝ}, v =ᶠ[𝓝 x] (fun y => a * u y) → IsCriticalPoint (𝓡 3) u x →
      IsCriticalPoint (𝓡 3) v x := fun {a u v} hv ⟨h1, h2⟩ => by
    have h3 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) v x (a • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x) :=
      (h1.hasMFDerivAt.const_smul a).congr_of_eventuallyEq hv
    exact ⟨h3.mdifferentiableAt, h3.mfderiv.trans ((congrArg (a • ·) h2).trans (smul_zero a))⟩
  exact ⟨key (a := c⁻¹) (hg.mono fun y hy => by simp [hy, hc.ne']), key hg⟩

/-- The second derivative of a multiple. -/
private theorem chartHessian_scale (hg : g =ᶠ[𝓝 x] fun y => c * f y) :
    chartHessian (𝓡 3) g x = c • chartHessian (𝓡 3) f x := by
  rw [chartHessian_congr_of_eventuallyEq hg, chartHessian, chartHessian]
  have e : fderiv ℝ ((fun z => c * f z) ∘ (extChartAt (𝓡 3) x).symm) =
      c • fderiv ℝ (f ∘ (extChartAt (𝓡 3) x).symm) := funext fun y =>
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f ∘ (extChartAt (𝓡 3) x).symm) c) y
  rw [e]
  exact congrFun (fderiv_const_smul_field (f := fderiv ℝ (f ∘ (extChartAt (𝓡 3) x).symm)) c) _

end Scale

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {W W' : M → ℂ}

omit [T2Space M] [CompactSpace M] in
/-- The angle of a slit function, scaled, is a height on a side about the slit. -/
private theorem IsSlitFunction.isSideHeight (h : IsSlitFunction W) {k χ g : M → ℝ} {c : ℝ}
    (hc : 0 < c) (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hk : ∀ x, 0 ≤ k x → W x ∈ slitPlane ∧ χ =ᶠ[𝓝 x] 1) (hχ0 : ∀ x, W x ∉ slitPlane → χ =ᶠ[𝓝 x] 0)
    (hlt : ∀ x, 0 < k x → |(W x).arg| < c)
    (hg : (fun x => c⁻¹ * (χ x * (W x).arg)) =ᶠ[𝓝ˢ {x | k x = 0}] g) :
    IsSideHeight k g fun x => c⁻¹ * (χ x * (W x).arg) := by
  set f : M → ℝ := fun x => c⁻¹ * (χ x * (W x).arg)
  have hc' := inv_pos.2 hc
  have hfs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := fun x => by
    by_cases hx : W x ∈ slitPlane
    · exact contMDiffAt_const.mul ((hχ x).mul
        ((Manifold.contDiffAt_arg hx).contMDiffAt.comp x (h.contMDiff x)))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      exact (hχ0 x hx).mono fun y hy => by simp [f, hy]
  have hev : ∀ x, 0 < k x → f =ᶠ[𝓝 x] fun y => c⁻¹ * (W y).arg := fun x hx =>
    (hk x hx.le).2.mono fun y hy => by simp [f, hy]
  have hcrit : ∀ x, 0 < k x → IsCriticalPoint (𝓡 3) f x →
      IsCriticalPoint (𝓡 3) (fun y => (W y).arg) x := fun x hx =>
    (isCriticalPoint_scale hc' (hev x hx)).1
  refine ⟨hfs, hg, fun x hx => ?_, fun x hx hxc => ?_, fun x hx hxc h0 => ?_, fun x hx hxc => ?_⟩
  · rw [(hev x hx).self_of_nhds, abs_mul, abs_of_pos hc', inv_mul_lt_one₀ hc]
    exact hlt x hx
  · obtain ⟨h1, -, -, h2⟩ := h.nondegenerate x (hk x hx.le).1 (hcrit x hx hxc)
    refine ⟨h1, (hfs x).of_le (by norm_cast), hxc, fun u hu => h2 u fun v => ?_⟩
    have h3 := hu v
    rw [chartHessian_scale (hev x hx)] at h3
    exact (mul_eq_zero.1 h3).resolve_left hc'.ne'
  · have h1 : (W x).arg = 0 := by simpa [(hev x hx).self_of_nhds, hc.ne'] using h0
    obtain ⟨h2, h3⟩ := arg_eq_zero_iff.1 h1
    obtain ⟨v, hv⟩ := h.exists_turn h3
    have h4 := rateAlong_arg (X := fun _ => v) ((h.contMDiff x).mdifferentiableAt (by simp))
      (hk x hx.le).1
    have e : W x = ((W x).re : ℂ) := Complex.ext rfl (by simp [h3])
    rw [e, div_ofReal_im] at h4
    have h5 : rateAlong (fun _ => v) (fun y => (W y).arg) x = 0 :=
      DFunLike.congr_fun (hcrit x hx hxc).2 v
    refine div_ne_zero hv (fun h6 => slitPlane_ne_zero (hk x hx.le).1 ?_) (h4.symm.trans h5)
    rw [e, h6, ofReal_zero]
  · have h1 : f x < 0 ↔ (W x).im < 0 := by
      rw [(hev x hx).self_of_nhds]
      exact (smul_neg_iff_of_pos_left hc').trans arg_neg_iff
    rw [h1, h.neg_iff x (hk x hx.le).1 (hcrit x hx hxc), IsLowCritical, IsLowCritical,
      chartHessian_scale (hev x hx), and_iff_right hxc, and_iff_right (hcrit x hx hxc)]
    refine exists_congr fun L => forall₂_congr fun v hv => ?_
    exact (mul_pos_iff_of_pos_left hc').symm

/-- **Common bends of slit functions.** -/
theorem IsSlitFunction.exists_bends (h : IsSlitFunction W) (h' : IsSlitFunction W')
    (hs : ∀ x, W' x ∈ slitPlane ↔ W x ∈ slitPlane) (he : W' =ᶠ[𝓝ˢ {x | W x ∉ slitPlane}] W) :
    ∃ V V', Relation.ReflTransGen (IsBendOff {x | W x ∉ slitPlane}) {x | (W x).im < 0} V ∧
      Relation.ReflTransGen (IsBendOff {x | W x ∉ slitPlane}) {x | (W' x).im < 0} V' ∧
      IsFlowMovableOff 3 {x | W x ∉ slitPlane} V V' := by
  obtain ⟨O, hO, hsO, hOW⟩ := mem_nhdsSet_iff_exists.1 (he.and h.eventually_mfderiv_arg_ne_zero)
  -- a bound for the angles
  have hb : ∀ {V : M → ℂ}, IsSlitFunction V → (∀ x, V x ∈ slitPlane ↔ W x ∈ slitPlane) →
      ∃ d > 0, ∀ x ∉ O, |(V x).arg| ≤ Real.pi - d := fun {V} hV hs => by
    have hVO : ∀ x ∉ O, V x ∈ slitPlane := fun x hx => by_contra fun h0 =>
      hx (hsO fun h1 => h0 ((hs x).2 h1))
    obtain ⟨d, hd, h1⟩ := hO.isClosed_compl.isCompact.exists_forall_le'
      (f := fun x => Real.pi - |(V x).arg|) (a := 0) (fun x hx => (continuousAt_const.sub
        ((continuousAt_arg (hVO x hx)).comp hV.contMDiff.continuous.continuousAt).abs
          ).continuousWithinAt) fun x hx => sub_pos.2 <|
            (abs_arg_le_pi _).lt_of_ne fun h0 => by
        rcases (abs_eq Real.pi_pos.le).1 h0 with h1 | h1
        · exact slitPlane_arg_ne_pi (hVO x hx) h1
        · exact (neg_pi_lt_arg (V x)).ne' h1
    exact ⟨d, hd, fun x hx => le_sub_comm.1 (h1 x hx)⟩
  obtain ⟨d, hd, h1⟩ := hb h fun _ => Iff.rfl
  obtain ⟨d', hd', h2⟩ := hb h' hs
  set c := Real.pi - min (min d d') 1 / 2
  have hm : 0 < min (min d d') 1 := lt_min (lt_min hd hd') one_pos
  have hc : 0 < c := by
    have := Real.pi_gt_three
    have := min_le_right (min d d') 1
    simp only [c]
    linarith
  have hcd : Real.pi - d < c ∧ Real.pi - d' < c := by
    have h3 := (min_le_left (min d d') 1).trans (min_le_left d d')
    have h4 := (min_le_left (min d d') 1).trans (min_le_right d d')
    simp only [c]
    constructor <;> linarith
  obtain ⟨k, χ, X, hE, hχ, hk, hχ0, hkO, hlt⟩ := h.exists_isEdgePair hO (fun x hx => hsO hx)
    (fun x hx => (hOW hx).2) hc (by simp only [c]; exact sub_lt_self _ (div_pos hm zero_lt_two))
        fun x hx => (h1 x hx).trans_lt hcd.1
  have hlt' : ∀ x, 0 < k x → |(W' x).arg| < c := fun x hx => by
    by_cases hxO : x ∈ O
    · rw [(hOW hxO).1]
      exact hlt x hx
    · exact (h2 x hxO).trans_lt hcd.2
  have hf := h.isSideHeight hc hχ hk hχ0 hlt EventuallyEq.rfl
  have hf' := h'.isSideHeight hc hχ (fun x hx => ⟨(hs x).2 (hk x hx).1, (hk x hx).2⟩)
    (fun x hx => hχ0 x fun h0 => hx ((hs x).2 h0)) hlt'
    (g := fun x => c⁻¹ * (χ x * (W x).arg)) (by
      refine mem_nhdsSet_iff_exists.2 ⟨O, hO, fun x hx => hkO x (le_of_eq hx), fun x hx => ?_⟩
      show c⁻¹ * (χ x * (W' x).arg) = c⁻¹ * (χ x * (W x).arg)
      rw [(hOW hx).1])
  have hneg : ∀ {V : M → ℂ} x, 0 < k x →
      (x ∈ {x | (V x).im < 0} ↔ c⁻¹ * (χ x * (V x).arg) < 0) := fun {V} x hx => by
    rw [show χ x = 1 from (hk x hx.le).2.self_of_nhds, one_mul, mem_ofPred_eq, ← arg_neg_iff,
      ← smul_eq_mul, smul_neg_iff_of_pos_left (inv_pos.2 hc)]
  obtain ⟨V, V', h3, h4, h5⟩ := hE.exists_bends hf hf' hneg hneg fun x hx => by
    rw [mem_ofPred_eq, mem_ofPred_eq, (hOW (hkO x hx)).1]
  have hsub : {x | W x ∉ slitPlane} ⊆ {x | k x ≤ 0} := fun x hx =>
    le_of_not_ge fun h0 => hx (hk x h0).1
  have hbend : ∀ U U', IsBendOff {x | k x ≤ 0} U U' → IsBendOff {x | W x ∉ slitPlane} U U' :=
    fun U U' ⟨ψ, h1, h2, h3⟩ => ⟨ψ, h1, h2.mono_right hsub, h3⟩
  exact ⟨V, V', Relation.ReflTransGen.mono hbend _ _ h3, Relation.ReflTransGen.mono hbend _ _ h4,
    h5.mono hsub⟩

end FurtherProofs.ContactClass

end
