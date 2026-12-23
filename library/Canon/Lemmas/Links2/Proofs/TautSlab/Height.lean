import Canon.Bridge.Proofs.Sutured.NotTaut.Basic
import Canon.Lemmas.Links2.Proofs.TautSlab.Copy
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndLevel

/-!
# Functions on a slab and sided heights on its copy

A function on the manifold with regular zeros in the slab and the right signs on the edge is a sided
height of the copy of the slab. Conversely the zero set of each sided height is the zero set of such
a function.

## Main results

* `Published2.Links.TautSlab.IsSlabCopy.isSidedHeight_comp`
* `Published2.Links.TautSlab.IsSlabCopy.exists_extension`
-/

open scoped Manifold ContDiff
open Set Filter Function Topology

noncomputable section

namespace Published2.Links.TautSlab

open Canon.Sutured Published2.Links.Sutured _root_.Sutured.NotTaut

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : _root_.Sutured.SuturedManifold o}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o₀ : Manifold.Orientation (𝓡 3) N} {φ : N → ℂ} {δ : ℝ} {e : M → N}

/-- A function on the manifold that separates the two parts of the edge of the slab, with regular
zeros in the slab.  Here `φ` takes values in the unit circle, so that the edge `|φ - 1|² = δ` has
one part below the real axis and one above, and does not meet the axis. -/
structure IsSeparating (φ : N → ℂ) (δ : ℝ) (g : N → ℝ) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g
  /-- The zeros in the slab are regular. -/
  regular : ∀ x, δ ≤ Complex.normSq (φ x - 1) → g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0
  /-- The function is positive on the part of the edge below the axis and negative on the other. -/
  sign : ∀ x, Complex.normSq (φ x - 1) = δ → g x ≠ 0 ∧ (0 < g x ↔ (φ x).im < 0)

namespace IsSlabCopy

/-- A separating function is a sided height of the copy of the slab. -/
theorem isSidedHeight_comp (hc : IsSlabCopy γ o₀ φ δ e) (hφ : ∀ y, ‖φ y‖ = 1) (hδ : IsThin φ δ)
    {g : N → ℝ} (hg : IsSeparating φ δ g) : IsSidedHeight γ (g ∘ e) := by
  refine ⟨⟨hg.contMDiff.comp hc.contMDiff, fun x hx => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · refine exists_mfderiv_comp_ne_zero hc hδ.isCompactSide
      ((hg.contMDiff _).mdifferentiableAt (by simp)) (hg.regular _ (sub_nonneg.1
        (hc.range_eq.subset (mem_range_self x))) hx) fun h => ?_
    exact absurd hx (hg.sign _ (sub_eq_zero.1 h)).1
  · obtain ⟨h1, h2⟩ := (hc.mem_rMinus_iff hφ hδ.pos hδ.lt_one.le x).1 hx
    obtain ⟨h3, h4⟩ := hg.sign _ h1
    exact lt_of_le_of_ne (not_lt.1 fun h => (h4.1 h).not_gt h2) h3
  · obtain ⟨h1, h2⟩ := (hc.mem_rPlus_iff hφ hδ.pos hδ.lt_one.le x).1 hx
    exact (hg.sign _ h1).2.2 h2

/-- **Extension of sided heights.** The zero set of a sided height of the copy of a slab is the zero
set of a separating function. -/
theorem exists_extension [T2Space N] (hc : IsSlabCopy γ o₀ φ δ e) (hφ : IsCircleSheet φ)
    (hδ : IsThin φ δ) {G : M → ℝ} (hG : IsSidedHeight γ G) :
    ∃ g : N → ℝ, IsSeparating φ δ g ∧ e ⁻¹' (g ⁻¹' {0}) = G ⁻¹' {0} := by
  obtain ⟨σ, hσ, hσ0, hσ1, hσm, -, hσp, hσz⟩ := Canon.exists_signProfile
  have hR := hc.surfaceR_eq hφ.norm_eq_one hδ.pos hδ.lt_one.le
  have hGc := hG.contMDiff.continuous
  -- the height is large on the boundary after scaling
  have hG0 : ∀ x ∈ (𝓡∂ 3).boundary M, G x ≠ 0 := fun x hx => by
    rcases hR.superset hx with hx | hx
    exacts [(hG.pos_of_mem x hx).ne', (hG.neg_of_mem x hx).ne]
  obtain ⟨k, hk, hkG⟩ : ∃ k > 0, ∀ x ∈ (𝓡∂ 3).boundary M, 1 < k * |G x| := by
    rcases ((𝓡∂ 3).boundary M).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => (h.subset hx).elim⟩
    obtain ⟨x₀, hx₀, hmin⟩ := ((𝓡∂ 3).isClosed_boundary (M := M) (n := ∞)
      (by simp)).isCompact.exists_isMinOn h hGc.abs.continuousOn
    have h0 := abs_pos.2 (hG0 x₀ hx₀)
    refine ⟨2 / |G x₀|, by positivity, fun x hx => ?_⟩
    rw [div_mul_eq_mul_div, lt_div_iff₀ h0, one_mul]
    linarith [isMinOn_iff.1 hmin x hx]
  -- the function near the edge and outside the slab
  have hs : 0 < δ - δ ^ 2 / 4 := by nlinarith [hδ.pos, hδ.lt_one]
  let l : ℝ := 2 / √(δ - δ ^ 2 / 4)
  let b : N → ℝ := fun y => σ (l * -(φ y).im)
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b := hσ.contMDiff.comp
    (contMDiff_const.mul ((Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff).neg))
  -- near the boundary the two functions agree
  have hbc : Continuous fun x => l * -(φ (e x)).im := continuous_const.mul
    (Complex.continuous_im.comp (hφ.contMDiff.continuous.comp hc.contMDiff.continuous)).neg
  have hev : ∀ x ∈ (𝓡∂ 3).boundary M, ∀ᶠ y in 𝓝 x, σ (k * G y) = b (e y) := fun x hx => by
    have h1 := (re_eq_and_im_sq (hφ.norm_eq_one _) ((hc.mem_boundary_iff x).1 hx)).2
    have h2 := hkG x hx
    have h3 : l * |(φ (e x)).im| = 2 := by
      rw [← Real.sqrt_sq_eq_abs, h1, div_mul_cancel₀ _ (Real.sqrt_pos.2 hs).ne']
    rcases hR.superset hx with hx | hx
    · rw [abs_of_pos (hG.pos_of_mem x hx)] at h2
      rw [abs_of_neg ((hc.mem_rPlus_iff hφ.norm_eq_one hδ.pos hδ.lt_one.le x).1 hx).2] at h3
      filter_upwards [continuousAt_const.eventually_lt (continuous_const.mul hGc).continuousAt h2,
          continuousAt_const.eventually_lt hbc.continuousAt (one_lt_two.trans_eq h3.symm)]
        with y h4 h5
      exact (hσ1 _ h4.le).trans (hσ1 _ h5.le).symm
    · rw [abs_of_neg (hG.neg_of_mem x hx)] at h2
      rw [abs_of_pos ((hc.mem_rMinus_iff hφ.norm_eq_one hδ.pos hδ.lt_one.le x).1 hx).2] at h3
      filter_upwards [(continuous_const.mul hGc).continuousAt.eventually_lt continuousAt_const
          (show k * G x < -1 by linarith), hbc.continuousAt.eventually_lt continuousAt_const
          (show l * -(φ (e x)).im < -1 by linarith)] with y h4 h5
      exact (hσm _ h4.le).trans (hσm _ h5.le).symm
  let U : TopologicalSpace.Opens M :=
    ⟨(𝓡∂ 3).interior M, (𝓡∂ 3).isOpen_interior (M := M) (n := ∞) (by simp)⟩
  let J : U → N := fun m => e m
  have hJ : IsLocalDiffeomorph (𝓡∂ 3) (𝓡 3) ∞ J := fun m =>
    (Manifold.isLocalDiffeomorph_subtype_val _ m).comp _ _
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) m.2
        (Eventually.of_forall hc.contMDiff) ⟨hc.injective_mfderiv _, surjective_mfderiv hc _⟩)
  have hJi : Injective J := fun x y h => Subtype.ext (hc.isEmbedding.injective h)
  let W : Set M := interior {x | σ (k * G x) = b (e x)}
  have hext : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (extend J (fun m : U => σ (k * G m) - b (e m)) 0) := by
    refine Manifold.contMDiff_extend_zero_of_isClosed_image hJ hJi (K := Subtype.val ⁻¹' Wᶜ)
      (((hσ.contMDiff.comp (contMDiff_const.mul hG.contMDiff)).sub (hb.comp hc.contMDiff)).comp
        contMDiff_subtype_val) ?_ fun m hm => sub_eq_zero.2
          (interior_subset (s := {x | σ (k * G x) = b (e x)}) (notMem_compl_iff.1 hm))
    rw [show J '' (Subtype.val ⁻¹' Wᶜ) = e '' Wᶜ from ?_]
    · exact (isOpen_interior.isClosed_compl.isCompact.image hc.contMDiff.continuous).isClosed
    · exact Subset.antisymm (fun y ⟨m, hm, h⟩ => ⟨m, hm, h⟩)
        fun y ⟨m, hm, h⟩ => ⟨⟨m, ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint m).resolve_right
          fun h' => hm (mem_interior_iff_mem_nhds.2 (hev m h'))⟩, hm, h⟩
  let g : N → ℝ := fun y => b y + extend J (fun m : U => σ (k * G m) - b (e m)) 0 y
  have hge : ∀ x, g (e x) = σ (k * G x) := fun x => by
    rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint x with hx | hx
    · show b (e x) + extend J _ 0 (J ⟨x, hx⟩) = _
      rw [hJi.extend_apply, add_sub_cancel]
    · show b (e x) + extend J _ 0 (e x) = _
      rw [extend_apply' _ _ _ fun ⟨m, hm⟩ => disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary
        (hc.isEmbedding.injective hm ▸ m.2) hx, Pi.zero_apply, add_zero, (hev x hx).self_of_nhds]
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := hb.add hext
  refine ⟨g, ⟨hgs, fun y hy h0 h => ?_, fun y hy => ?_⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := hc.range_eq.superset (sub_nonneg.2 hy)
    rw [hge, hσz, mul_eq_zero, or_iff_right hk.ne'] at h0
    obtain ⟨v, -, hv⟩ := hG.regular x h0
    have hnear : g ∘ e =ᶠ[𝓝 x] fun y => k * G y := by
      filter_upwards [(continuous_const.mul hGc).abs.continuousAt.eventually_lt continuousAt_const
        (show |k * G x| < 1 / 2 by simp [h0])] with y hy
      exact (hge y).trans (hσ0 _ hy.le)
    have hd : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (g ∘ e) x = 0 := by
      rw [mfderiv_comp x (I' := 𝓡 3) ((hgs _).mdifferentiableAt (by simp))
        ((hc.contMDiff x).mdifferentiableAt (by simp)), h]
      exact ContinuousLinearMap.zero_comp _
    rw [hnear.mfderiv_eq] at hd
    have hG' := (((hG.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul k).mfderiv
    let c : ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v
    have h1 : k * c = 0 := congrArg (fun L => L v) (hG'.symm.trans hd)
    exact hv ((mul_eq_zero.1 h1).resolve_left hk.ne')
  · obtain ⟨x, rfl⟩ := hc.range_eq.superset (sub_nonneg.2 hy.ge)
    rw [hge, hσp, mul_pos_iff_of_pos_left hk]
    have hx := (hc.mem_boundary_iff x).2 hy
    refine ⟨fun h => hG0 x hx ?_, fun h => ?_, fun h => hG.pos_of_mem x
      ((hc.mem_rPlus_iff hφ.norm_eq_one hδ.pos hδ.lt_one.le x).2 ⟨hy, h⟩)⟩
    · rwa [hσz, mul_eq_zero, or_iff_right hk.ne'] at h
    · exact ((hc.mem_rPlus_iff hφ.norm_eq_one hδ.pos hδ.lt_one.le x).1
        ((hR.superset hx).resolve_right fun hx => (hG.neg_of_mem x hx).not_gt h)).2
  · ext x
    show g (e x) = 0 ↔ G x = 0
    rw [hge, hσz, mul_eq_zero, or_iff_right hk.ne']

end IsSlabCopy

end Published2.Links.TautSlab
