/-
An isotopy that follows the sign pattern of a family of functions, with a prescribed velocity
near their zeros.
-/
import Canon.Lemmas.Analysis.BoundedFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Following the zeros of a family of functions

A compactly supported velocity field `w`, depending on time, integrates to an isotopy. If near
each zero of a time-dependent function `Ψ` in an invariant region the derivative of `Ψ` along
`(1, w)` vanishes, the isotopy keeps the sign of `Ψ` on that region.

## Main result

* `HandleCalculus.Gamma4.exists_isotopy_keeping_sign`
-/

noncomputable section

open Set Filter Function LipschitzFlow
open scoped Topology ContDiff NNReal

namespace HandleCalculus.Gamma4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compactly supported time-dependent field integrates to a compactly supported isotopy with
smooth inverse and velocity the field; the isotopy keeps every linear function that kills the
field, and along an interval of times it keeps the sign of `Ψ` if the derivative of `Ψ` along the
field vanishes near its zeros. -/
theorem exists_isotopy_keeping_sign {w : ℝ × E → E} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) :
    ∃ θ θi : ℝ → E → E, ContDiff ℝ ∞ (fun q : ℝ × E => θ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × E => θi q.1 q.2) ∧ (∀ s p, θi s (θ s p) = p) ∧
      (∀ s p, θ s (θi s p) = p) ∧ (∀ p, θ 0 p = p) ∧
      (∀ s p, HasDerivAt (fun u => θ u p) (w (s, θ s p)) s) ∧
      (∀ (l : E →L[ℝ] ℝ), (∀ q, l (w q) = 0) → ∀ s p, l (θ s p) = l p) ∧
      (∀ p, (∀ s, w (s, p) = 0) → ∀ s, θ s p = p) ∧
      ∀ (Ψ : ℝ × E → ℝ), Differentiable ℝ Ψ → ∀ (A : Set E),
        (∀ s, ∀ p ∈ A, θ s p ∈ A) → ∀ (lo hi : ℝ),
        (∀ s ∈ Icc lo hi, ∀ p ∈ A, Ψ (s, p) = 0 →
          ∀ᶠ q in 𝓝 (s, p), fderiv ℝ Ψ q (1, w q) = 0) →
        ∀ r ∈ Icc lo hi, ∀ s ∈ Icc lo hi, ∀ p ∈ A,
          (Ψ (r, θ r p) = 0 ↔ Ψ (s, θ s p) = 0) ∧ (Ψ (r, θ r p) < 0 ↔ Ψ (s, θ s p) < 0) := by
  let V : ℝ × E → ℝ × E := fun q => (1, w q)
  obtain ⟨κ, hκ⟩ := hw.lipschitzWith_of_hasCompactSupport hwc (by simp)
  obtain ⟨C, hC⟩ := hwc.exists_bound_of_continuous hw.continuous
  have hV : LipschitzWith κ V := LipschitzWith.of_dist_le_mul fun a b => by
    simpa [V, Prod.dist_eq] using hκ.dist_le_mul a b
  have hVC : ∀ q, ‖V q‖ ≤ (max 1 C.toNNReal : ℝ≥0) := fun q => by
    simp only [V, Prod.norm_def, norm_one, NNReal.coe_max, NNReal.coe_one]
    exact max_le_max le_rfl ((hC q).trans (Real.le_coe_toNNReal C))
  obtain ⟨Φ, hΦ, h0, hd, hadd⟩ :=
    SmoothFlow.exists_contDiff_flow_of_bounded (contDiff_const.prodMk hw) hV hVC
  have hd1 : ∀ q u, HasDerivAt (fun x => (Φ x q).1) 1 u := fun q u => by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt u (hd u q)
  have hd2 : ∀ q u, HasDerivAt (fun x => (Φ x q).2) (w (Φ u q)) u := fun q u => by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt u (hd u q)
  have htime : ∀ u q, (Φ u q).1 = q.1 + u := fun u q => by
    have h := is_const_of_deriv_eq_zero (f := fun x => (Φ x q).1 - x)
      (fun x => ((hd1 q x).fun_sub (hasDerivAt_id x)).differentiableAt)
      (fun x => by simpa using ((hd1 q x).fun_sub (hasDerivAt_id x)).deriv) u 0
    simp only [h0, sub_zero] at h
    exact le_antisymm (sub_le_iff_le_add.1 h.le) (le_sub_iff_add_le.1 h.ge)
  let θ : ℝ → E → E := fun s p => (Φ s (0, p)).2
  have hθ : ∀ s p, Φ s (0, p) = (s, θ s p) := fun s p =>
    Prod.ext ((htime s (0, p)).trans (zero_add s)) rfl
  have hθd : ∀ p s, HasDerivAt (fun u => θ u p) (w (s, θ s p)) s := fun p s => by
    simpa [hθ] using hd2 (0, p) s
  refine ⟨θ, fun s p => (Φ (-s) (s, p)).2,
    contDiff_snd.comp (hΦ.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))),
    contDiff_snd.comp (hΦ.comp (contDiff_fst.neg.prodMk (contDiff_fst.prodMk contDiff_snd))),
    fun s p => ?_, fun s p => ?_, fun p => by simp [θ, h0], fun s p => hθd p s,
    fun l hl s p => ?_, fun p hp s => ?_, fun Ψ hΨ A hA lo hi hzero r hr s hs p hp => ?_⟩
  · show (Φ (-s) (s, θ s p)).2 = p
    rw [← hθ, ← hadd, neg_add_cancel, h0]
  · show θ s (Φ (-s) (s, p)).2 = p
    have h : Φ (-s) (s, p) = (0, (Φ (-s) (s, p)).2) := Prod.ext (by simp [htime]) rfl
    show (Φ s (0, (Φ (-s) (s, p)).2)).2 = p
    rw [← h, ← hadd, add_neg_cancel, h0]
  · have h : ∀ u, HasDerivAt (fun u => l (θ u p)) 0 u := fun u => by
      simpa [hl, Function.comp_def] using l.hasFDerivAt.comp_hasDerivAt u (hθd p u)
    have := is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt) (fun u => (h u).deriv) s 0
    simpa [θ, h0] using this
  · have hc : IsSol (fun _ : ℝ => V) fun u => (u, p) := fun u => by
      simpa [V, hp u] using (hasDerivAt_id u).prodMk (hasDerivAt_const u p)
    have hs : IsSol (fun _ : ℝ => V) fun u => Φ u (0, p) := fun u => hd u (0, p)
    have h := congrFun (hs.eq_of_eq (fun _ => hV) hc (s := 0) (by simp [h0])) s
    exact congrArg Prod.snd h
  · set φ : ℝ → ℝ := fun u => Ψ (u, θ u p)
    have hφd : ∀ u, HasDerivAt φ (fderiv ℝ Ψ (u, θ u p) (1, w (u, θ u p))) u := fun u =>
      (hΨ _).hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hθd p u))
    have hφc : Continuous φ := continuous_iff_continuousAt.2 fun u => (hφd u).continuousAt
    have hloc : ∀ a ∈ Icc lo hi, φ a = 0 → ∀ᶠ u in 𝓝 a, φ u = 0 := fun a ha hφa => by
      have hcurve : Tendsto (fun u => (u, θ u p)) (𝓝 a) (𝓝 (a, θ a p)) :=
        (continuousAt_id.prodMk (hθd p a).continuousAt)
      obtain ⟨r, hr, hball⟩ :=
        Metric.eventually_nhds_iff_ball.1 (hcurve.eventually (hzero a ha _ (hA a p hp) hφa))
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds a hr) fun u hu => ?_
      have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (f := φ)
        (convex_ball a r).isPreconnected (fun v _ => (hφd
            v).differentiableAt.differentiableWithinAt)
        (fun v hv => (hφd v).deriv.trans (hball v hv)) hu (Metric.mem_ball_self hr)
      exact hconst.trans hφa
    have hall : ∀ a ∈ Icc lo hi, φ a = 0 → ∀ b ∈ Icc lo hi, φ b = 0 := by
      intro a ha hφa b hb
      have : PreconnectedSpace (Icc lo hi) :=
        Subtype.preconnectedSpace isPreconnected_Icc
      have hclopen : IsClopen {u : Icc lo hi | φ u = 0} := by
        refine ⟨isClosed_eq (hφc.comp continuous_subtype_val) continuous_const,
          isOpen_iff_mem_nhds.2 fun u hu => ?_⟩
        exact continuous_subtype_val.continuousAt.preimage_mem_nhds (hloc u u.2 hu)
      have := (hclopen.eq_univ ⟨⟨a, ha⟩, hφa⟩).symm.subset (mem_univ (⟨b, hb⟩ : Icc lo hi))
      exact this
    have hneg : ∀ a ∈ Icc lo hi, ∀ b ∈ Icc lo hi, φ a < 0 → φ b < 0 := fun a ha b hb h => by
      by_contra! hcon
      obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc hφc.continuousOn (mem_uIcc_of_le h.le hcon)
      exact h.ne (hall u (uIcc_subset_Icc ha hb hu) hu0 a ha)
    exact ⟨⟨fun h => hall r hr h s hs, fun h => hall s hs h r hr⟩, hneg r hr s hs, hneg s hs r hr⟩

end HandleCalculus.Gamma4
