/-
Vector fields near the base point of a disc in a chart of a manifold.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.BasePointFields
import Canon.Lemmas.FurtherProofs.KuperbergFramed.BentFields
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The fields near the base point of a disc in a manifold

A homotopy of vectors and a field near the base point of a disc in three-space are changed such that
the homotopy never has the direction of the field. We carry this to a manifold with a frame of
vectors.

## Main results

* `FurtherProofs.KuperbergFramed.exists_frame_coordinates`: coordinates in a moving frame.
* `FurtherProofs.KuperbergFramed.exists_basePoint_fields_chart`: the fields in a manifold.
-/

open Set Metric Filter Module
open scoped Topology unitInterval

namespace FurtherProofs.KuperbergFramed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vectors with given coordinates in a frame. -/
noncomputable def frameMap (N w a : E) : ℝ × ℂ →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight N +
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight w +
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight a

@[simp] theorem frameMap_apply (N w a : E) (v : ℝ × ℂ) :
    frameMap N w a v = v.1 • N + v.2.re • w + v.2.im • a := by
  simp [frameMap]

theorem exists_equiv_eq_frameMap [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 3) {N w a : E}
    (h : LinearIndependent ℝ ![N, w, a]) :
    ∃ e : (ℝ × ℂ) ≃L[ℝ] E, (e : ℝ × ℂ →L[ℝ] E) = frameMap N w a := by
  have h1 : Function.Injective (frameMap N w a) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h2 := Fintype.linearIndependent_iff.1 h ![v.1, v.2.re, v.2.im] (by
      simpa [Fin.sum_univ_three] using hv)
    exact Prod.ext (h2 0) (Complex.ext (h2 1) (h2 2))
  have h2 : finrank ℝ (ℝ × ℂ) = finrank ℝ E := by
    rw [finrank_prod, Complex.finrank_real_complex, finrank_self, hdim]
  exact ⟨(LinearMap.linearEquivOfInjective (frameMap N w a : ℝ × ℂ →ₗ[ℝ] E) h1
    h2).toContinuousLinearEquiv, ContinuousLinearMap.ext fun v => rfl⟩

/-- Coordinates in a moving frame. -/
theorem exists_frame_coordinates [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 3) {X : Type*}
    [TopologicalSpace X] {S : Set X} {N w a : X → E} (hN : ContinuousOn N S) (hw : ContinuousOn w S)
    (ha : ContinuousOn a S) (h : ∀ x ∈ S, LinearIndependent ℝ ![N x, w x, a x]) :
    ContinuousOn (fun x => frameMap (N x) (w x) (a x)) S ∧ ∃ B : X → E →L[ℝ] ℝ × ℂ,
      ContinuousOn B S ∧ ∀ x ∈ S, (∀ v, frameMap (N x) (w x) (a x) (B x v) = v) ∧
        ∀ v, B x (frameMap (N x) (w x) (a x) v) = v := by
  have h1 : ContinuousOn (fun x => frameMap (N x) (w x) (a x)) S := by
    refine continuousOn_clm_apply.2 fun v => ?_
    simp only [frameMap_apply]
    fun_prop
  refine ⟨h1, fun x => (frameMap (N x) (w x) (a x)).inverse, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨e, he⟩ := exists_equiv_eq_frameMap hdim (h x hx)
    have h2 := (contDiffAt_map_inverse (n := 0) e).continuousAt
    rw [he] at h2
    exact ContinuousAt.comp_continuousWithinAt (f := fun x => frameMap (N x) (w x) (a x)) h2
      (h1 x hx)
  · obtain ⟨e, he⟩ := exists_equiv_eq_frameMap hdim (h x hx)
    simp only [← he, ContinuousLinearMap.inverse_equiv]
    exact ⟨fun v => e.apply_symm_apply v, fun v => e.symm_apply_apply v⟩

theorem tendsto_apply {α F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {l : Filter α} {f : α → F →L[ℝ] G} {g : α → F}
    {f₀ : F →L[ℝ] G} {g₀ : F} (hf : Tendsto f l (𝓝 f₀)) (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun x => f x (g x)) l (𝓝 (f₀ g₀)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (f₀, g₀)).comp (hf.prodMk_nhds hg)

theorem neg_mul_abs_le {s α ζ n e K C η : ℝ} (hη : 0 < η) (hK : 0 < K) (hC : 0 < C)
    (h : -(η / (2 * K)) * |s| ≤ s * (α * n + ζ * e)) (hα : |α| ≤ C) (hn : |n| ≤ η / (2 * K * C))
    (he : 0 < e) (he' : e⁻¹ ≤ K) : -η * |s| ≤ s * ζ := by
  have h1 : s * (α * n) ≤ |s| * (η / (2 * K)) := by
    calc
      _ ≤ |s| * (|α| * |n|) := by
        rw [← abs_mul, ← abs_mul]
        exact le_abs_self _
      _ ≤ |s| * (C * (η / (2 * K * C))) := by gcongr
      _ = _ := by field_simp
  have h2 : -(η / K) * |s| ≤ s * ζ * e := by
    have h3 : η / K = η / (2 * K) + η / (2 * K) := by field_simp; norm_num
    rw [h3]
    linarith
  calc
    _ = -(η / K * |s| * K) := by field_simp
    _ ≤ -(η / K * |s| * e⁻¹) := by gcongr
    _ = -(η / K) * |s| * e⁻¹ := by ring
    _ ≤ s * ζ * e * e⁻¹ := by gcongr
    _ = s * ζ := mul_inv_cancel_right₀ he.ne' _

/-- What holds near a point at all times holds near it for all times at once. -/
theorem eventually_nhds_forall_time {M : Type*} [TopologicalSpace M] {q₀ : M} {P : I × M → Prop}
    (h : ∀ t, ∀ᶠ p in 𝓝 (t, q₀), P p) : ∀ᶠ q in 𝓝 q₀, ∀ t, P (t, q) :=
  eventually_forall_time fun t => (nhds_prod_eq (x := t) (y := q₀)) ▸ h t

theorem exists_norm_lt_near {M F : Type*} [TopologicalSpace M] [NormedAddCommGroup F] {q₀ : M}
    {f : I × M → F} (h : ∀ t, ContinuousAt f (t, q₀)) : ∃ C, ∀ᶠ q in 𝓝 q₀, ∀ t, ‖f (t, q)‖ < C := by
  have h1 : Continuous fun t => f (t, q₀) := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (f := fun t => (t, q₀)) (h t) (by fun_prop)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
  refine ⟨C + 1, eventually_nhds_forall_time (P := fun p => ‖f p‖ < C + 1) fun t => ?_⟩
  exact (h t).norm.eventually_lt continuousAt_const ((hC t trivial).trans_lt (lt_add_one C))

theorem tendsto_coordinates {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    {ψ : OpenPartialHomeomorph X M} {x : X} (hx : x ∈ ψ.source) (t : I) :
    Tendsto (fun p : I × M => (p.1, ψ.symm p.2)) (𝓝 (t, ψ x)) (𝓝 (t, x)) := by
  have h := (ψ.continuousAt_symm (ψ.map_source hx)).tendsto
  rw [ψ.left_inv hx] at h
  exact (continuous_fst.tendsto (t, ψ x)).prodMk_nhds (h.comp (continuous_snd.tendsto (t, ψ x)))

/-- **Fields in a chart** which agree with given ones near its boundary give fields on the
manifold. -/
theorem exists_field_of_coordinates {M X E F : Type*} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup X] [ProperSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : OpenPartialHomeomorph X M} {r : ℝ} (hr : 0 < r)
    (hsrc : ball 0 r ⊆ ψ.source) {A : I × M → F →L[ℝ] E}
    (hA : ∀ t, ∀ x ∈ ball 0 r, ContinuousAt A (t, ψ x)) {V : I × M → E} {V' : I × X → F}
    (h : ∀ t, ∀ x ∈ ball 0 r, x ∉ ball 0 (r / 2) → A (t, ψ x) (V' (t, x)) = V (t, ψ x)) :
    ∃ W : I × M → E, (∀ t, ∀ x ∈ ball 0 r, W (t, ψ x) = A (t, ψ x) (V' (t, x))) ∧
      (∀ t, ∀ q ∉ ψ '' ball 0 (r / 2), W (t, q) = V (t, q)) ∧
      (∀ t, ∀ q ∉ ψ '' ball 0 r, ∀ᶠ p in 𝓝 (t, q), V p = W p) ∧
      ∀ t, ∀ x ∈ ball 0 r, ∀ S S' v, (∀ᶠ p in 𝓝[S] (t, ψ x), (p.1, ψ.symm p.2) ∈ S') →
        Tendsto V' (𝓝[S'] (t, x)) (𝓝 v) → Tendsto W (𝓝[S] (t, ψ x)) (𝓝 (A (t, ψ x) v)) := by
  classical
  have hsymm : ∀ x ∈ ball 0 r, ψ.symm (ψ x) = x := fun x hx => ψ.left_inv (hsrc hx)
  let W : I × M → E := fun p =>
    if p.2 ∈ ψ '' ball 0 r then A p (V' (p.1, ψ.symm p.2)) else V p
  have hW : ∀ t, ∀ x ∈ ball 0 r, W (t, ψ x) = A (t, ψ x) (V' (t, x)) := fun t x hx => by
    simp only [W, mem_image_of_mem ψ hx, if_true, hsymm x hx]
  have hout : ∀ t, ∀ q ∉ ψ '' ball 0 (r / 2), W (t, q) = V (t, q) := fun t q hq => by
    by_cases hqr : q ∈ ψ '' ball 0 r
    · obtain ⟨x, hx, rfl⟩ := hqr
      rw [hW t x hx, h t x hx fun h' => hq (mem_image_of_mem ψ h')]
    · exact if_neg hqr
  refine ⟨W, hW, hout, fun t q hq => ?_, fun t x hx S S' v hS hv => ?_⟩
  · have hsub : closedBall (0 : X) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (half_lt_self hr)
    have hK : IsClosed (ψ '' closedBall 0 (r / 2)) :=
      ((isCompact_closedBall _ _).image_of_continuousOn
        (ψ.continuousOn.mono (hsub.trans hsrc))).isClosed
    filter_upwards [(continuous_snd.tendsto (t, q)).eventually
      (hK.isOpen_compl.mem_nhds fun h => hq (image_mono hsub h))] with p hp
    exact (hout p.1 p.2 fun h => hp (image_mono ball_subset_closedBall h)).symm
  · refine (tendsto_apply ((hA t x hx).tendsto.mono_left nhdsWithin_le_nhds) (hv.comp
      (tendsto_nhdsWithin_iff.2 ⟨(tendsto_coordinates (hsrc hx) t).mono_left nhdsWithin_le_nhds,
        hS⟩))).congr' ?_
    filter_upwards [((continuous_snd.tendsto (t, ψ x)).eventually
      ((ψ.isOpen_image_of_subset_source isOpen_ball hsrc).mem_nhds
        (mem_image_of_mem ψ hx))).filter_mono nhdsWithin_le_nhds] with p hp
    exact (if_pos hp).symm

/-- **The fields near the base point of a disc**: `exists_basePoint_fields` in a
chart `ψ` of a manifold and a frame `N`, `w`, `a`. The equation of the disc has the differential
`ξ`. -/
theorem exists_basePoint_fields_chart {M E : Type*} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 3)
    {ψ : OpenPartialHomeomorph (ℝ × ℝ × ℝ) M} (h0 : 0 ∈ ψ.source) {U : Set M}
    (hU : ∀ᶠ x in 𝓝 0, ψ x ∈ U ↔ 0 < x.2.1 ∧ x.2.2 ≠ 0)
    {b N a V : I × M → E} {w : M → E} {ξ : M → E →L[ℝ] ℝ} (hb : Continuous b) (hN : Continuous N)
    (ha : Continuous a) (hw : ∀ᶠ q in 𝓝 (ψ 0), ContinuousAt w q) (hξ : ContinuousAt ξ (ψ 0))
    (hlin : ∀ t, LinearIndependent ℝ ![N (t, ψ 0), w (ψ 0), a (t, ψ 0)])
    (hξN : ∀ᶠ x in 𝓝 0, 0 ≤ x.2.1 → x.2.2 = 0 → ∀ t, ξ (ψ x) (N (t, ψ x)) = 0)
    (hξw : ∀ᶠ q in 𝓝 (ψ 0), ξ q (w q) = 0) (hξa : ∀ᶠ q in 𝓝 (ψ 0), ∀ t, 0 < ξ q (a (t, q)))
    -- the homotopy at the surface
    (hb0 : ∀ t, ∃ c : ℝ, 0 < c ∧ b (t, ψ 0) = c • N (t, ψ 0))
    (hbS : ∀ᶠ x in 𝓝 0, x.2.1 = 0 → x ≠ 0 → ∀ t, ∀ c : ℝ, 0 ≤ c → b (t, ψ x) ≠ c • N (t, ψ x))
    (hbc : ∀ᶠ x in 𝓝 0, x.2.1 = 0 → x.2.2 = 0 → x ≠ 0 → ∀ t, ∀ c d : ℝ,
      b (t, ψ x) ≠ c • N (t, ψ x) + d • a (t, ψ x))
    -- the field
    (hV : ContinuousOn V (univ ×ˢ U)) (hV1 : ∀ t, ∀ q ∈ U, ‖V (t, q)‖ = 1)
    (hVs : ∀ η > 0, ∀ᶠ x in 𝓝 0, ψ x ∈ U → ∀ t,
      -η * |x.2.2| ≤ x.2.2 * ξ (ψ x) (V (t, ψ x)))
    (hVS : ∀ᶠ x in 𝓝 0, x.2.1 = 0 → x ≠ 0 → ∀ t,
      Tendsto V (𝓝[univ ×ˢ U] (t, ψ x)) (𝓝 (N (t, ψ x))))
    (hVD : ∀ᶠ x in 𝓝 0, 0 < x.2.1 → x.2.2 = 0 → ∀ t, ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ v,
      Tendsto V (𝓝[{q | q.2 ∈ U ∧ 0 < ε * (ψ.symm q.2).2.2}] (t, ψ x)) (𝓝 v) ∧
        0 < ε * ξ (ψ x) v ∧ (t = 0 ∨ t = 1 → ∀ c : ℝ, 0 ≤ c → b (t, ψ x) ≠ c • v))
    (h01 : ∀ᶠ x in 𝓝 0, ψ x ∈ U → ∀ t, t = 0 ∨ t = 1 → ∀ c d : ℝ, 0 ≤ c → 0 ≤ d * x.2.2 →
      b (t, ψ x) ≠ c • V (t, ψ x) + d • a (t, ψ x)) {O : Set M} (hO : O ∈ 𝓝 (ψ 0)) :
    ∃ r > 0, ball 0 r ⊆ ψ.source ∧ ψ '' ball 0 r ⊆ O ∧ ∃ b' V' : I × M → E,
      (∀ t, ∀ q ∉ ψ '' ball 0 (r / 2), b' (t, q) = b (t, q) ∧ V' (t, q) = V (t, q)) ∧
      (∀ t, t = 0 ∨ t = 1 → ∀ q, b' (t, q) = b (t, q)) ∧
      Continuous b' ∧ ContinuousOn V' (univ ×ˢ U) ∧
      (∀ t, ∀ x ∈ ball 0 r, ψ x ∈ U → V' (t, ψ x) ≠ 0) ∧
      (∀ t, t = 0 ∨ t = 1 → ∀ x ∈ ball 0 r, ψ x ∈ U → ∀ c : ℝ, 0 ≤ c →
        b (t, ψ x) ≠ c • V' (t, ψ x)) ∧
      (∀ t, ∀ x ∈ ball 0 r, x.2.1 ≤ 0 → b' (t, ψ x) ≠ 0 ∧
        ∀ᶠ q in 𝓝 (b' (t, ψ x)) ×ˢ 𝓝 (t, ψ x), q.2.2 ∈ U → ∀ c : ℝ, 0 ≤ c → q.1 ≠ c • V' q.2) ∧
      ∀ t, ∀ x ∈ ball 0 r, 0 < x.2.1 → x.2.2 = 0 → ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ v,
        Tendsto V' (𝓝[{q | q.2 ∈ U ∧ 0 < ε * (ψ.symm q.2).2.2}] (t, ψ x)) (𝓝 v) ∧
          0 < ε * ξ (ψ x) v ∧ (t = 0 ∨ t = 1 → ∀ c : ℝ, 0 ≤ c → b (t, ψ x) ≠ c • v) := by
  -- the coordinates in the frame
  have hlin' : ∀ᶠ q in 𝓝 (ψ 0), ∀ t, LinearIndependent ℝ ![N (t, q), w q, a (t, q)] := by
    refine eventually_nhds_forall_time
      (P := fun p => LinearIndependent ℝ ![N p, w p.2, a p]) fun t => ?_
    have h1 : ContinuousAt (fun p : I × M => ![N p, w p.2, a p]) (t, ψ 0) := by
      refine continuousAt_pi.2 fun i => ?_
      fin_cases i
      · exact hN.continuousAt
      · exact ContinuousAt.comp (f := Prod.snd) (x := (t, ψ 0)) hw.self_of_nhds continuousAt_snd
      · exact ha.continuousAt
    exact h1.eventually (isOpen_setOfPred_linearIndependent.mem_nhds (hlin t))
  obtain ⟨O₁, hO₁, hO₁o, h0O₁⟩ := eventually_nhds_iff.1 (hw.and hlin')
  have hS : IsOpen (univ ×ˢ O₁ : Set (I × M)) := isOpen_univ.prod hO₁o
  obtain ⟨hA, B, hB, hAB⟩ := exists_frame_coordinates hdim (S := univ ×ˢ O₁) (N := N)
    (w := fun p => w p.2) (a := a) hN.continuousOn (fun p hp => by
      exact (ContinuousAt.comp (f := Prod.snd) (x := p) (hO₁ p.2 hp.2).1
        continuousAt_snd).continuousWithinAt) ha.continuousOn fun p hp => (hO₁ p.2 hp.2).2 p.1
  obtain ⟨A, hA', hAN⟩ : ∃ A : I × M → ℝ × ℂ →L[ℝ] E, (fun p => frameMap (N p) (w p.2) (a p)) = A ∧
      ∀ p v, A p v = v.1 • N p + v.2.re • w p.2 + v.2.im • a p := ⟨_, rfl, fun p v => by simp⟩
  have hAB1 : ∀ t, ∀ q ∈ O₁, ∀ v, A (t, q) (B (t, q) v) = v := fun t q hq => by
    rw [← hA']
    exact (hAB (t, q) ⟨trivial, hq⟩).1
  have hAB2 : ∀ t, ∀ q ∈ O₁, ∀ v, B (t, q) (A (t, q) v) = v := fun t q hq => by
    rw [← hA']
    exact (hAB (t, q) ⟨trivial, hq⟩).2
  rw [hA'] at hA
  clear hAB
  have hAc : ∀ t, ∀ q ∈ O₁, ContinuousAt A (t, q) := fun t q hq =>
    hA.continuousAt (hS.mem_nhds ⟨trivial, hq⟩)
  have hBc : ∀ t, ∀ q ∈ O₁, ContinuousAt B (t, q) := fun t q hq =>
    hB.continuousAt (hS.mem_nhds ⟨trivial, hq⟩)
  obtain ⟨C, hC, hCA, hCB⟩ : ∃ C > 0, (∀ᶠ q in 𝓝 (ψ 0), ∀ t, ‖A (t, q)‖ ≤ C) ∧
      ∀ᶠ q in 𝓝 (ψ 0), ∀ t, ‖B (t, q)‖ ≤ C := by
    obtain ⟨C₁, hC₁⟩ := exists_norm_lt_near fun t => hAc t (ψ 0) h0O₁
    obtain ⟨C₂, hC₂⟩ := exists_norm_lt_near fun t => hBc t (ψ 0) h0O₁
    refine ⟨max (max C₁ C₂) 1, lt_max_of_lt_right one_pos, hC₁.mono fun q hq t => ?_,
      hC₂.mono fun q hq t => ?_⟩
    · exact (hq t).le.trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hq t).le.trans ((le_max_right _ _).trans (le_max_left _ _))
  -- coordinates of the vectors of the frame
  have hBN : ∀ t, ∀ q ∈ O₁, B (t, q) (N (t, q)) = (1, 0) := fun t q hq => by
    rw [← hAB2 t q hq (1, 0), hAN]
    simp
  have hψ : Tendsto ψ (𝓝 0) (𝓝 (ψ 0)) := ψ.continuousAt h0
  -- the first coordinate of the homotopy is positive
  have hb1 : ∀ᶠ q in 𝓝 (ψ 0), ∀ t, 0 < (B (t, q) (b (t, q))).1 := by
    refine eventually_nhds_forall_time (P := fun p => 0 < (B p (b p)).1) fun t => ?_
    have h1 : ContinuousAt (fun p => (B p (b p)).1) (t, ψ 0) :=
      ((hBc t (ψ 0) h0O₁).clm_apply hb.continuousAt).fst
    refine continuousAt_const.eventually_lt h1 ?_
    obtain ⟨c, hc, h2⟩ := hb0 t
    rw [h2, map_smul, hBN t _ h0O₁]
    simpa using hc
  have hall := (ψ.open_source.eventually_mem h0).and ((hψ.eventually hO).and
    ((hψ.eventually (hO₁o.mem_nhds h0O₁)).and (hU.and (hξN.and ((hψ.eventually hξw).and
      ((hψ.eventually hξa).and (hbS.and (hbc.and (hVS.and (hVD.and (h01.and ((hψ.eventually hb1).and
        ((hψ.eventually hCA).and (hψ.eventually hCB))))))))))))))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 hall
  simp only [forall_and] at hr'
  obtain ⟨hsrc, hrO, hrO₁, hU, hξN, hξw, hξa, hbS, hbc, hVS, hVD, h01, hb1, hCA, hCB⟩ := hr'
  have hξN' : ∀ t, ξ (ψ 0) (N (t, ψ 0)) = 0 := hξN 0 (mem_ball_self hr) le_rfl rfl
  have hξa' : ∀ t, 0 < ξ (ψ 0) (a (t, ψ 0)) := hξa 0 (mem_ball_self hr)
  -- the fields in coordinates
  let U₀ : Set (ℝ × ℝ × ℝ) := {x ∈ ball 0 r | 0 < x.2.1 ∧ x.2.2 ≠ 0}
  have hU₀ : ∀ x ∈ ball 0 r, ψ x ∈ U ↔ x ∈ U₀ := fun x hx =>
    (hU x hx).trans ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
  let χ : I × (ℝ × ℝ × ℝ) → I × M := fun p => (p.1, ψ p.2)
  have hχ : ∀ t, ∀ x ∈ ball 0 r, ContinuousAt χ (t, x) := fun t x hx =>
    continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (x := (t, x))
      (ψ.continuousAt (hsrc x hx)) continuousAt_snd)
  have hBχ : ∀ t, ∀ x ∈ ball 0 r, ContinuousAt (fun p => B (χ p)) (t, x) := fun t x hx =>
    ContinuousAt.comp (f := χ) (x := (t, x)) (hBc t (ψ x) (hrO₁ x hx)) (hχ t x hx)
  have hχU : MapsTo χ (univ ×ˢ U₀) (univ ×ˢ U) := fun p hp =>
    ⟨trivial, (hU₀ p.2 hp.2.1).2 hp.2⟩
  -- a vector and its coordinates
  have hdec : ∀ t, ∀ x ∈ ball 0 r, ∀ v, v = (B (t, ψ x) v).1 • N (t, ψ x) +
      (B (t, ψ x) v).2.re • w (ψ x) + (B (t, ψ x) v).2.im • a (t, ψ x) := fun t x hx v => by
    conv_lhs => rw [← hAB1 t (ψ x) (hrO₁ x hx) v, hAN]
  have hξv : ∀ t, ∀ x ∈ ball 0 r, ∀ v, ξ (ψ x) v =
      (B (t, ψ x) v).1 * ξ (ψ x) (N (t, ψ x)) + (B (t, ψ x) v).2.im * ξ (ψ x) (a (t, ψ x)) :=
    fun t x hx v => by
      conv_lhs => rw [hdec t x hx v]
      simp [hξw x hx]
  obtain ⟨b', V', h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_basePoint_fields hr
    (U := U₀) rfl (b := fun p => B (χ p) (b (χ p))) (V := fun p => B (χ p) (V (χ p)))
    (fun p hp => ((hBχ p.1 p.2 hp.2).clm_apply
      (hb.continuousAt.comp (hχ p.1 p.2 hp.2))).continuousWithinAt)
    (fun t x hx => hb1 x hx t) (fun t => by
      obtain ⟨c, -, h⟩ := hb0 t
      change (B (t, ψ 0) (b (t, ψ 0))).2 = 0
      rw [h, map_smul, hBN t _ h0O₁]
      simp)
    (fun t x hx hx0 hx1 h => hbS x hx hx0 hx1 t _ (hb1 x hx t).le (by
      have h' : (B (t, ψ x) (b (t, ψ x))).2 = 0 := h
      conv_lhs => rw [hdec t x hx (b (t, ψ x)), h']
      simp))
    (fun t x hx hx0 hx1 hx2 h => hbc x hx hx0 hx1 hx2 t _ _ (by
      have h' : (B (t, ψ x) (b (t, ψ x))).2.re = 0 := h
      conv_lhs => rw [hdec t x hx (b (t, ψ x)), h', zero_smul, add_zero]))
    (fun p hp => (hBχ p.1 p.2 hp.2.1).continuousWithinAt.clm_apply
      ((hV (χ p) (hχU hp)).comp (hχ p.1 p.2 hp.2.1).continuousWithinAt hχU))
    hC
    (fun t x hx => by
      have h : ‖V (t, ψ x)‖ = 1 := hV1 t (ψ x) ((hU₀ x hx.1).2 hx)
      refine ⟨(inv_le_iff_one_le_mul₀' hC).2 ?_, ?_⟩
      · rw [← h]
        conv_lhs => rw [← hAB1 t (ψ x) (hrO₁ x hx.1) (V (t, ψ x))]
        exact (A (t, ψ x)).le_of_opNorm_le (hCA x hx.1 t) _
      · exact ((B (t, ψ x)).le_of_opNorm_le (hCB x hx.1 t) _).trans_eq (by rw [h, mul_one]))
    (fun η hη => by
      obtain ⟨K, hK⟩ := exists_norm_lt_near (f := fun p => (ξ p.2 (a p))⁻¹) (q₀ := ψ 0) fun t =>
        (tendsto_apply (hξ.tendsto.comp (continuous_snd.tendsto (t, ψ 0))) ha.continuousAt).inv₀
          (hξa' t).ne'
      have hK0 : 0 < K := (norm_nonneg _).trans_lt (hK.self_of_nhds 0)
      have hδ : ∀ᶠ q in 𝓝 (ψ 0), ∀ t, |ξ q (N (t, q))| < η / (2 * K * C) := by
        refine eventually_nhds_forall_time (P := fun p => |ξ p.2 (N p)| < η / (2 * K * C))
          fun t => ?_
        have h : Tendsto (fun p : I × M => |ξ p.2 (N p)|) (𝓝 (t, ψ 0)) (𝓝 |ξ (ψ 0) (N (t, ψ 0))|) :=
          (tendsto_apply (hξ.tendsto.comp (continuous_snd.tendsto (t, ψ 0))) hN.continuousAt).abs
        rw [hξN' t, abs_zero] at h
        exact h.eventually_lt_const (by positivity)
      filter_upwards [hVs (η / (2 * K)) (by positivity), hψ.eventually hK, hψ.eventually hδ]
        with x h1 h2 h3 hx t
      have h4 := h1 ((hU₀ x hx.1).2 hx) t
      rw [hξv t x hx.1] at h4
      refine neg_mul_abs_le hη hK0 hC h4 ?_ (h3 t).le (hξa x hx.1 t)
        ((le_abs_self _).trans (h2 t).le)
      refine (norm_fst_le (B (t, ψ x) (V (t, ψ x)))).trans
        (((B (t, ψ x)).le_of_opNorm_le (hCB x hx.1 t) _).trans_eq ?_)
      rw [hV1 t (ψ x) ((hU₀ x hx.1).2 hx), mul_one])
    (fun t x hx hx0 hx1 => by
      have h := (hVS x hx hx0 hx1 t).comp (tendsto_nhdsWithin_iff.2
        ⟨(hχ t x hx).tendsto.mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun p hp => hχU hp⟩)
      have h' := tendsto_apply ((hBχ t x hx).tendsto.mono_left nhdsWithin_le_nhds) h
      rwa [show B (χ (t, x)) (N (t, ψ x)) = (1, 0) from hBN t _ (hrO₁ x hx)] at h')
    (fun t x hx hx0 hx1 ε hε => by
      obtain ⟨v, hv, hv1, hv2⟩ := hVD x hx hx0 hx1 t ε hε
      refine ⟨B (t, ψ x) v, ?_, ?_, fun ht c hc h => hv2 ht c hc ?_⟩
      · refine tendsto_apply ((hBχ t x hx).tendsto.mono_left nhdsWithin_le_nhds) (hv.comp
          (tendsto_nhdsWithin_iff.2 ⟨(hχ t x hx).tendsto.mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun p hp => ⟨(hU₀ p.2 hp.1.1).2 hp.1, ?_⟩⟩))
        have h : ψ.symm (ψ p.2) = p.2 := ψ.left_inv (hsrc p.2 hp.1.1)
        exact h.symm ▸ hp.2
      · rw [hξv t x hx, hξN x hx hx0.le hx1 t, mul_zero, zero_add, ← mul_assoc] at hv1
        exact pos_of_mul_pos_left hv1 (hξa x hx t).le
      · have h' : B (t, ψ x) (b (t, ψ x)) = c • B (t, ψ x) v := h
        rw [← hAB1 t (ψ x) (hrO₁ x hx) (b (t, ψ x)), h', map_smul, hAB1 t (ψ x) (hrO₁ x hx)])
    (fun t ht x hx c d hc hd h => h01 x hx.1 ((hU₀ x hx.1).2 hx) t ht c d hc hd (by
      have h' : B (t, ψ x) (b (t, ψ x)) =
        c • B (t, ψ x) (V (t, ψ x)) + (0, (d : ℂ) * Complex.I) := h
      rw [← hAB1 t (ψ x) (hrO₁ x hx.1) (b (t, ψ x)), h', map_add, map_smul,
        hAB1 t (ψ x) (hrO₁ x hx.1), hAN]
      simp))
  -- the new fields
  have hsrc' : ball 0 r ⊆ ψ.source := hsrc
  obtain ⟨b₂, hb₂, hb₃, hb₄, hb₅⟩ := exists_field_of_coordinates hr hsrc'
    (fun t x hx => hAc t _ (hrO₁ x hx)) (V := b) (V' := b') fun t x hx hx' => by
      rw [(h1 t x hx').1]
      exact hAB1 t _ (hrO₁ x hx) _
  obtain ⟨V₂, hV₂, hV₃, hV₄, hV₅⟩ := exists_field_of_coordinates hr hsrc'
    (fun t x hx => hAc t _ (hrO₁ x hx)) (V := V) (V' := V') fun t x hx hx' => by
      rw [(h1 t x hx').2]
      exact hAB1 t _ (hrO₁ x hx) _
  have hnear : ∀ t, ∀ x ∈ ball 0 r, ∀ᶠ p : I × M in 𝓝 (t, ψ x), p.2 ∈ ψ '' ball 0 r :=
    fun t x hx => (continuous_snd.tendsto (t, ψ x)).eventually
      ((ψ.isOpen_image_of_subset_source isOpen_ball hsrc').mem_nhds (mem_image_of_mem ψ hx))
  have hU₁ : ∀ q ∈ ψ '' ball 0 r, q ∈ U → ψ.symm q ∈ U₀ := by
    rintro _ ⟨x, hx, rfl⟩ hq
    rw [ψ.left_inv (hsrc x hx)]
    exact (hU₀ x hx).1 hq
  refine ⟨r, hr, hsrc, image_subset_iff.2 hrO, b₂, V₂, fun t q hq => ⟨hb₃ t q hq, hV₃ t q hq⟩,
    fun t ht q => ?_, continuous_iff_continuousAt.2 fun p => ?_, fun p hp => ?_,
    fun t x hx hxU h => ?_, fun t ht x hx hxU c hc h => ?_, fun t x hx hx0 => ?_,
    fun t x hx hx0 hx1 ε hε => ?_⟩
  · by_cases hq : q ∈ ψ '' ball 0 r
    · obtain ⟨x, hx, rfl⟩ := hq
      rw [hb₂ t x hx, h2 t ht x]
      exact hAB1 t _ (hrO₁ x hx) _
    · exact (hb₄ t q hq).self_of_nhds.symm
  · obtain ⟨t, q⟩ := p
    by_cases hq : q ∈ ψ '' ball 0 r
    · obtain ⟨x, hx, rfl⟩ := hq
      have h := hb₅ t x hx univ univ (b' (t, x)) (.of_forall fun _ => trivial) (by
        rw [nhdsWithin_univ]
        exact (h3.continuousAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial, hx⟩)).tendsto)
      rwa [nhdsWithin_univ, ← hb₂ t x hx] at h
    · exact hb.continuousAt.congr (hb₄ t q hq)
  · obtain ⟨t, q⟩ := p
    by_cases hq : q ∈ ψ '' ball 0 r
    · obtain ⟨x, hx, rfl⟩ := hq
      rw [ContinuousWithinAt, hV₂ t x hx]
      refine hV₅ t x hx _ (univ ×ˢ U₀) _ ?_ (h4 (t, x) ⟨trivial, (hU₀ x hx).1 hp.2⟩)
      filter_upwards [eventually_mem_nhdsWithin,
        (hnear t x hx).filter_mono nhdsWithin_le_nhds] with p hp hp'
      exact ⟨trivial, hU₁ _ hp' hp.2⟩
    · exact (hV _ hp).congr_of_eventuallyEq (((hV₄ t q hq).filter_mono nhdsWithin_le_nhds).mono
        fun p hp => hp.symm) (hV₄ t q hq).self_of_nhds.symm
  · rw [hV₂ t x hx] at h
    refine h5 t x ((hU₀ x hx).1 hxU) ?_
    rw [← hAB2 t _ (hrO₁ x hx) (V' (t, x)), h, map_zero]
  · rw [hV₂ t x hx] at h
    refine h6 t ht x ((hU₀ x hx).1 hxU) c hc ?_
    rw [h2 t ht x]
    change B (t, ψ x) (b (t, ψ x)) = _
    rw [h, map_smul, hAB2 t _ (hrO₁ x hx)]
  · obtain ⟨h, h'⟩ := h7 t x hx hx0
    have h9 : B (t, ψ x) (b₂ (t, ψ x)) = b' (t, x) := by
      rw [hb₂ t x hx, hAB2 t _ (hrO₁ x hx)]
    refine ⟨fun h10 => h (by rw [← h9, h10, map_zero]), ?_⟩
    have hG : Tendsto (fun q : E × I × M => (B q.2 q.1, q.2.1, ψ.symm q.2.2))
        (𝓝 (b₂ (t, ψ x)) ×ˢ 𝓝 (t, ψ x)) (𝓝 (b' (t, x)) ×ˢ 𝓝 (t, x)) := by
      refine Tendsto.prodMk ?_ ((tendsto_coordinates (hsrc x hx) t).comp tendsto_snd)
      rw [← h9]
      exact tendsto_apply ((hBc t _ (hrO₁ x hx)).tendsto.comp tendsto_snd) tendsto_fst
    filter_upwards [hG.eventually h', tendsto_snd.eventually (hnear t x hx)]
    rintro ⟨e, s, _⟩ hq ⟨y, hy, rfl⟩ hqU c hc h10
    rw [ψ.left_inv (hsrc y hy)] at hq
    refine hq ((hU₀ y hy).1 hqU) c hc ?_
    rw [h10, hV₂ s y hy, map_smul, hAB2 s _ (hrO₁ y hy)]
  · obtain ⟨v, hv, hv1, hv2⟩ := h8 t x hx hx0 hx1 ε hε
    have h9 : B (t, ψ x) (A (t, ψ x) v) = v := hAB2 t _ (hrO₁ x hx) v
    refine ⟨A (t, ψ x) v, hV₅ t x hx _ _ v ?_ hv, ?_, fun ht c hc h => hv2 ht c hc ?_⟩
    · filter_upwards [eventually_mem_nhdsWithin,
        (hnear t x hx).filter_mono nhdsWithin_le_nhds] with p hp hp'
      exact ⟨hU₁ _ hp' hp.1, hp.2⟩
    · rw [hξv t x hx, h9, hξN x hx hx0.le hx1 t, mul_zero, zero_add, ← mul_assoc]
      exact mul_pos hv1 (hξa x hx t)
    · change B (t, ψ x) (b (t, ψ x)) = _
      rw [h, map_smul, h9]

end FurtherProofs.KuperbergFramed
