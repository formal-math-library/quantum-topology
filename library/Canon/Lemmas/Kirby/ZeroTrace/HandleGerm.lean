/-
The map of the handle read through the inverse of the map of the ball.
-/
import Canon.Lemmas.Kirby.ZeroTrace.Seam
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The handle near the attaching region

Composed with the seam inverse, the map of the handle extends to a smooth map `Λ` of `ℂ × ℂ`
which is `T` on the attaching region, has bijective differential there, and sends the outward
vector of the handle into the ball.

## Main result

* `Kirby.TraceGluing.exists_handleGerm`: the germ.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Kirby.TraceGluing

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] (G : TraceGluing T W)

include G

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- **The germ of the handle.**  Let `L` be a smooth map of `W` into `ℝ⁴` which is injective with
bijective differential on the open set `O` around the points `T (t, b)`, `‖b‖ ≤ r`, and inverts
the map of the ball there.  Then the composite with the map of the handle extends to a smooth map
of `ℂ × ℂ` with bijective differential at these points, pointing inwards. -/
theorem exists_handleGerm {r : ℝ} (hr : r < 1) {L : W → EuclideanSpace ℝ (Fin 4)} {O : Set W}
    (hL : ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ L) (hO : IsOpen O)
    (hLd : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ L x)
    (hseam : ∀ p ∈ seamSet T r, G.ball p ∈ O)
    (hLg : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, G.ball p ∈ O → L (G.ball p) = p)
    (hout : ∀ x ∈ O, ‖L x‖ ≤ 1 → G.ball (L x) = x) :
    ∃ (Λ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (U : Set (ℂ × ℂ)), IsOpen U ∧ ContDiff ℝ ∞ Λ ∧
      (∀ (a : Circle) (b : ℂ), ‖b‖ ≤ r → ((a : ℂ), b) ∈ U) ∧
      (∀ q ∈ U, ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ 1 → G.handle q ∈ O ∧ Λ q = L (G.handle q)) ∧
      (∀ (a : Circle) (b : ℂ), ((a : ℂ), b) ∈ U → ‖b‖ ≤ 1 →
        Λ ((a : ℂ), b) = tubePoint T (a, b)) ∧
      ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ r → Bijective (fderiv ℝ Λ ((a : ℂ), b)) ∧
        ⟪Λ ((a : ℂ), b), fderiv ℝ Λ ((a : ℂ), b) ((a : ℂ), 0)⟫_ℝ < 0 := by
  classical
  set D : Set (ℂ × ℂ) := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 with hD
  have hmemD : ∀ {q : ℂ × ℂ}, ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ 1 → q ∈ D := fun h1 h2 =>
    ⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2⟩
  obtain ⟨U₁, hU₁, hU₁eq⟩ := (continuousOn_iff'.1 G.continuousOn_handle) O hO
  set C₀ : Set (ℂ × ℂ) := (fun p : Circle × ℂ => ((p.1 : ℂ), p.2)) '' (univ ×ˢ closedBall 0 r)
  have hC₀ : IsCompact C₀ := (isCompact_univ.prod (isCompact_closedBall 0 r)).image (by fun_prop)
  set U₂ : Set (ℂ × ℂ) := U₁ ∩ {q | ‖q.2‖ < 1} ∩ {q | q.1 ≠ 0} with hU₂
  have hU₂o : IsOpen U₂ := (hU₁.inter (isOpen_lt continuous_snd.norm continuous_const)).inter
    (isOpen_ne.preimage continuous_fst)
  have hC₀U : C₀ ⊆ U₂ := by
    rintro _ ⟨⟨a, b⟩, ⟨-, hb⟩, rfl⟩
    have hb1 : ‖b‖ < 1 := (mem_closedBall_zero_iff.1 hb).trans_lt hr
    refine ⟨⟨?_, hb1⟩, Circle.coe_ne_zero a⟩
    have : ((a : ℂ), b) ∈ G.handle ⁻¹' O ∩ D := by
      refine ⟨?_, hmemD a.norm_coe.le hb1.le⟩
      show G.handle ((a : ℂ), b) ∈ O
      rw [← G.ball_tubePoint hb1.le]
      exact hseam _ ⟨(a, b), ⟨mem_univ _, hb⟩, rfl⟩
    exact (hU₁eq.subset this).1
  have hO₂ : ∀ q ∈ U₂, q ∈ D → G.handle q ∈ O := fun q hq hqD =>
    (hU₁eq.superset ⟨hq.1.1, hqD⟩).1
  obtain ⟨C₂, hC₂, hC₀C₂, hC₂U⟩ := exists_compact_between hC₀ hU₂o hC₀U
  have hoff : ∀ q : ℂ × ℂ, ‖q.2‖ < 1 → q ∉ sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 :=
    fun q hq h => hq.ne (mem_sphere_zero_iff_norm.1 h.2)
  set ρ : ℂ × ℂ → ℝ := fun q => 1 - ‖q.1‖ ^ 2 with hρdef
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst)
  have hiff : ∀ q : ℂ × ℂ, ‖q.2‖ < 1 → (q ∈ D ↔ 0 ≤ ρ q) := fun q hq => by
    simp [D, ρ, sq_le_one_iff₀ (norm_nonneg q.1), hq.le]
  have hsmooth : ContDiffOn ℝ ∞ (L ∘ G.handle) (U₂ ∩ {q | 0 ≤ ρ q}) := fun q hq => by
    have hqD := (hiff q hq.1.1.2).2 hq.2
    exact (contMDiffWithinAt_iff_contDiffWithinAt.1
      (hL.contMDiffAt.comp_contMDiffWithinAt q (G.handle_diffeo q ⟨hqD, hoff q hq.1.1.2⟩).1)).mono
      fun y hy => (hiff y hy.1.1.2).2 hy.2
  have hρv : ∀ q : ℂ × ℂ, fderiv ℝ ρ q (q.1, 0) = -2 * ‖q.1‖ ^ 2 := fun q => by
    have hd : HasFDerivAt ρ
        (-((2 • innerSL ℝ q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) q :=
      ((hasStrictFDerivAt_norm_sq q.1).hasFDerivAt.comp q
        (hasFDerivAt_fst (𝕜 := ℝ))).const_sub 1
    rw [hd.fderiv]
    simp
  obtain ⟨Λ, hΛ, hΛeq⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local
    (I := 𝓘(ℝ, ℂ × ℂ)) (C := C₂ ∩ D)
    (hC₂.isClosed.inter (isClosed_closedBall.prod isClosed_closedBall)) (f := L ∘ G.handle)
    (by
      intro q hq
      have hq2 := hC₂U hq.1
      obtain ⟨g, O', hO', hqO', hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_of_regular
        hU₂o hq2 hρ.contDiffOn (v := (q.1, 0)) (by
          rw [hρv]
          have : q.1 ≠ 0 := hq2.2
          simpa using this) (hU₂o.mem_nhds hq2) hsmooth
      exact ⟨O', hO'.mem_nhds hqO', g, contMDiffOn_iff_contDiffOn.2 hg, fun y hy =>
        hgf y hy.1 ((hiff y (hC₂U hy.2.1).1.2).1 hy.2.2)⟩)
  have hΛ' : ContDiff ℝ ∞ Λ := hΛ.contDiff
  have hU : ∀ q ∈ interior C₂, q ∈ D → G.handle q ∈ O ∧ Λ q = L (G.handle q) := fun q hq hqD =>
    ⟨hO₂ q (hC₂U (interior_subset hq)) hqD, hΛeq ⟨interior_subset hq, hqD⟩⟩
  have htube : ∀ (a : Circle) (b : ℂ), ((a : ℂ), b) ∈ interior C₂ → ‖b‖ ≤ 1 →
      Λ ((a : ℂ), b) = tubePoint T (a, b) := fun a b hq hb => by
    obtain ⟨h1, h2⟩ := hU _ hq (hmemD a.norm_coe.le hb)
    rw [h2, ← G.ball_tubePoint hb]
    rw [← G.ball_tubePoint hb] at h1
    exact hLg _ (mem_closedBall_zero_iff.2 (norm_tubePoint T _).le) h1
  refine ⟨Λ, interior C₂, isOpen_interior, hΛ', fun a b hb =>
    hC₀C₂ ⟨(a, b), ⟨mem_univ _, mem_closedBall_zero_iff.2 hb⟩, rfl⟩,
    fun q hq h1 h2 => hU q hq (hmemD h1 h2), htube, fun a b hb => ?_⟩
  set q : ℂ × ℂ := ((a : ℂ), b) with hqdef
  have hb1 : ‖b‖ < 1 := hb.trans_lt hr
  have hqC : q ∈ interior C₂ := hC₀C₂ ⟨(a, b), ⟨mem_univ _, mem_closedBall_zero_iff.2 hb⟩, rfl⟩
  have hqD : q ∈ D := hmemD a.norm_coe.le hb1.le
  obtain ⟨hqO, hqΛ⟩ := hU q hqC hqD
  have hΛd : HasFDerivAt Λ (fderiv ℝ Λ q) q := (hΛ'.differentiable (by simp) q).hasFDerivAt
  -- bijectivity
  have hbij : Bijective (fderiv ℝ Λ q) := by
    obtain ⟨-, A, hA, hAb⟩ := G.handle_diffeo q ⟨hqD, hoff q hb1⟩
    set dL := mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) L (G.handle q)
    have hdL : Bijective dL := by
      have h := ((hLd _ hqO).mfderivToContinuousLinearEquiv (by simp)).bijective
      have e := (hLd _ hqO).mfderivToContinuousLinearEquiv_coe (by simp)
      convert! h using 1
    obtain ⟨M, hM, hMw⟩ : ∃ M : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4),
        HasFDerivWithinAt (L ∘ G.handle) M D q ∧ ∀ w, M w = dL (A w) :=
      ⟨dL.comp A, hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
        ((hL.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt q hA), fun _ => rfl⟩
    have hud : UniqueDiffWithinAt ℝ D q :=
      uniqueDiffOn_convex ((convex_closedBall _ _).prod (convex_closedBall _ _))
        (by
          rw [interior_prod_eq, interior_closedBall _ one_ne_zero]
          exact ⟨0, mem_ball_self one_pos, mem_ball_self one_pos⟩) q hqD
    have heq : (L ∘ G.handle) =ᶠ[𝓝[D] q] Λ := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_interior.mem_nhds hqC), self_mem_nhdsWithin]
        with y hy hyD using (hU y hy hyD).2.symm
    rw [show fderiv ℝ Λ q = M from hud.eq hΛd.hasFDerivWithinAt
      (hM.congr_of_eventuallyEq heq.symm hqΛ)]
    rw [show ⇑M = dL ∘ A from funext hMw]
    exact hdL.comp hAb
  refine ⟨hbij, ?_⟩
  -- the derivative of the squared norm
  set x := Λ q with hx
  have hx1 : ‖x‖ = 1 := by rw [hx, htube a b hqC hb1.le]; exact norm_tubePoint T _
  have hdir : ∀ {γ : ℝ → ℂ × ℂ} {γ' : ℂ × ℂ}, HasDerivAt γ γ' 0 → γ 0 = q →
      HasDerivAt (fun t => ‖Λ (γ t)‖ ^ 2) (2 * ⟪x, fderiv ℝ Λ q γ'⟫_ℝ) 0 := fun hγ h0 => by
    have := (hΛd.comp_hasDerivAt_of_eq 0 hγ h0.symm).norm_sq
    simpa [h0] using this
  have hconst : ∀ {γ : ℝ → ℂ × ℂ} {γ' : ℂ × ℂ}, HasDerivAt γ γ' 0 → γ 0 = q →
      (∀ t, ‖(γ t).1‖ = 1) → ⟪x, fderiv ℝ Λ q γ'⟫_ℝ = 0 := fun {γ γ'} hγ h0 h1 => by
    have hnear : (fun t => ‖Λ (γ t)‖ ^ 2) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ interior C₂ :=
        hγ.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by rwa [h0]))
      filter_upwards [hev] with t ht
      have hb' : ‖(γ t).2‖ ≤ 1 := (hC₂U (interior_subset ht)).1.2.le
      have := htube ⟨(γ t).1, mem_sphere_zero_iff_norm.2 (h1 t)⟩ (γ t).2 ht hb'
      rw [show Λ (γ t) = _ from this, norm_tubePoint, one_pow]
    have := (hdir hγ h0).unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hnear)
    linarith
  have hle : ⟪x, fderiv ℝ Λ q ((a : ℂ), 0)⟫_ℝ ≤ 0 := by
    have hl : HasDerivAt (fun t : ℝ => q + t • (-((a : ℂ), (0 : ℂ)))) (-((a : ℂ), (0 : ℂ))) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-((a : ℂ), (0 : ℂ)))).const_add q
    have h := hdir hl (by simp)
    have h0 : 0 ≤ 2 * ⟪x, fderiv ℝ Λ q (-((a : ℂ), (0 : ℂ)))⟫_ℝ := by
      refine ge_of_tendsto h.tendsto_slope_zero_right ?_
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), q + t • (-((a : ℂ), (0 : ℂ))) ∈ interior C₂ :=
        nhdsWithin_le_nhds (hl.continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds (by simpa using hqC)))
      filter_upwards [hev, Ioo_mem_nhdsGT one_pos] with t ht ht01
      simp only [zero_add, zero_smul, add_zero, ← hx, hx1, one_pow, smul_eq_mul]
      refine mul_nonneg (inv_nonneg.2 ht01.1.le) (sub_nonneg.2 ?_)
      set y := q + t • (-((a : ℂ), (0 : ℂ))) with hy
      have hy1 : ‖y.1‖ < 1 := by
        have : y.1 = ((1 - t : ℝ) : ℂ) * a := by
          simp [y, q]
          ring
        rw [this, norm_mul, a.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [ht01.1, ht01.2]
      have hy2 : ‖y.2‖ ≤ 1 := by simpa [y, q] using hb1.le
      obtain ⟨hyO, hyΛ⟩ := hU y ht (hmemD hy1.le hy2)
      rw [hyΛ, one_le_sq_iff₀ (norm_nonneg _)]
      by_contra hlt
      exact G.ball_ne_handle (not_le.1 hlt).le hy1 hy2 (hout _ hyO (not_le.1 hlt).le)
    rw [map_neg, inner_neg_right] at h0
    linarith
  refine lt_of_le_of_ne hle fun h0 => ?_
  -- otherwise the differential would miss the normal of the sphere
  obtain ⟨v, hv⟩ := hbij.2 x
  have hall : ⟪x, fderiv ℝ Λ q v⟫_ℝ = 0 := by
    set c := v.1 * starRingEnd ℂ (a : ℂ) with hc
    have hdecomp : v = c.re • ((a : ℂ), (0 : ℂ)) +
        ((c.im • ((a : ℂ) * Complex.I), (0 : ℂ)) + ((0 : ℂ), v.2)) := by
      have hna : (a : ℂ) * starRingEnd ℂ (a : ℂ) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, a.norm_coe]
        simp
      have : v.1 = (a : ℂ) * c := by
        rw [hc, ← mul_assoc, mul_comm (a : ℂ) v.1, mul_assoc, hna, mul_one]
      ext1
      · simp only [Prod.fst_add, Prod.smul_fst, add_zero, Complex.real_smul]
        conv_lhs => rw [this, ← Complex.re_add_im c]
        ring
      · simp
    rw [hdecomp, map_add, map_add, map_smul, inner_add_right, inner_add_right,
      real_inner_smul_right, h0]
    have hrot : HasDerivAt (fun t : ℝ => ((a : ℂ) * Complex.exp ((t * c.im : ℝ) * Complex.I), b))
        (c.im • ((a : ℂ) * Complex.I), (0 : ℂ)) 0 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const c.im).ofReal_comp).mul_const Complex.I).cexp
      have := this.const_mul (a : ℂ)
      simpa [Complex.real_smul, mul_comm, mul_left_comm, mul_assoc] using this
    have hpar : HasDerivAt (fun t : ℝ => ((a : ℂ), b + t • v.2)) ((0 : ℂ), v.2) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const _ _)
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add b)
    rw [hconst hrot (by simp [q]) (fun t => by
        rw [norm_mul, a.norm_coe, one_mul]; exact Complex.norm_exp_ofReal_mul_I _),
      hconst hpar (by simp [q]) fun t => a.norm_coe]
    simp
  rw [hv, real_inner_self_eq_norm_sq, hx1] at hall
  norm_num at hall

end Kirby.TraceGluing
