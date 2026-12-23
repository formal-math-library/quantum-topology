/-
The local index of a section of a pushed surface.
-/
import Canon.Knot.SurfaceEulerNumber
import Canon.Lemmas.Knot.GordonLitherland.PushedSurface
import Canon.Lemmas.Knot.GordonLitherland.TwistedStokes
import Canon.Lemmas.Knot.GordonLitherland.ZeroDensity

/-!
# The local index and the index density

At a zero of a normal section of the pushed surface that lies in the open ball, the determinant
that gives the local index is a negative multiple of the index density of the pair formed by
`pushField` and `pushHeight`, times the square of the Jacobian of the parametrisation.

## Main results

* `Knot.EdgeParam.det_mul_det_neg_of_jac`: the determinant in the parameters of a chart.
* `Knot.isLocalIndex_pushPoint_iff`: the local index is minus the sign of the index density.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter

noncomputable section

namespace Knot

/-- The determinant of the two partial derivatives of a parametrisation and of a field. -/
def frameDet (P S : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (Matrix.of ![(P (1, 0)).ofLp, (P (0, 1)).ofLp, (S (1, 0)).ofLp, (S (0, 1)).ofLp]).det

/-- A linear change of parameters multiplies the determinant by the square of its Jacobian. -/
theorem frameDet_comp (P S : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) : frameDet (P.comp A) (S.comp A) = A.det ^ 2 * frameDet P S := by
  have hlin : ∀ (B : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)) (ξ : ℝ × ℝ),
      B ξ = ξ.1 • B (1, 0) + ξ.2 • B (0, 1) := fun B ξ => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  set a := A (1, 0) with ha
  set b := A (0, 1) with hb
  have hM : Matrix.of ![(P a).ofLp, (P b).ofLp, (S a).ofLp, (S b).ofLp] =
      !![a.1, a.2, 0, 0; b.1, b.2, 0, 0; 0, 0, a.1, a.2; 0, 0, b.1, b.2] *
        Matrix.of ![(P (1, 0)).ofLp, (P (0, 1)).ofLp, (S (1, 0)).ofLp, (S (0, 1)).ofLp] := by
    rw [hlin P a, hlin P b, hlin S a, hlin S b]
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hdet : (!![a.1, a.2, 0, 0; b.1, b.2, 0, 0; 0, 0, a.1, a.2; 0, 0, b.1, b.2] :
      Matrix (Fin 4) (Fin 4) ℝ).det = A.det ^ 2 := by
    rw [EdgeParam.det_plane, ← ha, ← hb]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  simp only [frameDet, ContinuousLinearMap.comp_apply]
  rw [← ha, ← hb, hM, Matrix.det_mul, hdet]

/-- The product of a matrix with the transpose of another has as entries the inner products of
the rows. -/
theorem of_mul_transpose_of (R K : Fin 4 → EuclideanSpace ℝ (Fin 4)) :
    Matrix.of (fun i => (R i).ofLp) * (Matrix.of fun i => (K i).ofLp).transpose =
      Matrix.of fun i j => ⟪R i, K j⟫_ℝ := by
  ext i j
  simp [Matrix.mul_apply, PiLp.inner_apply, mul_comm]

variable {F C : Set (EuclideanSpace ℝ (Fin 3))} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
  {s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}

namespace EdgeParam

variable (c : EdgeParam F C)

/-- At a zero of a normal section the determinant of the chart and the index density have
opposite signs, and one vanishes only with the other. -/
theorem det_mul_det_neg_of_jac (hf : ContDiff ℝ ∞ f) (hs : ContDiff ℝ ∞ s)
    (hnorm : ∀ x ∈ F, ∀ u ∈ tangentConeAt ℝ F x, ⟪pushField f s x, u⟫_ℝ = 0)
    {q : ℝ × ℝ} (hq : q ∈ c.upper) (hlt : f (c.param q) < 1)
    (hz : s (pushPoint f (c.param q)) = 0) :
    ∃ k : ℝ, 0 < k ∧ frameDet ((fderiv ℝ (pushPoint f) (c.param q)).comp (fderiv ℝ c.param q))
      (((fderiv ℝ s (pushPoint f (c.param q))).comp (fderiv ℝ (pushPoint f) (c.param q))).comp
        (fderiv ℝ c.param q)) = -(k * c.jac (pushField f s) (pushHeight f s) q) := by
  set x := c.param q with hx
  set J := fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x with hJ
  set σ := (stereoInv x : EuclideanSpace ℝ (Fin 4)) with hσ
  set Φ' := fderiv ℝ (pushPoint f) x with hΦ'
  set u₁ := fderiv ℝ c.param q (1, 0) with hu₁
  set u₂ := fderiv ℝ c.param q (0, 1) with hu₂
  set N := c.normal q with hN
  set S := fun u => fderiv ℝ s (pushPoint f x) (Φ' u) with hS
  have hsd := ((hs.differentiable (by simp) _).hasFDerivAt).comp x
    ((contDiff_pushPoint hf).differentiable (by simp) x).hasFDerivAt
  have hSσ : ∀ u, ⟪S u, σ⟫_ℝ = fderiv ℝ (pushHeight f s) x u := by
    intro u
    have h := hsd.inner ℝ (contDiff_coe_stereoInv.differentiable (by simp) x).hasFDerivAt
    rw [show pushHeight f s = fun y => ⟪(s ∘ pushPoint f) y,
      (stereoInv y : EuclideanSpace ℝ (Fin 4))⟫_ℝ from rfl, h.fderiv]
    simp [hS, hΦ', hσ, hz]
  have hSu : ∀ u w, ⟪S u, Φ' w⟫_ℝ = ⟪fderiv ℝ (pushField f s) x u, w⟫_ℝ := by
    intro u w
    have hΦ2 := ((((contDiff_pushPoint hf).fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const w x))
    have h := hsd.inner ℝ hΦ2
    have hU := ((contDiff_pushField hf hs).differentiable (by simp) x).hasFDerivAt.inner ℝ
      (hasFDerivAt_const w x)
    have he : (fun y => ⟪pushField f s y, w⟫_ℝ) =
        fun y => ⟪(s ∘ pushPoint f) y, fderiv ℝ (pushPoint f) y w⟫_ℝ :=
      funext fun y => inner_pushField y w
    rw [he] at hU
    have h2 := congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => A u) (h.unique hU)
    simpa [hS, hΦ', hz] using h2
  have hperp : ∀ ξ η : ℝ × ℝ,
      ⟪fderiv ℝ (pushField f s) x (fderiv ℝ c.param q ξ), fderiv ℝ c.param q η⟫_ℝ = 0 := by
    intro ξ η
    have hd := (((contDiff_pushField hf hs).differentiable (by simp) x).hasFDerivAt.comp q
      (c.hasFDerivAt_param hq.1)).inner ℝ
      ((((c.contDiffOn_param.contDiffAt (c.isOpen_dom.mem_nhds hq.1)).fderiv_right (m := ∞)
        (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const η q))
    have h0 : (fun r => ⟪(pushField f s ∘ c.param) r, fderiv ℝ c.param r η⟫_ℝ) =ᶠ[𝓝 q]
        fun _ => (0 : ℝ) := by
      filter_upwards [c.isOpen_upper.mem_nhds hq] with r hr
      exact hnorm _ (c.param_mem hr.1 (le_of_lt hr.2)) _
        ((c.mem_tangentConeAt_iff hr.1 (le_of_lt hr.2)).2 (mem_range_self η))
    have hzU : pushField f s x = 0 := ((eq_zero_iff_pushHeight_pushField hf hlt).1 hz).2
    have h2 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A ξ)
      (hd.unique ((hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq h0))
    simpa [← hx, hzU] using h2
  set R : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![Φ' u₁, Φ' u₂, S u₁, S u₂] with hR
  set K : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![Φ' u₁, Φ' u₂, Φ' N, σ] with hK
  set a₁ := ⟪fderiv ℝ (pushField f s) x u₁, N⟫_ℝ with ha₁
  set a₂ := ⟪fderiv ℝ (pushField f s) x u₂, N⟫_ℝ with ha₂
  set b₁ := fderiv ℝ (pushHeight f s) x u₁ with hb₁
  set b₂ := fderiv ℝ (pushHeight f s) x u₂ with hb₂
  set G := ⟪Φ' u₁, Φ' u₁⟫_ℝ * ⟪Φ' u₂, Φ' u₂⟫_ℝ - ⟪Φ' u₁, Φ' u₂⟫_ℝ * ⟪Φ' u₁, Φ' u₂⟫_ℝ with hG
  have hRK : (Matrix.of fun i => (R i).ofLp).det * (Matrix.of fun i => (K i).ofLp).det =
      G * c.jac (pushField f s) (pushHeight f s) q := by
    have hj : c.jac (pushField f s) (pushHeight f s) q = a₁ * b₂ - a₂ * b₁ := rfl
    rw [← (Matrix.of fun i => (K i).ofLp).det_transpose, ← Matrix.det_mul, of_mul_transpose_of,
      hj, hG]
    have hmat : (Matrix.of fun i j => ⟪R i, K j⟫_ℝ) =
        !![⟪Φ' u₁, Φ' u₁⟫_ℝ, ⟪Φ' u₁, Φ' u₂⟫_ℝ, ⟪Φ' u₁, Φ' N⟫_ℝ, ⟪Φ' u₁, σ⟫_ℝ;
          ⟪Φ' u₁, Φ' u₂⟫_ℝ, ⟪Φ' u₂, Φ' u₂⟫_ℝ, ⟪Φ' u₂, Φ' N⟫_ℝ, ⟪Φ' u₂, σ⟫_ℝ;
          0, 0, a₁, b₁; 0, 0, a₂, b₂] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hR, hK, hSσ, hSu, ha₁, ha₂, hb₁, hb₂, hu₁, hu₂, hperp,
          -inner_self_eq_norm_sq_to_K]
      exact real_inner_comm _ _
    rw [hmat]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, -inner_self_eq_norm_sq_to_K]
    ring
  have hGpos : 0 < G := by
    have hind : ∀ α β : ℝ, α • Φ' u₁ + β • Φ' u₂ = 0 → α = 0 ∧ β = 0 := by
      intro α β h
      have h1 : fderiv ℝ c.param q ((α, β) : ℝ × ℝ) = 0 := by
        refine fderiv_pushPoint_injective hf hlt ?_
        rw [map_zero, show ((α, β) : ℝ × ℝ) = α • (1, 0) + β • (0, 1) by simp]
        simp only [map_add, map_smul]
        exact h
      have h2 := c.fderiv_param_injective hq.1 (h1.trans (map_zero _).symm)
      exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
    have hne : Φ' u₁ ≠ 0 := fun h => one_ne_zero (hind 1 0 (by simp [h])).1
    have hp : 0 < ⟪Φ' u₁, Φ' u₁⟫_ℝ := real_inner_self_pos.2 hne
    set w := ⟪Φ' u₁, Φ' u₁⟫_ℝ • Φ' u₂ - ⟪Φ' u₁, Φ' u₂⟫_ℝ • Φ' u₁ with hw
    have hwne : w ≠ 0 := fun h => hp.ne' (hind (-⟪Φ' u₁, Φ' u₂⟫_ℝ) ⟪Φ' u₁, Φ' u₁⟫_ℝ
      (by rw [← h, hw, neg_smul]; abel)).2
    have hww : ⟪w, w⟫_ℝ = ⟪Φ' u₁, Φ' u₁⟫_ℝ * G := by
      simp only [hw, hG, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_comm (Φ' u₁) (Φ' u₂)]
      ring
    exact pos_of_mul_pos_right (hww ▸ real_inner_self_pos.2 hwne) hp.le
  have hKneg : (Matrix.of fun i => (K i).ofLp).det < 0 := by
    have hKP : (Matrix.of fun i => (K i).ofLp) =
        !![(1 - f x) * u₁ 0, (1 - f x) * u₁ 1, (1 - f x) * u₁ 2, -fderiv ℝ f x u₁;
          (1 - f x) * u₂ 0, (1 - f x) * u₂ 1, (1 - f x) * u₂ 2, -fderiv ℝ f x u₂;
          (1 - f x) * N 0, (1 - f x) * N 1, (1 - f x) * N 2, -fderiv ℝ f x N;
          0, 0, 0, 1] * stereoFrame x := by
      have hΦu : ∀ u : EuclideanSpace ℝ (Fin 3), Φ' u =
          ((1 - f x) * u 0) • J (EuclideanSpace.single 0 1) +
          ((1 - f x) * u 1) • J (EuclideanSpace.single 1 1) +
          ((1 - f x) * u 2) • J (EuclideanSpace.single 2 1) + (-fderiv ℝ f x u) • σ := fun u => by
        have hu : u = u 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) +
            u 1 • EuclideanSpace.single 1 1 + u 2 • EuclideanSpace.single 2 1 := by
          ext i
          fin_cases i <;> simp
        rw [hΦ', fderiv_pushPoint hf, ← hJ]
        conv_lhs => enter [1, 2]; rw [hu, map_add, map_add, map_smul, map_smul, map_smul]
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, neg_smul, sub_eq_add_neg]
      ext i j
      fin_cases i <;>
        simp [hK, hΦu, stereoFrame, Matrix.mul_apply, Fin.sum_univ_four, hJ, hσ]
    have hraw : 0 < ⟪cross u₁ u₂, N⟫_ℝ := by
      have h : cross u₁ u₂ = c.rawNormal q := rfl
      rw [hN, normal, h, inner_smul_right, real_inner_self_eq_norm_sq]
      have := norm_pos_iff.2 (c.rawNormal_ne_zero hq.1)
      positivity
    rw [hKP, Matrix.det_mul]
    refine mul_neg_of_pos_of_neg ?_ (det_stereoFrame_neg x)
    have hdet : (!![(1 - f x) * u₁ 0, (1 - f x) * u₁ 1, (1 - f x) * u₁ 2, -fderiv ℝ f x u₁;
          (1 - f x) * u₂ 0, (1 - f x) * u₂ 1, (1 - f x) * u₂ 2, -fderiv ℝ f x u₂;
          (1 - f x) * N 0, (1 - f x) * N 1, (1 - f x) * N 2, -fderiv ℝ f x N;
          0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℝ).det = (1 - f x) ^ 3 * ⟪cross u₁ u₂, N⟫_ℝ := by
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, cross, PiLp.inner_apply]
      ring
    rw [hdet]
    have : 0 < 1 - f x := by linarith
    positivity
  refine ⟨G / -(Matrix.of fun i => (K i).ofLp).det, div_pos hGpos (neg_pos.2 hKneg), ?_⟩
  have hfd : frameDet (Φ'.comp (fderiv ℝ c.param q))
      (((fderiv ℝ s (pushPoint f x)).comp Φ').comp (fderiv ℝ c.param q)) =
      (Matrix.of fun i => (R i).ofLp).det := by
    simp only [frameDet, ContinuousLinearMap.comp_apply]
    congr 1
    ext i j
    fin_cases i <;> rfl
  rw [hfd]
  have hne := hKneg.ne
  field_simp
  linarith

end EdgeParam

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **The local index is minus the sign of the index density.** -/
theorem isLocalIndex_pushPoint_iff (hf : ContDiff ℝ ∞ f) (hs : ContDiff ℝ ∞ s)
    (hlt : ∀ y ∈ F, f y < 1)
    (hnorm : ∀ x ∈ F, ∀ u ∈ tangentConeAt ℝ F x, ⟪pushField f s x, u⟫_ℝ = 0)
    (c : EdgeParam F C) {x : EuclideanSpace ℝ (Fin 3)} (hxc : x ∈ c.chart.source) (hxF : x ∈ F)
    (hxC : x ∉ C) (hz : s (pushPoint f x) = 0) (k : ℤ) :
    Link.IsEulerNumber.IsLocalIndex (pushPoint f '' F) s (pushPoint f x) k ↔
      (c.jac (pushField f s) (pushHeight f s) (c.coord x) < 0 ∧ k = 1) ∨
        (0 < c.jac (pushField f s) (pushHeight f s) (c.coord x) ∧ k = -1) := by
  obtain ⟨hqd, hq0, hqp⟩ := c.coord_mem_dom hxc hxF
  set q := c.coord x with hq
  have hqu : q ∈ c.upper := ⟨hqd, lt_of_le_of_ne hq0 fun h =>
    hxC (hqp ▸ (c.param_mem_edge_iff hqd).2 h.symm)⟩
  obtain ⟨K, hK, hdet⟩ := c.det_mul_det_neg_of_jac hf hs hnorm hqu
    (by rw [hqp]; exact hlt x hxF) (by rw [hqp]; exact hz)
  rw [hqp] at hdet
  have hΦ := ((contDiff_pushPoint hf).differentiable (by simp) x).hasFDerivAt
  have hsd := (hs.differentiable (by simp) (pushPoint f x)).hasFDerivAt
  constructor
  · rintro ⟨φ, hφ, hφ0, hφF, hD⟩
    set A := fderiv ℝ (c.coord ∘ pullPoint ∘ φ) 0 with hA
    have hg : ContDiffAt ℝ 1 (c.coord ∘ pullPoint ∘ φ) 0 := by
      have h1 : ContDiffAt ℝ 1 pullPoint (φ 0) := by
        rw [hφ0]
        exact (contDiffAt_pullPoint (hlt x hxF)).of_le (by simp)
      have h2 : ContDiffAt ℝ 1 c.coord ((pullPoint ∘ φ) 0) := by
        rw [Function.comp_apply, hφ0, pullPoint_pushPoint (hlt x hxF)]
        exact (c.contDiffOn_coord.contDiffAt (c.chart.open_source.mem_nhds hxc)).of_le (by simp)
      exact h2.comp 0 (h1.comp 0 hφ)
    have hg0 : (c.coord ∘ pullPoint ∘ φ) 0 = q := by
      simp [hφ0, pullPoint_pushPoint (hlt x hxF), hq]
    have hev : φ =ᶠ[𝓝 0] pushPoint f ∘ c.param ∘ (c.coord ∘ pullPoint ∘ φ) := by
      have hsrc : ∀ᶠ r in 𝓝 (0 : ℝ × ℝ), pullPoint (φ r) ∈ c.chart.source := by
        have h1 : ContinuousAt (pullPoint ∘ φ) 0 := by
          refine ContinuousAt.comp ?_ hφ.continuousAt
          rw [hφ0]
          exact (contDiffAt_pullPoint (hlt x hxF)).continuousAt
        refine h1.eventually_mem (c.chart.open_source.mem_nhds ?_)
        rw [Function.comp_apply, hφ0, pullPoint_pushPoint (hlt x hxF)]
        exact hxc
      filter_upwards [hφF, hsrc] with r hrF hrs
      obtain ⟨y, hy, hye⟩ := hrF
      rw [← hye, pullPoint_pushPoint (hlt y hy)] at hrs
      simp [← hye, pullPoint_pushPoint (hlt y hy), (c.coord_mem_dom hrs hy).2.2]
    have hφd : HasFDerivAt φ (((fderiv ℝ (pushPoint f) x).comp (fderiv ℝ c.param q)).comp A) 0 := by
      refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
      have h2 := c.hasFDerivAt_param hqd
      rw [← hg0] at h2
      have h3 := h2.comp 0 (hg.differentiableAt one_ne_zero).hasFDerivAt
      rw [hg0] at h3
      have h4 : HasFDerivAt (pushPoint f) (fderiv ℝ (pushPoint f) x)
          ((c.param ∘ c.coord ∘ pullPoint ∘ φ) 0) := by
        rw [Function.comp_apply, hg0, hqp]
        exact hΦ
      exact h4.comp 0 h3
    have hsφ : HasFDerivAt (s ∘ φ) ((((fderiv ℝ s (pushPoint f x)).comp
        (fderiv ℝ (pushPoint f) x)).comp (fderiv ℝ c.param q)).comp A) 0 := by
      rw [← hφ0] at hsd
      have h := hsd.comp 0 hφd
      rw [hφ0] at h
      exact h
    have hframe := frameDet_comp ((fderiv ℝ (pushPoint f) x).comp (fderiv ℝ c.param q))
      (((fderiv ℝ s (pushPoint f x)).comp (fderiv ℝ (pushPoint f) x)).comp
        (fderiv ℝ c.param q)) A
    simp only [hφd.fderiv, hsφ.fderiv] at hD
    change (0 < frameDet _ _ ∧ k = 1) ∨ (frameDet _ _ < 0 ∧ k = -1) at hD
    rw [hframe, hdet] at hD
    rcases hD with ⟨h, hk⟩ | ⟨h, hk⟩
    · refine Or.inl ⟨?_, hk⟩
      nlinarith [sq_nonneg A.det, mul_nonneg (sq_nonneg A.det) hK.le]
    · refine Or.inr ⟨?_, hk⟩
      nlinarith [sq_nonneg A.det, mul_nonneg (sq_nonneg A.det) hK.le]
  · intro hcase
    set ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun r => pushPoint f (c.param (q + r)) with hψ
    have hp : HasFDerivAt c.param (fderiv ℝ c.param q) (q + 0) := by
      rw [add_zero]
      exact c.hasFDerivAt_param hqd
    have hΦ' : HasFDerivAt (pushPoint f) (fderiv ℝ (pushPoint f) x) (c.param (q + 0)) := by
      rw [add_zero, hqp]
      exact hΦ
    have hψd : HasFDerivAt ψ ((fderiv ℝ (pushPoint f) x).comp (fderiv ℝ c.param q)) 0 := by
      have h := hΦ'.comp (0 : ℝ × ℝ) (hp.comp (0 : ℝ × ℝ)
        ((hasFDerivAt_id (0 : ℝ × ℝ)).const_add q))
      simpa [hψ, Function.comp_def] using h
    have hψ0 : ψ 0 = pushPoint f x := by simp [hψ, hqp]
    have hψs : HasFDerivAt (s ∘ ψ) (((fderiv ℝ s (pushPoint f x)).comp
        (fderiv ℝ (pushPoint f) x)).comp (fderiv ℝ c.param q)) 0 := by
      rw [← hψ0] at hsd
      have h := hsd.comp 0 hψd
      rw [hψ0] at h
      exact h
    refine ⟨ψ, ?_, hψ0, ?_, ?_⟩
    · have h1 : ContDiffAt ℝ ∞ c.param (q + 0) := by
        simpa using c.contDiffOn_param.contDiffAt (c.isOpen_dom.mem_nhds hqd)
      exact ((contDiff_pushPoint hf).contDiffAt.comp (0 : ℝ × ℝ) (h1.comp (0 : ℝ × ℝ)
        (contDiffAt_const.add contDiffAt_id))).of_le (by simp)
    · have hc : ContinuousAt (fun r : ℝ × ℝ => q + r) 0 := continuousAt_const.add continuousAt_id
      filter_upwards [hc.eventually_mem (c.isOpen_upper.mem_nhds (by simpa using hqu))] with r hr
      exact mem_image_of_mem _ (c.param_mem hr.1 (le_of_lt hr.2))
    · simp only [hψd.fderiv, hψs.fderiv]
      change (0 < frameDet _ _ ∧ k = 1) ∨ (frameDet _ _ < 0 ∧ k = -1)
      rw [hdet]
      rcases hcase with ⟨h, hk⟩ | ⟨h, hk⟩
      · exact Or.inl ⟨by nlinarith, hk⟩
      · exact Or.inr ⟨by nlinarith, hk⟩

end Knot
