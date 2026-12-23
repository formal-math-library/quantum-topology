/-
Coordinates near a simple fold of a family of functions of two variables.
-/
import Canon.Lemmas.Analysis.DefiningQuotient
import Canon.Lemmas.Analysis.MorseLemma
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.ParametricMorse

/-!
# Coordinates near a simple fold

Near a simple fold a function of two variables and of the time `t` is, in coordinates `x` and `y`
that depend smoothly on the time, the sum of `± y ^ 2 / 2` and of a function of `x` whose
derivative is a positive multiple of `ν t - x ^ 2`.  Here `ν` vanishes at the time of the fold, with
nonzero derivative.

## Main results

* `KnotContact.exists_fold`: the two changes of variables, one after the other.
* `KnotContact.IsFoldPoint.exists_coordinates`: the coordinates.
-/

open Set Filter ParametricMorse
open scoped ContDiff Topology

noncomputable section

namespace KnotContact

/-- The normal form of a fold, for a function `F` of the time `t` and of two variables `x` and `y`,
the first of which spans the kernel of the second derivative.  The new variables are given by the
functions `X` and `Y`. -/
theorem exists_fold {F : (ℝ × ℝ) × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {t₀ : ℝ}
    (hx : fderiv ℝ F ((t₀, 0), 0) ((0, 1), 0) = 0) (hy : fderiv ℝ F ((t₀, 0), 0) (0, 1) = 0)
    (hxx : fderiv ℝ (fun z => fderiv ℝ F z ((0, 1), 0)) ((t₀, 0), 0) ((0, 1), 0) = 0)
    (hxy : fderiv ℝ (fun z => fderiv ℝ F z ((0, 1), 0)) ((t₀, 0), 0) (0, 1) = 0)
    (hyx : fderiv ℝ (fun z => fderiv ℝ F z (0, 1)) ((t₀, 0), 0) ((0, 1), 0) = 0)
    (hyy : fderiv ℝ (fun z => fderiv ℝ F z (0, 1)) ((t₀, 0), 0) (0, 1) ≠ 0)
    (hxxx : fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ F z ((0, 1), 0)) z ((0, 1), 0))
      ((t₀, 0), 0) ((0, 1), 0) ≠ 0)
    (hxt : fderiv ℝ (fun z => fderiv ℝ F z ((0, 1), 0)) ((t₀, 0), 0) ((1, 0), 0) ≠ 0) :
    ∃ (ε κ : ℝ) (ν : ℝ → ℝ) (X : ℝ × ℝ → ℝ) (Y : (ℝ × ℝ) × ℝ → ℝ), |ε| = 1 ∧ |κ| = 1 ∧
      ContDiff ℝ ∞ ν ∧ ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ Y ∧ ν t₀ = 0 ∧ deriv ν t₀ ≠ 0 ∧
      X (t₀, 0) = 0 ∧ 0 < κ * fderiv ℝ X (t₀, 0) (0, 1) ∧
      Y ((t₀, 0), 0) = 0 ∧ 0 < fderiv ℝ Y ((t₀, 0), 0) (0, 1) ∧
      (∀ᶠ q in 𝓝 (t₀, 0), fderiv ℝ (fun p => F (p, Y (p, 0))) (q.1, X q) (0, 1) =
        κ * (ν q.1 - q.2 ^ 2) / 2) ∧
      ∀ᶠ q in 𝓝 ((t₀, 0), 0), F (q.1, Y q) = F (q.1, Y (q.1, 0)) + ε * q.2 ^ 2 / 2 := by
  obtain ⟨ε, Y, hε, hY, hY0, hYd, hYc, hYs⟩ := exists_square hF hy hyy
  have hS : ContDiff ℝ ∞ fun p => Y (p, 0) := hY.comp (contDiff_id.prodMk contDiff_const)
  have hdir : ∀ {Φ : (ℝ × ℝ) × ℝ → ℝ}, ContDiff ℝ ∞ Φ → ∀ e, ContDiff ℝ ∞ fun z => fderiv ℝ Φ z e :=
    fun hΦ e => (hΦ.fderiv_right (by simp)).clm_apply contDiff_const
  have hD := hdir hF ((0, 1), 0)
  have hη : fderiv ℝ (fun p => Y (p, 0)) (t₀, 0) (0, 1) = 0 := by
    have h := fderiv_graph (hdir hF (0, 1)) hS (t₀, 0) (0, 1)
    rw [hY0, hyx, zero_add, Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ)) hYc] at h
    simpa [hyy] using h
  set f : ℝ × ℝ → ℝ := fun p => fderiv ℝ F (p, Y (p, 0)) ((0, 1), 0) with hf_def
  have hf : ContDiff ℝ ∞ f := hD.comp (contDiff_id.prodMk hS)
  have hfx := fun p => fderiv_graph hD hS p (0, 1)
  have hf1 : fderiv ℝ f (t₀, 0) (0, 1) = 0 := by rw [hfx, hY0, hxx, hxy, mul_zero, add_zero]
  have hmul : ∀ {a η b : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ η → ContDiff ℝ ∞ b →
      η (t₀, 0) = 0 → b (t₀, 0) = 0 →
      fderiv ℝ (fun p => a p + η p * b p) (t₀, 0) (0, 1) = fderiv ℝ a (t₀, 0) (0, 1) := by
    intro a η b ha hη hb h h'
    have hd : HasFDerivAt (fun p => a p + η p * b p) _ (t₀, 0) :=
      (ha.differentiable (by simp) (t₀, 0)).hasFDerivAt.add
        ((hη.differentiable (by simp) (t₀, 0)).hasFDerivAt.mul
          (hb.differentiable (by simp) (t₀, 0)).hasFDerivAt)
    simp [hd.fderiv, h, h']
  have hf2 : fderiv ℝ (fun p => fderiv ℝ f p (0, 1)) (t₀, 0) (0, 1) ≠ 0 := by
    have hA := fderiv_graph (hdir hD ((0, 1), 0)) hS (t₀, 0) (0, 1)
    rw [hη, zero_mul, add_zero, hY0] at hA
    rw [funext hfx]
    exact ((hmul ((hdir hD _).comp (contDiff_id.prodMk hS))
      ((hS.fderiv_right (by simp)).clm_apply contDiff_const)
      ((hdir hD _).comp (contDiff_id.prodMk hS)) hη (by simpa [hY0] using hxy)).trans hA).trans_ne
      hxxx
  obtain ⟨κ, X, hκ, hX, hX0, hXd, hXc, hXs⟩ := exists_square hf hf1 hf2
  have hκ2 : κ * κ = 1 := by rw [← abs_mul_abs_self, hκ, one_mul]
  have hX1 : ContDiff ℝ ∞ fun t => X (t, 0) := hX.comp (contDiff_id.prodMk contDiff_const)
  refine ⟨ε, -κ, fun t => -2 * κ * f (t, X (t, 0)), fun q => X (q.1, -κ * q.2), Y, hε,
    by rw [abs_neg, hκ], contDiff_const.mul (hf.comp (contDiff_id.prodMk hX1)),
    hX.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)), hY, ?_, ?_, ?_, ?_, hY0, hYd,
    ?_, hYs⟩
  · simp [hX0, hf_def, hY0, hx]
  · have h := fderiv_graph hf hX1 t₀ 1
    rw [hX0, hf1, mul_zero, add_zero] at h
    have h' := fderiv_graph hD hS (t₀, 0) (1, 0)
    rw [hY0, hxy, mul_zero, add_zero] at h'
    rw [deriv_const_mul_field, ← fderiv_apply_one_eq_deriv, h]
    exact mul_ne_zero (mul_ne_zero (by norm_num) fun h => by simp [h] at hκ) (h'.trans_ne hxt)
  · simp [hX0]
  · have h : HasFDerivAt (fun q : ℝ × ℝ => X (q.1, -κ * q.2)) _ (t₀, 0) :=
      HasFDerivAt.comp (t₀, (0 : ℝ)) (hX.differentiable (by simp) _).hasFDerivAt
        (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul (-κ)))
    have h' := map_smul (fderiv ℝ X (t₀, 0)) (-κ) (0, 1)
    rw [h.fderiv]
    simp at h' ⊢
    rw [h']
    nlinarith
  · have hc : Tendsto (fun q : ℝ × ℝ => (q.1, -κ * q.2)) (𝓝 (t₀, 0)) (𝓝 (t₀, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have hc' : Tendsto (fun q : ℝ × ℝ => (q.1, X (q.1, -κ * q.2))) (𝓝 (t₀, 0)) (𝓝 (t₀, 0)) :=
      Continuous.tendsto' (by have := hX.continuous; fun_prop) _ _ (by simp [hX0])
    filter_upwards [hc.eventually hXs, hc'.eventually hYc] with q h1 h2
    rw [fderiv_graph hF hS, h2, mul_zero, add_zero]
    refine h1.trans ?_
    linear_combination (κ * q.2 ^ 2 / 2 - f (q.1, X (q.1, 0))) * hκ2

/-- Near a simple fold a family of functions is, in linear coordinates, a smooth function as in
`exists_fold`. -/
theorem IsFoldPoint.exists_linear {G : ℝ → ℝ × ℝ → ℝ} {t₀ : ℝ} {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (h0 : (t₀, 0, 0) ∈ O) (hG : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ => G x.1 x.2) O)
    (h : IsFoldPoint G t₀ 0) :
    ∃ (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (F : (ℝ × ℝ) × ℝ → ℝ), Function.Injective A ∧ ContDiff ℝ ∞ F ∧
      (∀ᶠ z in 𝓝 ((t₀, 0), 0), F z = G z.1.1 (A (z.1.2, z.2))) ∧
      fderiv ℝ F ((t₀, 0), 0) ((0, 1), 0) = 0 ∧ fderiv ℝ F ((t₀, 0), 0) (0, 1) = 0 ∧
      fderiv ℝ (fun z => fderiv ℝ F z ((0, 1), 0)) ((t₀, 0), 0) ((0, 1), 0) = 0 ∧
      fderiv ℝ (fun z => fderiv ℝ F z ((0, 1), 0)) ((t₀, 0), 0) (0, 1) = 0 ∧
      fderiv ℝ (fun z => fderiv ℝ F z (0, 1)) ((t₀, 0), 0) ((0, 1), 0) = 0 ∧
      fderiv ℝ (fun z => fderiv ℝ F z (0, 1)) ((t₀, 0), 0) (0, 1) ≠ 0 ∧
      fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ F z ((0, 1), 0)) z ((0, 1), 0))
        ((t₀, 0), 0) ((0, 1), 0) ≠ 0 ∧
      fderiv ℝ (fun z => fderiv ℝ F z ((0, 1), 0)) ((t₀, 0), 0) ((1, 0), 0) ≠ 0 := by
  obtain ⟨hc, v, hv, hv3, hvt⟩ := h
  obtain ⟨H, hH, hHG⟩ := DefiningQuotient.exists_contDiff_eventuallyEq hO h0 hG
  have hdir : ∀ {Φ : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ ∞ Φ → ∀ e, ContDiff ℝ ∞ fun z => fderiv ℝ Φ z e :=
    fun hΦ e => (hΦ.fderiv_right (by simp)).clm_apply contDiff_const
  have h1 : ∀ᶠ z in 𝓝 (t₀, (0 : ℝ × ℝ)), ∀ b, fderiv ℝ (G z.1) z.2 b = fderiv ℝ H z (0, b) := by
    filter_upwards [hHG.eventuallyEq_nhds] with z hz b
    have h : (fun y => H (z.1, y)) =ᶠ[𝓝 z.2] G z.1 :=
      (Continuous.tendsto' (by fun_prop) _ _ rfl :
        Tendsto (fun y => (z.1, y)) (𝓝 z.2) (𝓝 z)).eventually hz
    have h' : HasFDerivAt (fun y => H (z.1, y)) _ z.2 :=
      (hH.differentiable (by simp) (z.1, z.2)).hasFDerivAt.comp z.2
        (hasFDerivAt_prodMk_right z.1 z.2)
    rw [← h.fderiv_eq, h'.fderiv]
    simp
  have hsnd : Tendsto (fun y : ℝ × ℝ => (t₀, y)) (𝓝 0) (𝓝 (t₀, 0)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have hb : ∀ b, fderiv ℝ H (t₀, 0) (0, b) = 0 := fun b => by rw [← h1.self_of_nhds, hc]; rfl
  -- the derivatives along the plane of a time
  have hpl : ∀ {Φ : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ ∞ Φ → ∀ y, HasFDerivAt (fun y => Φ (t₀, y))
      ((fderiv ℝ Φ (t₀, y)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) y := fun hΦ y =>
    (hΦ.differentiable (by simp) (t₀, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right t₀ y)
  have hGd : ContDiffAt ℝ ∞ (G t₀) 0 :=
    (hG.contDiffAt (hO.mem_nhds h0)).comp (0 : ℝ × ℝ) (contDiffAt_const.prodMk contDiffAt_id)
  have h2 : ∀ a b, fderiv ℝ (fun z => fderiv ℝ H z (0, b)) (t₀, 0) (0, a) =
      fderiv ℝ (fderiv ℝ (G t₀)) 0 a b := by
    intro a b
    have e1 : HasFDerivAt (fun y => fderiv ℝ (G t₀) y b) _ 0 :=
      ((hGd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply
        (hasFDerivAt_const b 0)
    have e2 : (fun y => fderiv ℝ (G t₀) y b) =ᶠ[𝓝 0] fun y => fderiv ℝ H (t₀, y) (0, b) :=
      (hsnd.eventually h1).mono fun y hy => hy b
    have e3 := DFunLike.congr_fun (e1.unique ((hpl (hdir hH (0, b)) 0).congr_of_eventuallyEq e2)) a
    simpa using e3.symm
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp [iteratedDeriv_succ] at hv3
  have h3 : fderiv ℝ (fun z => fderiv ℝ (fun z => fderiv ℝ H z (0, v)) z (0, v)) (t₀, 0)
      (0, v) ≠ 0 := by
    have hd : ∀ {Φ : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ ∞ Φ →
        deriv (fun c : ℝ => Φ (t₀, c • v)) = fun c => fderiv ℝ Φ (t₀, c • v) (0, v) := fun hΦ =>
      funext fun c => by
        have := (hpl hΦ (c • v)).comp_hasDerivAt c ((hasDerivAt_id c).smul_const v)
        simpa using HasDerivAt.deriv (f := fun c : ℝ => _) this
    have e : (fun c : ℝ => G t₀ (0 + c • v)) =ᶠ[𝓝 0] fun c => H (t₀, c • v) := by
      have hc : Tendsto (fun c : ℝ => (t₀, c • v)) (𝓝 0) (𝓝 (t₀, 0)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [hc.eventually hHG] with c hc
      rw [zero_add, hc]
    rw [e.iteratedDeriv_eq] at hv3
    simpa [iteratedDeriv_succ, hd hH, hd (hdir hH _), hd (hdir (hdir hH _) _)] using hv3
  have h4 : fderiv ℝ (fun z => fderiv ℝ H z (0, v)) (t₀, 0) (1, 0) ≠ 0 := by
    have hc : Tendsto (fun s : ℝ => (s, (0 : ℝ × ℝ))) (𝓝 t₀) (𝓝 (t₀, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    have e : (fun s => fderiv ℝ (G s) 0 v) =ᶠ[𝓝 t₀] fun s => fderiv ℝ H (s, 0) (0, v) :=
      (hc.eventually h1).mono fun s hs => hs v
    have h := ((hdir hH (0, v)).differentiable (by simp) (t₀, 0)).hasFDerivAt.comp_hasDerivAt t₀
      ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (0 : ℝ × ℝ)))
    rwa [e.deriv_eq, HasDerivAt.deriv (f := fun s => fderiv ℝ H (s, 0) (0, v)) h] at hvt
  -- the linear coordinates
  let A : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-v.2, v.1)
  have hA : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have e1 : u.1 * v.1 + u.2 * -v.2 = 0 := congrArg Prod.fst hu
    have e2 : u.1 * v.2 + u.2 * v.1 = 0 := congrArg Prod.snd hu
    have hn : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := fun hn => hv0 <| Prod.ext
      ((pow_eq_zero_iff two_ne_zero).1 (by nlinarith [sq_nonneg v.1, sq_nonneg v.2]))
      ((pow_eq_zero_iff two_ne_zero).1 (by nlinarith [sq_nonneg v.1, sq_nonneg v.2]))
    exact Prod.ext
      ((mul_eq_zero.1 (by linear_combination v.1 * e1 + v.2 * e2 :
        u.1 * (v.1 ^ 2 + v.2 ^ 2) = 0)).resolve_right hn)
      ((mul_eq_zero.1 (by linear_combination v.1 * e2 - v.2 * e1 :
        u.2 * (v.1 ^ 2 + v.2 ^ 2) = 0)).resolve_right hn)
  have hA1 : A (1, 0) = v := by simp [A]
  have hDv : fderiv ℝ (fderiv ℝ (G t₀)) 0 v = 0 := (hv v).2 ⟨1, by simp⟩
  have hsymm : ∀ a b, fderiv ℝ (fderiv ℝ (G t₀)) 0 a b = fderiv ℝ (fderiv ℝ (G t₀)) 0 b a :=
    (hGd.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)).eq
  have hDw : fderiv ℝ (fderiv ℝ (G t₀)) 0 (A (0, 1)) (A (0, 1)) ≠ 0 := by
    intro hw
    have h : fderiv ℝ (fderiv ℝ (G t₀)) 0 (A (0, 1)) = 0 := by
      refine ContinuousLinearMap.ext fun u => ?_
      obtain ⟨u, rfl⟩ := (LinearMap.injective_iff_surjective (f := (A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))).1 hA u
      have hu : A u = u.1 • A (1, 0) + u.2 • A (0, 1) := by
        rw [← map_smul, ← map_smul, ← map_add]
        simp
      rw [ContinuousLinearMap.coe_coe, hu, map_add, map_smul, map_smul, hw, hA1, hsymm, hDv]
      simp
    obtain ⟨c, hc⟩ := (hv _).1 h
    have := hA (hc.trans (by rw [map_smul, hA1] : c • v = A (c • (1, 0))))
    simpa using congrArg Prod.snd this
  let L : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ × ℝ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod (A.comp (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)))
  have hL : ∀ {Φ : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ ∞ Φ → ∀ z e,
      fderiv ℝ (fun z => Φ (L z)) z e = fderiv ℝ Φ (L z) (L e) := fun hΦ z e => by
    have h := (hΦ.differentiable (by simp) (L z)).hasFDerivAt.comp z L.hasFDerivAt
    exact DFunLike.congr_fun h.fderiv e
  have hz : L ((t₀, 0), 0) = (t₀, 0) := Prod.ext rfl (map_zero A)
  have hx : L ((0, 1), 0) = (0, v) := by simp [L, hA1]
  have hy : L (0, 1) = (0, A (0, 1)) := by simp [L]
  have ht : L ((1, 0), 0) = (1, 0) := Prod.ext rfl (map_zero A)
  refine ⟨A, fun z => H (L z), hA, hH.comp L.contDiff,
    (L.continuous.tendsto' _ _ hz).eventually hHG, ?_⟩
  simp only [hL hH, hL (hdir hH _), hL (hdir (hdir hH _) _), hz, hx, hy, ht, hb, h2, hDv, hsymm _ v,
    zero_apply, true_and]
  exact ⟨hDw, h3, h4⟩

/-- **The normal form of a simple fold**, in coordinates that depend smoothly on the time. -/
theorem IsFoldPoint.exists_coordinates {G : ℝ → ℝ × ℝ → ℝ} {t₀ : ℝ} {O : Set (ℝ × ℝ × ℝ)}
    (hO : IsOpen O) (h0 : (t₀, 0, 0) ∈ O)
    (hG : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ => G x.1 x.2) O) (h : IsFoldPoint G t₀ 0) :
    ∃ (ε : ℝ) (ν : ℝ → ℝ) (ρ K : ℝ × ℝ → ℝ)
      (e : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)), |ε| = 1 ∧ ContDiff ℝ ∞ ν ∧ ν t₀ = 0 ∧
      deriv ν t₀ ≠ 0 ∧ ContDiff ℝ ∞ ρ ∧ (t₀, 0) ∈ e.source ∧ e (t₀, 0) = (t₀, 0) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ z ∈ e.source, (e z).1 = z.1 ∧ e z ∈ O ∧ 0 < ρ (z.1, z.2.1) ∧
        G z.1 (e z).2 = K (z.1, z.2.1) + ε * z.2.2 ^ 2 / 2 ∧
        HasDerivAt (fun x => K (z.1, x)) ((ν z.1 - z.2.1 ^ 2) * ρ (z.1, z.2.1)) z.2.1 := by
  obtain ⟨A, F, hA, hF, hFG, hx, hy, hxx, hxy, hyx, hyy, hxxx, hxt⟩ := h.exists_linear hO h0 hG
  obtain ⟨ε, κ, ν, X, Y, hε, -, hν, hX, hY, hν0, hν1, hX0, hX1, hY0, hY1, hXs, hYs⟩ :=
    exists_fold hF hx hy hxx hxy hyx hyy hxxx hxt
  have hX' : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => X (z.1, z.2.1) := by fun_prop
  have hY' : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => Y ((z.1, X (z.1, z.2.1)), z.2.2) := by fun_prop
  set E : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z =>
    (z.1, A (X (z.1, z.2.1), Y ((z.1, X (z.1, z.2.1)), z.2.2))) with hE_def
  have hE : ContDiff ℝ ∞ E := contDiff_fst.prodMk (A.contDiff.comp (hX'.prodMk hY'))
  have hρ : ContDiff ℝ ∞ fun p => κ * fderiv ℝ X p (0, 1) / 2 :=
    (contDiff_const.mul ((hX.fderiv_right (by simp)).clm_apply contDiff_const)).div_const 2
  have hE0 : E (t₀, 0) = (t₀, 0) := by simp [hE_def, hX0, hY0, Prod.mk_zero_zero]
  -- the derivative of the coordinates
  have hinj : Function.Injective (fderiv ℝ E (t₀, 0)) := by
    have d1 : HasFDerivAt (fun z : ℝ × ℝ × ℝ => X (z.1, z.2.1)) _ (t₀, 0) :=
      (hX.differentiable (by simp) (t₀, 0)).hasFDerivAt.comp (t₀, (0 : ℝ × ℝ))
        (hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp (t₀, (0 : ℝ × ℝ)) hasFDerivAt_snd))
    have d2 : HasFDerivAt (fun z : ℝ × ℝ × ℝ => Y ((z.1, X (z.1, z.2.1)), z.2.2)) _ (t₀, 0) :=
      (hY.differentiable (by simp) _).hasFDerivAt.comp (t₀, (0 : ℝ × ℝ))
        ((hasFDerivAt_fst.prodMk d1).prodMk
          (hasFDerivAt_snd.comp (t₀, (0 : ℝ × ℝ)) hasFDerivAt_snd))
    have d : HasFDerivAt E _ (t₀, 0) :=
      hasFDerivAt_fst.prodMk (A.hasFDerivAt.comp (t₀, (0 : ℝ × ℝ)) (d1.prodMk d2))
    rw [d.fderiv, injective_iff_map_eq_zero]
    rintro ⟨t, x, y⟩ hu
    have e0 : t = 0 := congrArg Prod.fst hu
    have e := hA ((congrArg Prod.snd hu).trans (map_zero A).symm)
    subst e0
    have e1 : fderiv ℝ X (t₀, 0) (0, x) = 0 := congrArg Prod.fst e
    have e2 : fderiv ℝ Y ((t₀, X (t₀, 0)), 0) ((0, fderiv ℝ X (t₀, 0) (0, x)), y) = 0 :=
      congrArg Prod.snd e
    rw [hX0, e1, show (((0 : ℝ), (0 : ℝ)), y) = y • ((0 : ℝ × ℝ), (1 : ℝ)) by simp, map_smul,
      smul_eq_mul, mul_eq_zero] at e2
    rw [show ((0 : ℝ), x) = x • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, smul_eq_mul,
      mul_eq_zero] at e1
    rw [e1.resolve_right fun h => by simp [h] at hX1, e2.resolve_right hY1.ne']
    rfl
  obtain ⟨U, hUs, hUo, h0U⟩ : ∃ U : Set (ℝ × ℝ × ℝ), (∀ z ∈ U, E z ∈ O ∧
      0 < κ * fderiv ℝ X (z.1, z.2.1) (0, 1) / 2 ∧ G z.1 (E z).2 = F ((z.1, X (z.1, z.2.1)),
        Y ((z.1, X (z.1, z.2.1)), 0)) + ε * z.2.2 ^ 2 / 2 ∧
      fderiv ℝ (fun p => F (p, Y (p, 0))) (z.1, X (z.1, z.2.1)) (0, 1) =
        κ * (ν z.1 - z.2.1 ^ 2) / 2) ∧ IsOpen U ∧ (t₀, 0) ∈ U := by
    have hXc := hX.continuous
    have hYc := hY.continuous
    have c1 : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (𝓝 (t₀, 0)) (𝓝 (t₀, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    have c2 : Tendsto (fun z : ℝ × ℝ × ℝ => ((z.1, X (z.1, z.2.1)), z.2.2)) (𝓝 (t₀, 0))
        (𝓝 ((t₀, 0), 0)) := Continuous.tendsto' (by fun_prop) _ _ (by simp [hX0])
    have c3 : Tendsto (fun z : ℝ × ℝ × ℝ => ((z.1, X (z.1, z.2.1)),
        Y ((z.1, X (z.1, z.2.1)), z.2.2))) (𝓝 (t₀, 0)) (𝓝 ((t₀, 0), 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp [hX0, hY0])
    refine _root_.eventually_nhds_iff.1 ?_
    filter_upwards [hE.continuous.continuousAt.preimage_mem_nhds (hE0 ▸ hO.mem_nhds h0),
      (hρ.continuous.tendsto _ |>.comp c1).eventually (lt_mem_nhds (half_pos hX1)),
      c3.eventually hFG, c2.eventually hYs, c1.eventually hXs] with z h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3.symm.trans h4, h5⟩
  let D : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := (LinearEquiv.ofInjectiveEndo
    (fderiv ℝ E (t₀, 0) : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ) hinj).toContinuousLinearEquiv
  obtain ⟨e, h0e, heU, he, hes, het⟩ := MorseLemma.exists_openPartialHomeomorph hUo h0U
    hE.contDiffOn (e := D) (by
      rw [show (D : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) = fderiv ℝ E (t₀, 0) from
        ContinuousLinearMap.ext fun x => rfl]
      exact (hE.differentiable (by simp) _).hasFDerivAt)
  refine ⟨ε, ν, fun p => κ * fderiv ℝ X p (0, 1) / 2, fun p => F ((p.1, X p), Y ((p.1, X p), 0)), e,
    hε, hν, hν0, hν1, hρ, h0e, by rw [he, hE0], hes, het, fun z hz => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hUs z (heU hz)
  rw [he]
  refine ⟨rfl, h1, h2, h3, ?_⟩
  have hg : ContDiff ℝ ∞ fun p => F (p, Y (p, 0)) := by fun_prop
  refine ((hg.differentiable (by simp) (z.1, X (z.1, z.2.1))).hasFDerivAt.comp_hasDerivAt z.2.1
    ((hasDerivAt_const _ z.1).prodMk
      ((hX.differentiable (by simp) (z.1, z.2.1)).hasFDerivAt.comp_hasDerivAt z.2.1
        ((hasDerivAt_const _ z.1).prodMk (hasDerivAt_id _))))).congr_deriv ?_
  have h5 := map_smul (fderiv ℝ (fun p => F (p, Y (p, 0))) (z.1, X (z.1, z.2.1)))
    (fderiv ℝ X (z.1, z.2.1) (0, 1)) (0, 1)
  rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, h4, smul_eq_mul] at h5
  exact h5.trans (by ring)

end KnotContact

end
