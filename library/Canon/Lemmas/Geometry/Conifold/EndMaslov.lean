/-
The Maslov class of the solid tori at the end of the resolved conifold.
-/
import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.Geometry.Conifold.Conormal
import Canon.Lemmas.Geometry.Conifold.EndTorus
import Canon.Lemmas.Geometry.Conifold.HolomorphicVolume
import Canon.Lemmas.Geometry.Conifold.PhaseLift

/-!
# The Maslov class of the end tori

Moved back by the radial flow, the core of a Lagrangian end torus has a tangent frame near the one
of the transferred conormal shifted along the velocity, on which `Ω` is real and nonzero.  For
large times the values of `Ω` on the core therefore stay in one open half-plane, so the phase lifts
to a periodic angle.

## Main results

* `ConifoldTransition.IsKnotFrame.exists_hasZeroMaslovClass_endTorus`: the Maslov class vanishes.
-/

open scoped ContDiff RealInnerProductSpace
open Real Set

noncomputable section

namespace ConifoldTransition

/-- The derivative of a map that commutes with translations is invariant under them. -/
theorem fderiv_add_of_forall_apply_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {a : E} {b : F}
    (h : ∀ x, f (x + a) = f x + b) (x : E) : fderiv ℝ f (x + a) = fderiv ℝ f x := by
  rw [← fderiv_comp_add_right, funext h, fderiv_add_const]

/-- `Ω` of continuously varying points and vectors varies continuously. -/
theorem continuous_holomorphicVolume_of {P : Type*} [TopologicalSpace P]
    {f : P → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    {v : P → Fin 3 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hf : Continuous f) (hv : Continuous v) :
    Continuous fun p => holomorphicVolume (f p) (v p) := by
  have h := continuous_holomorphicVolume.comp (hf.prodMk hv)
  simpa only [Function.comp_def] using h

namespace IsKnotFrame

variable {γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)} (hF : IsKnotFrame γ T e₁ e₂)
include hF

/-- The end map at the end points of time zero is the transferred shifted conormal. -/
theorem endMap_comp_endPoint_zero :
    endMap γ T e₁ e₂ ∘ endPoint 0 = conifoldMap ∘ displacedTorus γ T e₁ e₂ 1 := by
  funext x
  rw [Function.comp_apply, Function.comp_apply, endMap, endPoint, hF.chartMap_displaced]
  simp [displacedTorus, liouvilleFlow]

/-- The frame of the shifted conormal on its core, carried to the resolved conifold, has a real
nonzero value of `Ω`. -/
theorem holomorphicVolume_core (t : ℝ) :
    holomorphicVolume (endMap γ T e₁ e₂ (endPoint 0 (t, 0)))
        (fun i => fderiv ℝ (endMap γ T e₁ e₂) (endPoint 0 (t, 0))
          (fderiv ℝ (endPoint 0) (t, 0)
            (![((1 : ℝ), (0 : ℂ)), (0, 1), (0, Complex.I)] i))) =
      ((2 * ‖deriv γ t‖ * Matrix.det (Matrix.of ![⇑(γ t), ⇑(T t), ⇑(e₁ t), ⇑(e₂ t)]) : ℝ) :
        ℂ) ∧
    Matrix.det (Matrix.of ![⇑(γ t), ⇑(T t), ⇑(e₁ t), ⇑(e₂ t)]) ≠ 0 := by
  obtain ⟨hγ, hT, -, -, hγT, -⟩ := hF.inner_table t
  have hdT := hF.contDiff_displacedTorus 1
  have hmem : ∀ y, displacedTorus γ T e₁ e₂ 1 y ∈ cotangentSphere := fun y =>
    ⟨(hF.inner_table y.1).1, by simpa [displacedTorus] using (hF.inner_combination y.1 1 _ _).1⟩
  have hpt : displacedTorus γ T e₁ e₂ 1 (t, 0) = (γ t, T t) := by simp [displacedTorus]
  have hu : ((‖deriv γ t‖ • T t, deriv T t) : _ × _) ∈ cotangentSphereTangent (γ t, T t) := by
    have h := fderiv_mem_cotangentSphereTangent (hdT.differentiable (by simp) (t, 0))
      (Filter.Eventually.of_forall hmem) ((1 : ℝ), (0 : ℂ))
    simpa [hF.fderiv_displacedTorus, hpt, ← hF.deriv_eq] using h
  have hb : ⟪T t, deriv T t⟫ = 0 := by
    have hd := (hF.contDiff_tangent.differentiable (by simp) t).hasDerivAt
    have h := hd.inner ℝ hd
    rw [show (fun s => ⟪T s, T s⟫) = fun _ => (1 : ℝ) from funext fun s => by
      rw [real_inner_self_eq_norm_sq, (hF.inner_table s).2.1, one_pow]] at h
    have h2 := h.unique (hasDerivAt_const t 1)
    rw [real_inner_comm (T t) (deriv T t)] at h2
    linarith
  have h := holomorphicVolume_conifoldMap_frame (hF.orthonormal t) hu hb
  have hT0 : (displacedTorus γ T e₁ e₂ 1 (t, 0)).2 ≠ 0 := by
    rw [hpt]
    intro h0
    simp [show T t = 0 from h0] at hT
  have hchain : ∀ u, fderiv ℝ (endMap γ T e₁ e₂) (endPoint 0 (t, 0))
      (fderiv ℝ (endPoint 0) (t, 0) u) =
      fderiv ℝ conifoldMap (γ t, T t) (fderiv ℝ (displacedTorus γ T e₁ e₂ 1) (t, 0) u) := by
    intro u
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp _
      (hF.contDiff_endMap.differentiable (by simp) _)
      ((contDiff_endPoint 0).differentiable (by simp) _), hF.endMap_comp_endPoint_zero,
      fderiv_comp _ ((contDiffAt_conifoldMap (hmem (t, 0)) hT0).differentiableAt (by simp))
      (hdT.differentiable (by simp) _), ContinuousLinearMap.comp_apply, hpt]
  have hfun : (fun i => fderiv ℝ (endMap γ T e₁ e₂) (endPoint 0 (t, 0))
      (fderiv ℝ (endPoint 0) (t, 0) (![((1 : ℝ), (0 : ℂ)), (0, 1), (0, Complex.I)] i))) =
      fderiv ℝ conifoldMap (γ t, T t) ∘
        ![(‖deriv γ t‖ • T t, deriv T t), (0, e₁ t), (0, e₂ t)] := by
    funext i
    rw [hchain, Function.comp_apply]
    fin_cases i <;> simp [hF.fderiv_displacedTorus, ← hF.deriv_eq]
  rw [hfun, show endMap γ T e₁ e₂ (endPoint 0 (t, 0)) = conifoldMap (γ t, T t) from
    (congrFun hF.endMap_comp_endPoint_zero (t, 0)).trans (by rw [Function.comp_apply, hpt])]
  exact h

/-- Near the frame of the core of the shifted conormal the values of `Ω` have positive product
with a fixed real number, uniformly along the knot. -/
theorem exists_pos_forall_re_pos :
    ∃ (w δ : ℝ), 0 < δ ∧ ∀ (t : ℝ) (d : ℝ × ℂ × ℝ × ℂ)
      (D : (ℝ × ℂ × ℝ × ℂ) →L[ℝ] ℝ × ℂ × ℝ × ℂ), ‖d‖ < δ → ‖D‖ < δ →
      0 < (holomorphicVolume (endMap γ T e₁ e₂ (endPoint 0 (t, 0) + d)) (fun i =>
        fderiv ℝ (endMap γ T e₁ e₂) (endPoint 0 (t, 0) + d)
          ((ContinuousLinearMap.id ℝ (ℝ × ℂ × ℝ × ℂ) + D) (fderiv ℝ (endPoint 0) (t, 0)
            (![((1 : ℝ), (0 : ℂ)), (0, 1), (0, Complex.I)] i)))) * (w : ℂ)).re := by
  set E := endMap γ T e₁ e₂ with hEdef
  set U : Fin 3 → ℝ × ℂ := ![((1 : ℝ), (0 : ℂ)), (0, 1), (0, Complex.I)] with hUdef
  let G : ℝ × ((ℝ × ℂ × ℝ × ℂ) × ((ℝ × ℂ × ℝ × ℂ) →L[ℝ] ℝ × ℂ × ℝ × ℂ)) → ℂ := fun p =>
    holomorphicVolume (E (endPoint 0 (p.1, 0) + p.2.1)) fun i =>
      fderiv ℝ E (endPoint 0 (p.1, 0) + p.2.1)
        ((ContinuousLinearMap.id ℝ (ℝ × ℂ × ℝ × ℂ) + p.2.2)
          (fderiv ℝ (endPoint 0) (p.1, 0) (U i)))
  set D : ℝ → ℝ := fun t => Matrix.det (Matrix.of ![⇑(γ t), ⇑(T t), ⇑(e₁ t), ⇑(e₂ t)]) with hDdef
  have hG0 : ∀ t, G (t, 0) = ((2 * ‖deriv γ t‖ * D t : ℝ) : ℂ) ∧ D t ≠ 0 := fun t => by
    simpa only [G, Prod.fst_zero, Prod.snd_zero, add_zero, ContinuousLinearMap.id_apply] using
      hF.holomorphicVolume_core t
  -- the determinant keeps its sign
  have hDc : Continuous D := by
    have h₀ := hF.contDiff_curve.continuous
    have h₁ := hF.contDiff_tangent.continuous
    have h₂ := hF.contDiff_normal₁.continuous
    have h₃ := hF.contDiff_normal₂.continuous
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hsign : ∀ t, 0 < D t * D 0 := fun t => by
    refine lt_of_not_ge fun h => ?_
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hDc.continuousOn (show (0 : ℝ) ∈ uIcc (D 0) (D t)
      by
        rcases lt_or_gt_of_ne (hG0 0).2 with h0 | h0
        · exact mem_uIcc.2 (Or.inl ⟨h0.le, by nlinarith⟩)
        · exact mem_uIcc.2 (Or.inr ⟨by nlinarith, h0.le⟩))
    exact (hG0 s).2 hs
  have hdEc : Continuous (fderiv ℝ E) := hF.contDiff_endMap.continuous_fderiv (by simp)
  have hP : Continuous (fderiv ℝ (endPoint 0)) := (contDiff_endPoint 0).continuous_fderiv (by simp)
  have hx : Continuous fun p : ℝ × (ℝ × ℂ × ℝ × ℂ) ×
      ((ℝ × ℂ × ℝ × ℂ) →L[ℝ] ℝ × ℂ × ℝ × ℂ) => endPoint 0 (p.1, (0 : ℂ)) + p.2.1 :=
    ((contDiff_endPoint 0).continuous.comp (continuous_fst.prodMk continuous_const)).add
      continuous_snd.fst
  have hGc : Continuous G := by
    refine continuous_holomorphicVolume_of (hF.contDiff_endMap.continuous.comp hx)
      (continuous_pi fun i => ?_)
    exact (hdEc.comp hx).clm_apply ((continuous_const.add continuous_snd.snd).clm_apply
      ((hP.comp (continuous_fst.prodMk continuous_const)).clm_apply continuous_const))
  have hGp : ∀ t x, G (t + 2 * π, x) = G (t, x) := fun t x => by
    have h1 : endPoint 0 (t + 2 * π, 0) + x.1 =
        endPoint 0 (t, 0) + x.1 + (2 * π, 0, 0, 0) := by rw [endPoint_periodic]; abel
    have h2 : fderiv ℝ (endPoint 0) (t + 2 * π, 0) = fderiv ℝ (endPoint 0) (t, 0) := by
      have := fderiv_add_of_forall_apply_add (f := endPoint 0) (a := ((2 * π, 0) : ℝ × ℂ))
        (b := (2 * π, 0, 0, 0)) (fun y => by
          rw [← endPoint_periodic 0 y.1 y.2]; congr 1; ext <;> simp)
        (t, 0)
      simpa using this
    simp only [G, h1, h2, hEdef, hF.endMap_periodic]
    rw [fderiv_add_of_forall_apply_add (b := 0) (fun y => by rw [hF.endMap_periodic, add_zero])]
  obtain ⟨δ, hδ, hpos⟩ := ThinTube.exists_pos_forall_mem hGc hGp
    (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_mul_const (D 0 : ℂ))))
    (fun t => show 0 < (G (t, 0) * (D 0 : ℂ)).re by
      rw [(hG0 t).1, ← Complex.ofReal_mul, Complex.ofReal_re]
      nlinarith [mul_pos (norm_pos_iff.2 (hF.deriv_ne_zero t)) (hsign t)])
  exact ⟨D 0, δ, hδ, fun t d D' hd hD => hpos t (d, D') (max_lt hd hD)⟩

/-- `Ω` on the frame of the core of an end torus is a positive multiple of the value on the frame
moved back by the flow. -/
theorem holomorphicVolume_endTorus_core {φ : ℝ × ℂ × ℝ × ℂ → ℝ × ℂ × ℝ × ℂ}
    (hφ : ContDiff ℝ ∞ φ) (τ t : ℝ) :
    holomorphicVolume (endTorus γ T e₁ e₂ φ τ (t, 0)) (fun i =>
        fderiv ℝ (endTorus γ T e₁ e₂ φ τ) (t, 0)
          (![((1 : ℝ), (0 : ℂ)), (0, 1), (0, Complex.I)] i)) =
      (exp (τ / 2) : ℂ) ^ 2 * holomorphicVolume
        (endMap γ T e₁ e₂ (endPoint 0 (t, 0) + (φ (endPoint τ (t, 0)) - endPoint τ (t, 0))))
        (fun i => fderiv ℝ (endMap γ T e₁ e₂)
            (endPoint 0 (t, 0) + (φ (endPoint τ (t, 0)) - endPoint τ (t, 0)))
          ((ContinuousLinearMap.id ℝ (ℝ × ℂ × ℝ × ℂ) +
              fderiv ℝ (fun x => φ x - x) (endPoint τ (t, 0)))
            (fderiv ℝ (endPoint 0) (t, 0)
              (![((1 : ℝ), (0 : ℂ)), (0, 1), (0, Complex.I)] i)))) := by
  set ψ : ℝ × ℂ × ℝ × ℂ → ℝ × ℂ × ℝ × ℂ := fun x => φ x - x with hψdef
  set A : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
    fun y => endMap γ T e₁ e₂ (endPoint 0 y + ψ (endPoint τ y)) with hAdef
  set L : ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) →L[ℝ] (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (exp (τ / 2) • ContinuousLinearMap.snd ℝ _ _) with hLdef
  have hL : ∀ z, L z = (z.1, exp (τ / 2) • z.2) := fun z => rfl
  have hiA : endTorus γ T e₁ e₂ φ τ = L ∘ A := funext fun y => by
    have h : φ (endPoint τ y) = endPoint 0 y + ψ (endPoint τ y) + (0, 0, τ, 0) := by
      simp only [hψdef, endPoint_eq_add τ y]
      abel
    rw [endTorus, h, ← conifoldFlow_endMap, Function.comp_apply, hL]
    rfl
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ (endPoint τ (t, 0))) (endPoint τ (t, 0)) :=
    ((hφ.sub contDiff_id).differentiable (by simp) _).hasFDerivAt
  have hP0d : HasFDerivAt (endPoint 0) (fderiv ℝ (endPoint 0) (t, 0)) (t, (0 : ℂ)) :=
    ((contDiff_endPoint 0).differentiable (by simp) _).hasFDerivAt
  have hPτd : HasFDerivAt (endPoint τ) (fderiv ℝ (endPoint 0) (t, 0)) (t, (0 : ℂ)) := by
    rw [show endPoint τ = fun y => endPoint 0 y + (0, 0, τ, 0) from funext (endPoint_eq_add τ)]
    exact hP0d.add_const _
  have hAd := ((hF.contDiff_endMap.differentiable (by simp) _).hasFDerivAt
    (x := endPoint 0 (t, 0) + ψ (endPoint τ (t, 0)))).comp (t, (0 : ℂ))
    (hP0d.add (hψd.comp (t, (0 : ℂ)) hPτd))
  have hd : fderiv ℝ (L ∘ A) (t, (0 : ℂ)) = _ := (L.hasFDerivAt.comp (t, (0 : ℂ)) hAd).fderiv
  rw [← holomorphicVolume_scale, hiA, hd]
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.id_apply, Function.comp_apply, hL]
  rfl

variable {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
  ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
  {ℓ : (ℝ × ℂ × ℝ × ℂ) →L[ℝ] ℝ} {ε : ℝ} {φ : ℝ × ℂ × ℝ × ℂ → ℝ × ℂ × ℝ × ℂ}

/-- For large times the Lagrangian end tori have zero Maslov class. -/
theorem exists_hasZeroMaslovClass_endTorus (hη : IsKahlerForm η) (hℓ : ∀ x, ℓ x = x.2.2.1)
    (hε : 0 < ε) (hφ : ContDiff ℝ ∞ φ)
    (hφb : ∀ N, DerivBoundOn N (FlowDecay.weight ε ℓ) (fun x => φ x - x) univ) :
    ∃ τ₀, ∀ τ, τ₀ ≤ τ → IsProperSolidTorus (endTorus γ T e₁ e₂ φ τ) →
      IsLagrangianImmersion resolvedConifoldTangent η (endTorus γ T e₁ e₂ φ τ) →
        HasZeroMaslovClass (endTorus γ T e₁ e₂ φ τ) := by
  obtain ⟨w, δ, hδ, hpos⟩ := hF.exists_pos_forall_re_pos
  obtain ⟨C, hC0, hC⟩ := (hφb 1).exists_le fun x _ => FlowDecay.weight_nonneg ε ℓ x
  obtain ⟨τ₀, hτ₀⟩ := Filter.eventually_atTop.1 <|
    ((tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hε))).const_mul C).eventually
      (gt_mem_nhds (show C * 0 < δ by simpa using hδ))
  refine ⟨τ₀, fun τ hτ hi hL => ?_⟩
  set i := endTorus γ T e₁ e₂ φ τ with hidef
  set U : Fin 3 → ℝ × ℂ := ![((1 : ℝ), (0 : ℂ)), (0, 1), (0, Complex.I)] with hUdef
  let Ω : ℝ × ℂ → ℂ := fun x => holomorphicVolume (i x) fun k => fderiv ℝ i x (U k)
  have hvec : ∀ x, holomorphicVolume (i x)
      ![fderiv ℝ i x (1, 0), fderiv ℝ i x (0, 1), fderiv ℝ i x (0, Complex.I)] = Ω x := fun x =>
    congrArg _ (funext fun k => by fin_cases k <;> rfl)
  have hind : LinearIndependent ℝ U := Fintype.linearIndependent_iff.2 fun g hg k => by
    simp [Fin.sum_univ_three, hUdef, Prod.ext_iff, Complex.ext_iff] at hg
    fin_cases k <;> simp [hg]
  have hne : ∀ x, Ω x ≠ 0 := fun x => by
    refine holomorphicVolume_ne_zero hη (hF.endMap_mem _) (fun k => ?_) ?_ fun j k => hL.isotropic x _ _
    · exact fderiv_mem_resolvedConifoldTangent (hi.1.differentiable (by simp) x)
        (Filter.Eventually.of_forall fun y => (hF.endMap_mem _).1) (U k)
    · exact hind.map' (fderiv ℝ i x).toLinearMap (LinearMap.ker_eq_bot.2 (hL.2 x).1)
  have hΩc : Continuous Ω :=
    continuous_holomorphicVolume_of hi.1.continuous (continuous_pi fun k =>
      (hi.1.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hΩp : ∀ s v, Ω (s + 2 * π, v) = Ω (s, v) := fun s v => by
    have h := ThinTube.fderiv_add_int_mul hi.2.1 s 1 v
    simp only [Int.cast_one, one_mul] at h
    simp only [Ω, h, hi.2.1]
  suffices hw : ∀ t, 0 < (Ω (t, 0) * starRingEnd ℂ (w : ℂ)).re by
    obtain ⟨θ, hθc, hθp, hθ⟩ := exists_periodic_angle hΩc hne hΩp hw
    exact ⟨hi.1, fun y => (hF.endMap_mem _).1, hi.2.1, θ, hθc, hθp,
      fun x => by rw [hvec]; exact ⟨hne x, hθ x⟩⟩
  -- on the core, move back by the time `τ`
  intro t
  have hd : FlowDecay.weight ε ℓ (endPoint τ (t, 0)) ≤ exp (-ε * τ) := exp_le_exp.2 <| by
    rw [hℓ]
    exact mul_le_mul_of_nonpos_left ((endPoint_bounds τ _).1.trans (le_max_left _ _)) (by linarith)
  have hlt : C * exp (-ε * τ) < δ := hτ₀ τ hτ
  have h0 := hC 0 zero_le_one (endPoint τ (t, 0)) (mem_univ _)
  have h1 := hC 1 le_rfl (endPoint τ (t, 0)) (mem_univ _)
  rw [norm_iteratedFDeriv_zero] at h0
  rw [norm_iteratedFDeriv_one] at h1
  have hle := mul_le_mul_of_nonneg_left hd hC0
  rw [Complex.conj_ofReal, show Ω (t, 0) = _ from hF.holomorphicVolume_endTorus_core hφ τ t,
    mul_assoc, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  exact mul_pos (by positivity)
    (hpos t _ _ ((h0.trans hle).trans_lt hlt) ((h1.trans hle).trans_lt hlt))

end IsKnotFrame

end ConifoldTransition
