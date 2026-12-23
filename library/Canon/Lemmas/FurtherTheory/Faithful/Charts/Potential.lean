import Canon.Lemmas.FurtherTheory.Faithful.Charts.Dolbeault
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A potential for the connection form of a positive line bundle

Let `A` be a one-form on an open set of a real vector space with complex structures `J`, given by
holomorphic coordinates, and let the exterior derivative of `A` be invariant under `J`. Then the
part of type `(0, 1)` of `√-1 A` is `∂̄ψ` for a smooth function `ψ`. Everything may depend on a
parameter.

## Main results

* `FurtherTheory.Faithful.exists_smoothInverse`: the inverse function theorem near a point.
* `FurtherTheory.Faithful.exists_potential`: the potential.
-/

open Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {T E F : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The exterior derivative of the pullback of a one-form is the pullback of its exterior
derivative. -/
theorem fderiv_pullback_sub {α : F → F →L[ℝ] ℝ} {f : E → F} {x : E}
    (hα : DifferentiableAt ℝ α (f x)) (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fun y => (α (f y)).comp (fderiv ℝ f y)) x v w -
        fderiv ℝ (fun y => (α (f y)).comp (fderiv ℝ f y)) x w v =
      fderiv ℝ α (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) -
        fderiv ℝ α (f x) (fderiv ℝ f x w) (fderiv ℝ f x v) := by
  have h1 : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hs := hf.isSymmSndFDerivAt (by simp)
  have hd := (hα.hasFDerivAt.comp x h1.hasFDerivAt).clm_comp h2.hasFDerivAt
  have e : (fun y => (α (f y)).comp (fderiv ℝ f y)) =
      fun y => ((α ∘ f) y).comp (fderiv ℝ f y) := rfl
  rw [e, hd.fderiv]
  simp [hs.eq v w]

/-- A smooth map with bijective derivative at a point has a smooth inverse near it. -/
theorem exists_smoothInverse [CompleteSpace E] [CompleteSpace F] {f : E → F} {x₀ : E}
    (hf : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ f x) (h : Function.Bijective (fderiv ℝ f x₀)) :
    ∃ g : F → E, g (f x₀) = x₀ ∧ (∀ᶠ x in 𝓝 x₀, g (f x) = x) ∧
      ∀ᶠ y in 𝓝 (f x₀), f (g y) = y ∧ ContDiffAt ℝ ∞ g y := by
  have h0 := hf.self_of_nhds
  obtain ⟨L, hL⟩ : ∃ L : E ≃L[ℝ] F, (L : E →L[ℝ] F) = fderiv ℝ f x₀ :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 h.1)
      (LinearMap.range_eq_top.2 h.2), by ext; simp⟩
  have hd : HasFDerivAt f (L : E →L[ℝ] F) x₀ := hL ▸ (h0.differentiableAt (by simp)).hasFDerivAt
  set e := h0.toOpenPartialHomeomorph f hd (by simp) with he
  have hs : x₀ ∈ e.source := h0.mem_toOpenPartialHomeomorph_source hd (by simp)
  have h1 : e.symm (f x₀) = x₀ := e.left_inv hs
  have ht : f x₀ ∈ e.target := e.map_source hs
  have hc : Tendsto e.symm (𝓝 (f x₀)) (𝓝 x₀) := by
    simpa only [h1] using (e.symm.continuousAt ht).tendsto
  have hinv : ∀ᶠ x in 𝓝 x₀, ∃ L' : E ≃L[ℝ] F, (L' : E →L[ℝ] F) = fderiv ℝ f x := by
    have := (h0.continuousAt_fderiv (by simp)).tendsto
    rw [← hL] at this
    exact this (ContinuousLinearEquiv.nhds L)
  refine ⟨e.symm, h1, ?_, ?_⟩
  · filter_upwards [e.open_source.mem_nhds hs] with x hx using e.left_inv hx
  · filter_upwards [e.open_target.mem_nhds ht, hc.eventually hf, hc.eventually hinv]
      with y hy hy' ⟨L', hL'⟩
    exact ⟨e.right_inv hy, e.contDiffAt_symm hy
      (hL' ▸ (hy'.differentiableAt (by simp)).hasFDerivAt : HasFDerivAt f (L' : E →L[ℝ] F) _) hy'⟩

/-- The derivative in the second variable of a differentiable map. -/
theorem fderiv_comp_prodMk {f : T × E → F} {x : T × E} (hf : DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ (fun y => f (x.1, y)) x.2 v = fderiv ℝ f x (0, v) := by
  have h : HasFDerivAt (fun y => f (x.1, y)) ((fderiv ℝ f x).comp (.inr ℝ T E)) x.2 :=
    hf.hasFDerivAt.comp x.2 (hasFDerivAt_prodMk_right x.1 x.2)
  rw [h.fderiv]
  simp

/-- A real linear map on `ℂ ^ N` is complex linear if it is so on the standard basis. -/
theorem map_I_smul_of_single {N : ℕ} {L : (Fin N → ℂ) →L[ℝ] ℂ}
    (h : ∀ j, L (Complex.I • Pi.single j 1) = Complex.I * L (Pi.single j 1)) (w : Fin N → ℂ) :
    L (Complex.I • w) = Complex.I * L w := by
  have e : ∀ w : Fin N → ℂ, L w = ∑ j, w j * L (Pi.single j 1) := fun w => by
    have hw : w = ∑ j, ((w j).re • (Pi.single j 1 : Fin N → ℂ) +
        (w j).im • (Complex.I • (Pi.single j 1 : Fin N → ℂ))) := by
      ext i
      rw [Finset.sum_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]
      simp [mul_comm Complex.I]
    conv_lhs => rw [hw]
    simp only [map_sum, map_add, map_smul, h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im]
  rw [e, e w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [mul_assoc]

/-- **A potential for the part of type `(0, 1)` of a connection form.**  Let `ζ` be coordinates on
an open set of `E`, depending on a parameter, that are holomorphic for the complex structures `J`,
and let `A` be a one-form whose exterior derivative is invariant under `J`.  Then near every point
there is a smooth function `ψ` for which `dψ - √-1 A` is complex linear over `J`. -/
theorem exists_potential [CompleteSpace T] [CompleteSpace E] {N : ℕ}
    {A : T × E → E →L[ℝ] ℝ} {ζ : T × E → Fin N → ℂ} {J : T × E → E → E} {x₀ : T × E}
    (hA : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ A x) (hζ : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ ζ x)
    (hbij : Function.Bijective fun v : E => fderiv ℝ ζ x₀ (0, v))
    (hJ : ∀ᶠ x in 𝓝 x₀, ∀ v, fderiv ℝ ζ x (0, J x v) = Complex.I • fderiv ℝ ζ x (0, v))
    (hdA : ∀ᶠ x in 𝓝 x₀, ∀ v w,
      fderiv ℝ A x (0, J x v) (J x w) - fderiv ℝ A x (0, J x w) (J x v) =
        fderiv ℝ A x (0, v) w - fderiv ℝ A x (0, w) v) :
    ∃ ψ : T × E → ℂ, ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ ψ x ∧ ∀ v,
      fderiv ℝ ψ x (0, J x v) - Complex.I * A x (J x v) =
        Complex.I * (fderiv ℝ ψ x (0, v) - Complex.I * A x v) := by
  -- the coordinates together with the parameter
  set Φ : T × E → T × (Fin N → ℂ) := fun x => (x.1, ζ x) with hΦ
  have hΦs : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ Φ x := hζ.mono fun x hx => contDiffAt_fst.prodMk hx
  have hΦd : ∀ x, ContDiffAt ℝ ∞ ζ x → ∀ v, fderiv ℝ Φ x v = (v.1, fderiv ℝ ζ x v) :=
    fun x hx v => by
      have h := hasFDerivAt_fst.prodMk (hx.differentiableAt (by simp)).hasFDerivAt (𝕜 := ℝ)
      rw [h.fderiv]
      rfl
  have hsplit : ∀ x (v : T × E), fderiv ℝ ζ x v = fderiv ℝ ζ x (v.1, 0) + fderiv ℝ ζ x (0, v.2) :=
    fun x v => by rw [← map_add]; simp
  have hb : Function.Bijective (fderiv ℝ Φ x₀) := by
    have h0 := hΦd x₀ hζ.self_of_nhds
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun w => ?_⟩
    · rw [h0, Prod.mk_eq_zero] at hv
      have h1 : fderiv ℝ ζ x₀ (0, v.2) = fderiv ℝ ζ x₀ (0, 0) := by
        rw [hsplit, hv.1, Prod.mk_zero_zero, map_zero, zero_add] at hv
        rw [hv.2, Prod.mk_zero_zero, map_zero]
      exact Prod.ext hv.1 (hbij.1 h1)
    · obtain ⟨v, hv⟩ := hbij.2 (w.2 - fderiv ℝ ζ x₀ (w.1, 0))
      refine ⟨(w.1, v), ?_⟩
      rw [h0, hsplit]
      simp only at hv ⊢
      rw [hv, add_sub_cancel]
  obtain ⟨Ξ, hΞ0, hΞl, hΞr⟩ := exists_smoothInverse hΦs hb
  have hΞc : Tendsto Ξ (𝓝 (Φ x₀)) (𝓝 x₀) := by
    simpa only [hΞ0] using hΞr.self_of_nhds.2.continuousAt.tendsto
  have hΦc : Tendsto Φ (𝓝 x₀) (𝓝 (Φ x₀)) := hΦs.self_of_nhds.continuousAt.tendsto
  -- the derivatives of the two maps are inverse to each other
  have hΞΦ : ∀ᶠ x in 𝓝 x₀, Ξ (Φ x) = x ∧ ContDiffAt ℝ ∞ Ξ (Φ x) ∧
      (∀ v, fderiv ℝ Ξ (Φ x) (0, fderiv ℝ ζ x (0, v)) = (0, v)) ∧
      ∀ w, ∃ v, fderiv ℝ Ξ (Φ x) (0, w) = (0, v) ∧ fderiv ℝ ζ x (0, v) = w := by
    filter_upwards [hΞl, hΞl.eventually_nhds, hΦc.eventually hΞr,
      hΦc.eventually hΞr.eventually_nhds, hζ, hΦs] with x hx hx' hy hy' hxζ hxΦ
    have hdΞ := (hy.2.differentiableAt (by simp)).hasFDerivAt
    have hdΦ := (hxΦ.differentiableAt (by simp)).hasFDerivAt
    have e1 : ∀ v, fderiv ℝ Ξ (Φ x) (fderiv ℝ Φ x v) = v := fun v => by
      have h : HasFDerivAt (fun x => x) ((fderiv ℝ Ξ (Φ x)).comp (fderiv ℝ Φ x)) x :=
        (hdΞ.comp x hdΦ).congr_of_eventuallyEq (hx'.mono fun z hz => hz.symm)
      exact congr($(h.unique (hasFDerivAt_id x)) v)
    have e2 : ∀ w, fderiv ℝ Φ x (fderiv ℝ Ξ (Φ x) w) = w := fun w => by
      have hdΦ' : HasFDerivAt Φ (fderiv ℝ Φ x) (Ξ (Φ x)) := hx.symm ▸ hdΦ
      have h : HasFDerivAt (fun y => y) ((fderiv ℝ Φ x).comp (fderiv ℝ Ξ (Φ x))) (Φ x) :=
        (hdΦ'.comp (Φ x) hdΞ).congr_of_eventuallyEq (hy'.mono fun z hz => hz.1.symm)
      exact congr($(h.unique (hasFDerivAt_id _)) w)
    refine ⟨hx, hy.2, fun v => ?_, fun w => ?_⟩
    · simpa only [hΦd x hxζ] using e1 (0, v)
    · have h := e2 (0, w)
      rw [hΦd x hxζ, Prod.mk.injEq] at h
      have e3 : fderiv ℝ Ξ (Φ x) (0, w) = (0, (fderiv ℝ Ξ (Φ x) (0, w)).2) := Prod.ext h.1 rfl
      exact ⟨_, e3, e3 ▸ h.2⟩
  -- the one-form in the coordinates
  set α : T × E → T × E →L[ℝ] ℝ := fun x => (A x).comp (.snd ℝ T E) with hα
  set B : T × (Fin N → ℂ) → T × (Fin N → ℂ) →L[ℝ] ℝ := fun y => (α (Ξ y)).comp (fderiv ℝ Ξ y)
    with hB
  have hBs : ∀ᶠ y in 𝓝 (Φ x₀), ContDiffAt ℝ ∞ B y := by
    filter_upwards [hΞr, hΞc.eventually hA] with y hy hy'
    exact ((hy'.comp y hy.2).clm_comp contDiffAt_const).clm_comp
      (hy.2.fderiv_right (m := ∞) (by simp))
  have hBc : ∀ᶠ y in 𝓝 (Φ x₀), ∀ w w' : Fin N → ℂ,
      fderiv ℝ B y (0, Complex.I • w) (0, Complex.I • w') -
          fderiv ℝ B y (0, Complex.I • w') (0, Complex.I • w) =
        fderiv ℝ B y (0, w) (0, w') - fderiv ℝ B y (0, w') (0, w) := by
    filter_upwards [hΞr, hΞc.eventually hA, hΞc.eventually hΞΦ, hΞc.eventually hJ,
      hΞc.eventually hdA] with y hy hyA hyΞ hyJ hyd w w'
    rw [hy.1] at hyΞ
    have hAd := (hyA.differentiableAt (by simp)).hasFDerivAt
    have hαd : HasFDerivAt α (((ContinuousLinearMap.compL ℝ (T × E) E ℝ).flip (.snd ℝ T E)).comp
        (fderiv ℝ A (Ξ y))) (Ξ y) :=
      ((ContinuousLinearMap.compL ℝ (T × E) E ℝ).flip (.snd ℝ T E)).hasFDerivAt.comp (Ξ y) hAd
    have hα' : ∀ v v' : T × E, fderiv ℝ α (Ξ y) v v' = fderiv ℝ A (Ξ y) v v'.2 := fun v v' => by
      rw [hαd.fderiv]
      rfl
    have hΞ2 : ContDiffAt ℝ 2 Ξ y := hy.2.of_le (by norm_cast)
    have hu : ∀ w, ∃ v, fderiv ℝ Ξ y (0, w) = (0, v) ∧
        fderiv ℝ Ξ y (0, Complex.I • w) = (0, J (Ξ y) v) := fun w => by
      obtain ⟨v, hv, hv'⟩ := hyΞ.2.2.2 w
      refine ⟨v, hv, ?_⟩
      rw [← hv', ← hyJ, hyΞ.2.2.1]
    obtain ⟨v, hv, hJv⟩ := hu w
    obtain ⟨v', hv', hJv'⟩ := hu w'
    rw [fderiv_pullback_sub hαd.differentiableAt hΞ2,
      fderiv_pullback_sub hαd.differentiableAt hΞ2, hv, hv', hJv, hJv']
    simpa only [hα'] using hyd v v'
  set a : T × (Fin N → ℂ) → Fin N → ℂ := fun y j =>
    Complex.I / 2 * (B y (0, Pi.single j 1) + Complex.I * B y (0, Complex.I • Pi.single j 1))
    with ha
  have has : ∀ᶠ y in 𝓝 (Φ x₀), ContDiffAt ℝ ∞ a y := by
    filter_upwards [hBs] with y hy
    refine contDiffAt_pi.2 fun j => ?_
    have h : ∀ w : T × (Fin N → ℂ), ContDiffAt ℝ ∞ (fun y => (B y w : ℂ)) y := fun w =>
      Complex.ofRealCLM.contDiff.contDiffAt.comp y (hy.clm_apply contDiffAt_const)
    exact contDiffAt_const.mul ((h _).add (contDiffAt_const.mul (h _)))
  have hac : ∀ᶠ y in 𝓝 (Φ x₀), ∀ i j, dBar (Pi.single i 1) (fun z => a (y.1, z) j) y.2 =
      dBar (Pi.single j 1) (fun z => a (y.1, z) i) y.2 := by
    filter_upwards [hBs, has, hBc] with y hy hya hyc i j
    have hd : ∀ (j : Fin N) (w : Fin N → ℂ), fderiv ℝ (fun z => a (y.1, z) j) y.2 w =
        Complex.I / 2 * (fderiv ℝ B y (0, w) (0, Pi.single j 1) +
          Complex.I * fderiv ℝ B y (0, w) (0, Complex.I • Pi.single j 1)) := fun j w => by
      have h : ∀ u : T × (Fin N → ℂ), HasFDerivAt (fun y => (B y u : ℂ))
          (Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ B y))) y :=
        fun u => Complex.ofRealCLM.hasFDerivAt.comp y
          ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp y
            (hy.differentiableAt (by simp)).hasFDerivAt)
      have h' := ((h (0, Pi.single j 1)).fun_add
        ((h (0, Complex.I • Pi.single j 1)).const_mul Complex.I)).const_mul (Complex.I / 2)
      rw [fderiv_comp_prodMk (f := fun y => a y j) h'.differentiableAt, h'.fderiv]
      simp [mul_add]
    have h1 := hyc (Pi.single i 1) (Pi.single j 1)
    have h2 := hyc (Pi.single i 1) (Complex.I • Pi.single j 1)
    have hI : ((0 : T), Complex.I • Complex.I • (Pi.single j 1 : Fin N → ℂ)) =
        -(0, Pi.single j 1) := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul, Prod.neg_mk, neg_zero]
    rw [hI, map_neg, map_neg, neg_apply] at h2
    simp only [dBar, wirtinger, smul_eq_mul, hd]
    apply Complex.ext <;> simp <;> linarith
  obtain ⟨f, hf⟩ : ∃ f : T × (Fin N → ℂ) → ℂ, ∀ᶠ y in 𝓝 (Φ x₀), ContDiffAt ℝ ∞ f y ∧
      ∀ j, dBar (Pi.single j 1) (fun z => f (y.1, z)) y.2 = a y j := by
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (has.and hac)
    obtain ⟨V, f, hV, hxV, -, hf, hfa⟩ := exists_dBar_eq (Pi.basisFun ℂ (Fin N))
      (a := fun j y => a y j) hUo
      (fun j y hy => (contDiffAt_pi.1 (hU y hy).1 j).contDiffWithinAt)
      (by simpa only [Pi.basisFun_apply] using fun y hy => (hU y hy).2) hxU
    refine ⟨f, ?_⟩
    filter_upwards [hV.mem_nhds hxV] with y hy
    exact ⟨hf.contDiffAt (hV.mem_nhds hy), by simpa only [Pi.basisFun_apply] using hfa y hy⟩
  refine ⟨fun x => f (Φ x), ?_⟩
  filter_upwards [hΦc.eventually hf, hΞΦ, hζ, hΦs, hJ] with x hx hxΞ hxζ hxΦ hxJ
  refine ⟨hx.1.comp x hxΦ, ?_⟩
  set L : (Fin N → ℂ) →L[ℝ] ℂ := (fderiv ℝ f (Φ x)).comp (.inr ℝ T _) -
    Complex.I • Complex.ofRealCLM.comp ((B (Φ x)).comp (.inr ℝ T _)) with hL
  have hLu : ∀ u, L u = fderiv ℝ f (Φ x) (0, u) - Complex.I * B (Φ x) (0, u) := fun u => rfl
  have hLI : ∀ j, L (Complex.I • Pi.single j 1) = Complex.I * L (Pi.single j 1) := fun j => by
    have h := hx.2 j
    have hfd := hx.1.differentiableAt (by simp)
    simp only [dBar, wirtinger, smul_eq_mul, fderiv_comp_prodMk hfd, ha] at h
    rw [hLu, hLu]
    linear_combination (-2 * Complex.I) * h + (fderiv ℝ f (Φ x) (0, Complex.I • Pi.single j 1) -
      Complex.I * B (Φ x) (0, Complex.I • Pi.single j 1)) * Complex.I_sq
  have hLv : ∀ v, fderiv ℝ (fun x => f (Φ x)) x (0, v) - Complex.I * A x v =
      L (fderiv ℝ ζ x (0, v)) := fun v => by
    have h1 := ((hx.1.differentiableAt (by simp)).hasFDerivAt.comp x
      (hxΦ.differentiableAt (by simp)).hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun x => f (Φ x)) x (0, v) =
        fderiv ℝ f (Φ x) (0, fderiv ℝ ζ x (0, v)) := by
      rw [← Function.comp_def, h1, ContinuousLinearMap.comp_apply, hΦd x hxζ]
    have h3 : B (Φ x) (0, fderiv ℝ ζ x (0, v)) = A x v := by
      rw [hB, ContinuousLinearMap.comp_apply, hxΞ.2.2.1, hxΞ.1]
      rfl
    rw [h2, hLu, h3]
  intro v
  rw [hLv, hLv, hxJ, map_I_smul_of_single hLI]

end FurtherTheory.Faithful
