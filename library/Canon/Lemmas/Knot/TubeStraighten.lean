/-
Straightening an embedding of the solid torus that fixes the core to its fibre derivative.
-/
import Canon.Lemmas.Knot.TubeFamily
import Canon.Lemmas.Analysis.Hadamard

/-!
# Straightening an embedding of the solid torus along the core

Let `G` be a smooth map of `ℝ × ℂ` to itself that descends to an embedding of the open solid
torus fixing the core `w = 0` (a core family by itself, `Knot.IsCoreFamily fun _ => G`).  The
maps `(t, w) ↦ D_{1/s} (G (D_s (t, w)))`, where `D_s (t, w) = (t, s w)`, are embeddings of the
same kind for `s ≠ 0`, and by Hadamard's lemma they extend smoothly to `s = 0`, where the map is
the derivative of `G` across the core: `(t, w) ↦ (t, Re w · a t + Im w · b t)` for a smooth loop
of frames `(a t, b t)` of the plane.

* `Knot.straighten G s`: the family, written with an integral so that it makes sense for all `s`.
* `Knot.coreDet G t`: the determinant of the derivative of `G` across the core at `(t, 0)`.
* `Knot.exists_isCoreFamily_straighten`: the family is a core family from the linear map at
  `s = 0`, whose frames have determinant `Knot.coreDet G t`, to `G` at `s = 1`.
-/

open scoped ContDiff
open Real

noncomputable section

namespace Knot

/-- The straightening family of a map `G` of `ℝ × ℂ` to itself that fixes the core: for `s ≠ 0`
the map `(t, w) ↦ (G₁ (t, s w), G₂ (t, s w) / s)`, the second coordinate being written as the
mean over `τ ∈ [0, 1]` of the derivative of `G₂` at `(t, τ s w)` in the direction `(0, w)`. -/
def straighten (G : ℝ × ℂ → ℝ × ℂ) (s : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  ((G (p.1, s • p.2)).1,
    ∫ τ in (0 : ℝ)..1, fderiv ℝ (fun q => (G q).2) (p.1, (τ * s) • p.2) (0, p.2))

/-- The straightening family is jointly smooth. -/
theorem contDiff_straighten {G : ℝ × ℂ → ℝ × ℂ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => straighten G x.1 x.2 := by
  have hβ : ContDiff ℝ ∞ fun q => (G q).2 := hG.snd
  have hd : ContDiff ℝ ∞ (fderiv ℝ fun q => (G q).2) := hβ.fderiv_right (by simp)
  refine ContDiff.prodMk ?_ ?_
  · exact hG.fst.comp
      (contDiff_snd.fst.prodMk (contDiff_fst.smul contDiff_snd.snd))
  · refine contDiff_intervalIntegral_of_contDiff
      (ψ := fun (x : ℝ × ℝ × ℂ) (τ : ℝ) =>
        fderiv ℝ (fun q => (G q).2) (x.2.1, (τ * x.1) • x.2.2) (0, x.2.2)) ?_
    have h1 : ContDiff ℝ ∞ fun y : (ℝ × ℝ × ℂ) × ℝ => (y.1.2.1, (y.2 * y.1.1) • y.1.2.2) :=
      contDiff_fst.snd.fst.prodMk ((contDiff_snd.mul contDiff_fst.fst).smul contDiff_fst.snd.snd)
    have h2 : ContDiff ℝ ∞ fun y : (ℝ × ℝ × ℂ) × ℝ => ((0 : ℝ), y.1.2.2) :=
      contDiff_const.prodMk contDiff_fst.snd.snd
    exact (hd.comp h1).clm_apply h2

/-- The second coordinate of the straightening family, multiplied by `s`, is the second
coordinate of `G` at `(t, s w)`. -/
theorem smul_straighten_snd {G : ℝ × ℂ → ℝ × ℂ} (hG : ContDiff ℝ ∞ G)
    (h0 : ∀ t, (G (t, 0)).2 = 0) (s : ℝ) (p : ℝ × ℂ) :
    s • (straighten G s p).2 = (G (p.1, s • p.2)).2 := by
  have hβ : ContDiff ℝ ∞ fun q => (G q).2 := hG.snd
  have hd : ContDiff ℝ ∞ (fderiv ℝ fun q => (G q).2) := hβ.fderiv_right (by simp)
  have hc : Continuous fun τ : ℝ => fderiv ℝ (fun q => (G q).2) (p.1, (τ * s) • p.2) (0, p.2) :=
    (hd.continuous.comp (continuous_const.prodMk
      ((continuous_id.mul continuous_const).smul continuous_const))).clm_apply continuous_const
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ => (G (p.1, (τ * s) • p.2)).2)
        (s • fderiv ℝ (fun q => (G q).2) (p.1, (τ * s) • p.2) (0, p.2)) τ := by
    intro τ _
    have h2a : HasDerivAt (fun τ : ℝ => (τ * s) • p.2) (s • p.2) τ := by
      simpa using ((hasDerivAt_id τ).mul_const s).smul_const p.2
    have h2 : HasDerivAt (fun τ : ℝ => (p.1, (τ * s) • p.2)) ((0 : ℝ), s • p.2) τ :=
      (hasDerivAt_const τ p.1).prodMk h2a
    have h3 := ((hβ.differentiable (by simp)) (p.1, (τ * s) • p.2)).hasFDerivAt.comp_hasDerivAt
      τ h2
    have e : (((0 : ℝ), s • p.2) : ℝ × ℂ) = s • (((0 : ℝ), p.2) : ℝ × ℂ) := by simp
    rw [e, (fderiv ℝ (fun q => (G q).2) (p.1, (τ * s) • p.2)).map_smul] at h3
    exact h3
  have hint : IntervalIntegrable
      (fun τ : ℝ => s • fderiv ℝ (fun q => (G q).2) (p.1, (τ * s) • p.2) (0, p.2))
      MeasureTheory.volume 0 1 := (hc.const_smul s).intervalIntegrable 0 1
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_smul] at key
  show s • ∫ τ in (0 : ℝ)..1, fderiv ℝ (fun q => (G q).2) (p.1, (τ * s) • p.2) (0, p.2) = _
  rw [key]
  simp [h0]

/-- At `s = 1` the straightening family is the map itself. -/
theorem straighten_one {G : ℝ × ℂ → ℝ × ℂ} (hG : ContDiff ℝ ∞ G) (h0 : ∀ t, (G (t, 0)).2 = 0)
    (p : ℝ × ℂ) : straighten G 1 p = G p := by
  have h := smul_straighten_snd hG h0 1 p
  rw [one_smul, one_smul] at h
  refine Prod.ext ?_ h
  show (G (p.1, (1 : ℝ) • p.2)).1 = (G p).1
  rw [one_smul]

/-- At `s = 0` the straightening family is the derivative across the core. -/
theorem straighten_zero (G : ℝ × ℂ → ℝ × ℂ) (p : ℝ × ℂ) :
    straighten G 0 p = ((G (p.1, 0)).1, fderiv ℝ (fun q => (G q).2) (p.1, 0) (0, p.2)) := by
  simp [straighten]

/-- For `s ≠ 0` the straightening family is the map conjugated by the rescaling of the discs. -/
theorem straighten_of_ne_zero {G : ℝ × ℂ → ℝ × ℂ} (hG : ContDiff ℝ ∞ G)
    (h0 : ∀ t, (G (t, 0)).2 = 0) {s : ℝ} (hs : s ≠ 0) (p : ℝ × ℂ) :
    straighten G s p = ((G (p.1, s • p.2)).1, s⁻¹ • (G (p.1, s • p.2)).2) := by
  refine Prod.ext rfl ?_
  show (straighten G s p).2 = s⁻¹ • (G (p.1, s • p.2)).2
  rw [← smul_straighten_snd hG h0 s p, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- An injective real-linear map of the plane carries `1` and `i` to a frame. -/
theorem im_conj_mul_ne_zero_of_injective {ℓ : ℂ →L[ℝ] ℂ} (h : ∀ v, ℓ v = 0 → v = 0) :
    ((starRingEnd ℂ) (ℓ 1) * ℓ Complex.I).im ≠ 0 := by
  intro hdet
  have hℓ : ∀ x y : ℝ, ℓ ⟨x, y⟩ = (x : ℂ) * ℓ 1 + (y : ℂ) * ℓ Complex.I := by
    intro x y
    have e : (⟨x, y⟩ : ℂ) = x • (1 : ℂ) + y • Complex.I := by
      apply Complex.ext <;> simp
    rw [e, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hdet' : (ℓ 1).re * (ℓ Complex.I).im - (ℓ 1).im * (ℓ Complex.I).re = 0 := by
    have h1 := hdet
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h1
    linarith
  have h1 := h ⟨(ℓ Complex.I).im, -(ℓ 1).im⟩ (by
    rw [hℓ]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, Complex.ofReal_neg, Complex.neg_re, Complex.neg_im]
      linarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im, Complex.ofReal_neg, Complex.neg_re, Complex.neg_im]
      ring)
  have h2 := h ⟨(ℓ Complex.I).re, -(ℓ 1).re⟩ (by
    rw [hℓ]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, Complex.ofReal_neg, Complex.neg_re, Complex.neg_im]
      ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im, Complex.ofReal_neg, Complex.neg_re, Complex.neg_im]
      linarith)
  have him : (ℓ 1).im = 0 := by
    have := congrArg Complex.im h1
    simpa using this
  have hre : (ℓ 1).re = 0 := by
    have := congrArg Complex.im h2
    simpa using this
  have h3 : ℓ 1 = 0 := Complex.ext hre him
  exact one_ne_zero (h 1 h3)

/-- The determinant of the derivative across the core of a map `G` of `ℝ × ℂ` to itself that
fixes the core: the determinant, in the basis `(1, i)` of the plane, of the real-linear map
`w ↦ ∂G₂ (t, 0) (0, w)`, where `G₂` is the disc coordinate of `G`.  It is positive when `G`
preserves the orientation of the discs along the core. -/
def coreDet (G : ℝ × ℂ → ℝ × ℂ) (t : ℝ) : ℝ :=
  ((starRingEnd ℂ) (fderiv ℝ (fun q => (G q).2) (t, 0) (0, 1)) *
    fderiv ℝ (fun q => (G q).2) (t, 0) (0, Complex.I)).im

/-- **Straightening along the core.**  A smooth map `G` of `ℝ × ℂ` to itself that descends to an
embedding of the open solid torus fixing the core is joined, through a core family, to the
fibrewise linear map `(t, w) ↦ (t, Re w · a t + Im w · b t)` given by its derivative across the
core, where `(a t, b t)` is a smooth `2π`-periodic loop of frames of the plane, of determinant
`Knot.coreDet G t`. -/
theorem exists_isCoreFamily_straighten {G : ℝ × ℂ → ℝ × ℂ} (hG : IsCoreFamily fun _ : ℝ => G) :
    ∃ (Γ : ℝ → ℝ × ℂ → ℝ × ℂ) (a b : ℝ → ℂ), IsCoreFamily Γ ∧ (∀ p, Γ 1 p = G p) ∧
      ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ (∀ t, a (t + 2 * π) = a t) ∧
      (∀ t, b (t + 2 * π) = b t) ∧ (∀ t, ((starRingEnd ℂ) (a t) * b t).im = coreDet G t) ∧
      (∀ t, coreDet G t ≠ 0) ∧
      ∀ p, Γ 0 p = (p.1, (p.2.re : ℂ) * a p.1 + (p.2.im : ℂ) * b p.1) := by
  have hGs : ContDiff ℝ ∞ G :=
    hG.contDiff.comp (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)
  have hGd : Differentiable ℝ G := hGs.differentiable (by simp)
  have h0 : ∀ t, (G (t, 0)).2 = 0 := fun t => by rw [hG.core 0 t]
  have hβ : ContDiff ℝ ∞ fun q => (G q).2 := hGs.snd
  have hd : ContDiff ℝ ∞ (fderiv ℝ fun q => (G q).2) := hβ.fderiv_right (by simp)
  -- the derivative of the second coordinate is periodic
  have hper : ∀ (t : ℝ) (w : ℂ), fderiv ℝ (fun q => (G q).2) (t + 2 * π, w) =
      fderiv ℝ (fun q => (G q).2) (t, w) := by
    intro t w
    have e1 : (fun q : ℝ × ℂ => (G (q + (2 * π, 0))).2) = fun q => (G q).2 := by
      funext q
      have h := hG.map_add 0 q.1 q.2
      show (G (q.1 + 2 * π, q.2 + 0)).2 = (G q).2
      rw [add_zero, h]
    have e2 : ((t + 2 * π, w) : ℝ × ℂ) = (t, w) + (2 * π, 0) := by simp
    rw [e2, ← fderiv_comp_add_right (f := fun q => (G q).2) (a := ((2 * π, 0) : ℝ × ℂ)), e1]
  -- the derivative across the core is injective
  have hinj : ∀ (t : ℝ) (v : ℂ), fderiv ℝ (fun q => (G q).2) (t, 0) (0, v) = 0 → v = 0 := by
    intro t v hv
    have hsnd : fderiv ℝ (fun q => (G q).2) (t, 0) =
        (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (fderiv ℝ G (t, 0)) :=
      ((hGd (t, 0)).hasFDerivAt.snd).fderiv
    have hcore : fderiv ℝ G (t, 0) (1, 0) = (1, 0) := by
      have h1 : HasDerivAt (fun τ : ℝ => ((τ, 0) : ℝ × ℂ)) ((1, 0) : ℝ × ℂ) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ))
      have h2 := (hGd (t, 0)).hasFDerivAt.comp_hasDerivAt t h1
      have e : (fun τ : ℝ => G (τ, 0)) = fun τ : ℝ => ((τ, 0) : ℝ × ℂ) :=
        funext fun τ => hG.core 0 τ
      have h3 : HasDerivAt (fun τ : ℝ => G (τ, 0)) ((1, 0) : ℝ × ℂ) t := by
        rw [e]
        exact h1
      exact h2.unique h3
    rw [hsnd] at hv
    have hv' : (fderiv ℝ G (t, 0) (0, v)).2 = 0 := hv
    set c : ℝ := (fderiv ℝ G (t, 0) (0, v)).1 with hc
    have e1 : fderiv ℝ G (t, 0) (0, v) = fderiv ℝ G (t, 0) (c, 0) := by
      have e2 : ((c, 0) : ℝ × ℂ) = c • ((1, 0) : ℝ × ℂ) := by simp
      rw [e2, map_smul, hcore]
      refine Prod.ext ?_ ?_
      · simp [hc]
      · simp [hv']
    have e3 := hG.fderiv_inj 0 (t, 0) e1
    exact (Prod.ext_iff.1 e3).2
  set a : ℝ → ℂ := fun t => fderiv ℝ (fun q => (G q).2) (t, 0) (0, 1) with ha
  set b : ℝ → ℂ := fun t => fderiv ℝ (fun q => (G q).2) (t, 0) (0, Complex.I) with hb
  have hframe : ∀ (t : ℝ) (w : ℂ), fderiv ℝ (fun q => (G q).2) (t, 0) (0, w) =
      (w.re : ℂ) * a t + (w.im : ℂ) * b t := by
    intro t w
    have e : ((0, w) : ℝ × ℂ) = w.re • ((0, 1) : ℝ × ℂ) + w.im • ((0, Complex.I) : ℝ × ℂ) := by
      refine Prod.ext (by simp) ?_
      apply Complex.ext <;> simp
    rw [e, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hasm : ContDiff ℝ ∞ a :=
    (hd.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  have hbsm : ContDiff ℝ ∞ b :=
    (hd.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  have hpa : ∀ t, a (t + 2 * π) = a t := fun t => by rw [ha]; simp only; rw [hper]
  have hpb : ∀ t, b (t + 2 * π) = b t := fun t => by rw [hb]; simp only; rw [hper]
  have hab : ∀ t, ((starRingEnd ℂ) (a t) * b t).im ≠ 0 := by
    intro t
    let ℓ : ℂ →L[ℝ] ℂ :=
      (fderiv ℝ (fun q => (G q).2) (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
    exact im_conj_mul_ne_zero_of_injective (ℓ := ℓ) fun v hv => hinj t v hv
  -- the linear end of the family
  have hlin := isCoreFamily_of_frame (a := fun _ => a) (b := fun _ => b)
    (hasm.comp contDiff_snd) (hbsm.comp contDiff_snd) (fun _ => hpa) (fun _ => hpb)
    (fun _ => hab)
  have hzero : ∀ p, straighten G 0 p = (p.1, (p.2.re : ℂ) * a p.1 + (p.2.im : ℂ) * b p.1) := by
    intro p
    rw [straighten_zero, hG.core 0 p.1, hframe]
  have hzero' : straighten G 0 =
      fun p => (p.1, (p.2.re : ℂ) * a p.1 + (p.2.im : ℂ) * b p.1) := funext hzero
  refine ⟨straighten G, a, b, ?_, straighten_one hGs h0, hasm, hbsm, hpa, hpb, fun _ => rfl, hab,
    hzero⟩
  refine ⟨contDiff_straighten hGs, ?_, ?_, ?_, ?_⟩
  · intro u t w
    refine Prod.ext ?_ ?_
    · show (G (t + 2 * π, u • w)).1 = (G (t, u • w)).1 + 2 * π
      rw [hG.map_add 0 t (u • w)]
    · show (∫ τ in (0 : ℝ)..1, fderiv ℝ (fun q => (G q).2) (t + 2 * π, (τ * u) • w) (0, w)) =
        ∫ τ in (0 : ℝ)..1, fderiv ℝ (fun q => (G q).2) (t, (τ * u) • w) (0, w)
      simp only [hper]
  · intro u t
    refine Prod.ext ?_ ?_
    · show (G (t, u • (0 : ℂ))).1 = t
      rw [smul_zero, hG.core 0 t]
    · show (∫ τ in (0 : ℝ)..1, fderiv ℝ (fun q => (G q).2) (t, (τ * u) • (0 : ℂ)) (0, 0)) = 0
      have e : ((0, 0) : ℝ × ℂ) = 0 := rfl
      simp [e]
  · intro u p q h2 hk
    by_cases hu : u = 0
    · subst hu
      rw [hzero'] at h2 hk
      exact hlin.inj 0 p q h2 hk
    · rw [straighten_of_ne_zero hGs h0 hu p, straighten_of_ne_zero hGs h0 hu q] at h2 hk
      have h2' : (G (p.1, u • p.2)).2 = (G (q.1, u • q.2)).2 :=
        smul_right_injective ℂ (inv_ne_zero hu) h2
      obtain ⟨h3, h4⟩ := hG.inj 0 (p.1, u • p.2) (q.1, u • q.2) h2' hk
      exact ⟨smul_right_injective ℂ hu h3, h4⟩
  · intro u p
    by_cases hu : u = 0
    · subst hu
      rw [hzero']
      exact hlin.fderiv_inj 0 p
    · let D : ℝ → ℝ × ℂ →L[ℝ] ℝ × ℂ := fun c =>
        (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℂ)
      have hD : ∀ c : ℝ, c ≠ 0 → Function.Injective (D c) := by
        intro c hc x y hxy
        have h1 : (D c x).1 = (D c y).1 := congrArg Prod.fst hxy
        have h2 : (D c x).2 = (D c y).2 := congrArg Prod.snd hxy
        exact Prod.ext h1 (smul_right_injective ℂ hc h2)
      have e : straighten G u = fun p => D u⁻¹ (G (D u p)) :=
        funext fun p => straighten_of_ne_zero hGs h0 hu p
      have h1 : HasFDerivAt (fun p => D u⁻¹ (G (D u p)))
          ((D u⁻¹).comp ((fderiv ℝ G (D u p)).comp (D u))) p :=
        (D u⁻¹).hasFDerivAt.comp p ((hGd (D u p)).hasFDerivAt.comp p (D u).hasFDerivAt)
      rw [e, h1.fderiv]
      exact (hD u⁻¹ (inv_ne_zero hu)).comp ((hG.fderiv_inj 0 (D u p)).comp (hD u hu))

end Knot
