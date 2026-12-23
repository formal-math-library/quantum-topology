/-
Arcs between the sheets at a triple line.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Arcs between two sheets

The three sheets at a triple line leave it in the directions `d = (1, 0, 0)`, `A = (-1/2, 1, 0)`
and `B = (-1/2, -1, 0)` of a space transverse to it.  A curve of directions from `d` to `A` that is
simple and misses `B` is, read in the plane by a stereographic projection from `B`, a simple arc
between two given points; rescaled initial pieces of such an arc straighten it without moving its
ends.  So any two such curves are joined by a family of them.

## Main definitions

* `HandleCalculus.LineField.IsSideArc`: the curves.

## Main results

* `HandleCalculus.LineField.exists_sideArcs`: two curves with straight starts are joined.
-/

noncomputable section

open Set Filter Topology

namespace HandleCalculus.LineField

/-- The distance from the origin in coordinates in which the ray `B` is the last axis, less the
last coordinate: positive off the ray `B`. -/
def stereoDen (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((x 0 - x 1 / 2) ^ 2 + x 2 ^ 2 + x 1 ^ 2) + x 1

/-- The stereographic projection of directions from the ray `B`. -/
def stereo (x : Fin 3 → ℝ) : ℂ :=
  (stereoDen x)⁻¹ • (⟨x 0 - x 1 / 2, x 2⟩ : ℂ)

/-- The point over `w` in which the denominator of the projection is `1`. -/
def stereoInv (w : ℂ) : Fin 3 → ℝ :=
  ![w.re - (w.re ^ 2 + w.im ^ 2 - 1) / 4, -((w.re ^ 2 + w.im ^ 2 - 1) / 2), w.im]

/-- The denominator is positive off the ray. -/
theorem stereoDen_pos {x : Fin 3 → ℝ} (hx : x 0 ≠ x 1 / 2 ∨ x 2 ≠ 0 ∨ 0 < x 1) :
    0 < stereoDen x := by
  have h2 : |x 1| ≤ Real.sqrt ((x 0 - x 1 / 2) ^ 2 + x 2 ^ 2 + x 1 ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  unfold stereoDen
  rcases lt_or_ge 0 (x 1) with h | h
  · linarith [Real.sqrt_nonneg ((x 0 - x 1 / 2) ^ 2 + x 2 ^ 2 + x 1 ^ 2)]
  · have hpos : 0 < (x 0 - x 1 / 2) ^ 2 + x 2 ^ 2 := by
      rcases hx with h' | h' | h'
      · have := mul_self_pos.2 (sub_ne_zero.2 h'); nlinarith
      · have := mul_self_pos.2 h'; nlinarith
      · linarith
    have : |x 1| < Real.sqrt ((x 0 - x 1 / 2) ^ 2 + x 2 ^ 2 + x 1 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [neg_abs_le (x 1)]

/-- A point is the point over its projection times the denominator. -/
theorem stereoDen_smul_stereoInv {x : Fin 3 → ℝ} (hx : 0 < stereoDen x) :
    stereoDen x • stereoInv (stereo x) = x := by
  have hN := Real.mul_self_sqrt
    (add_nonneg (add_nonneg (sq_nonneg (x 0 - x 1 / 2)) (sq_nonneg (x 2))) (sq_nonneg (x 1)))
  set N := Real.sqrt ((x 0 - x 1 / 2) ^ 2 + x 2 ^ 2 + x 1 ^ 2) with hNdef
  have hD : stereoDen x = N + x 1 := rfl
  have hne : stereoDen x ≠ 0 := hx.ne'
  ext i
  fin_cases i <;> simp [stereo, stereoInv] <;> rw [hD] at hne ⊢ <;> field_simp
  · nlinarith [hN]
  · nlinarith [hN]

/-- The projection of the point over `w` is `w`. -/
theorem stereo_stereoInv (w : ℂ) : stereoDen (stereoInv w) = 1 ∧ stereo (stereoInv w) = w := by
  have h1 : stereoDen (stereoInv w) = 1 := by
    have : (stereoInv w 0 - stereoInv w 1 / 2) ^ 2 + stereoInv w 2 ^ 2 + stereoInv w 1 ^ 2 =
        ((w.re ^ 2 + w.im ^ 2 + 1) / 2) ^ 2 := by
      simp [stereoInv]; ring
    rw [stereoDen, this, Real.sqrt_sq (by positivity)]
    simp [stereoInv]; ring
  refine ⟨h1, ?_⟩
  rw [stereo, h1, inv_one, one_smul]
  apply Complex.ext <;> simp [stereoInv]; ring

/-- The denominator is homogeneous. -/
theorem stereoDen_smul {m : ℝ} (hm : 0 ≤ m) (x : Fin 3 → ℝ) :
    stereoDen (m • x) = m * stereoDen x := by
  have : ((m • x) 0 - (m • x) 1 / 2) ^ 2 + (m • x) 2 ^ 2 + (m • x) 1 ^ 2 =
      m ^ 2 * ((x 0 - x 1 / 2) ^ 2 + x 2 ^ 2 + x 1 ^ 2) := by
    simp; ring
  rw [stereoDen, stereoDen, this, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm]
  simp [mul_add]

/-- The projection only sees directions. -/
theorem stereo_smul {m : ℝ} (hm : 0 < m) (x : Fin 3 → ℝ) : stereo (m • x) = stereo x := by
  have : (⟨(m • x) 0 - (m • x) 1 / 2, (m • x) 2⟩ : ℂ) = m • (⟨x 0 - x 1 / 2, x 2⟩ : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [stereo, stereo, this, stereoDen_smul hm.le, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hm.ne', mul_one]

/-- The projection of the first sheet's direction. -/
theorem stereo_first : stereoDen ![1, 0, 0] = 1 ∧ stereo ![1, 0, 0] = 1 := by
  have h : stereoDen ![1, 0, 0] = 1 := by simp [stereoDen]
  refine ⟨h, ?_⟩
  rw [stereo, h, inv_one, one_smul]
  apply Complex.ext <;> simp

/-- The projection of the side `A` differs from that of `d`. -/
theorem stereo_side_ne : stereo ![-(1 / 2), 1, 0] ≠ 1 := by
  intro h
  have hx : 0 < stereoDen ![-(1 / 2), 1, 0] := stereoDen_pos (.inr (.inr (by simp)))
  have h' := congrArg Complex.re h
  simp [stereo] at h'
  have : 0 < (stereoDen ![-(1 / 2), 1, 0])⁻¹ := inv_pos.2 hx
  linarith

/-- A curve of nonzero vectors from `d` to a positive multiple of `A` that misses the ray `B` and
has no direction twice. -/
structure IsSideArc (ω : ℝ → Fin 3 → ℝ) : Prop where
  continuousOn : ContinuousOn ω (Icc 0 1)
  apply_zero : ω 0 = ![1, 0, 0]
  apply_one : ∃ m > (0 : ℝ), ω 1 = m • ![-(1 / 2), 1, 0]
  den_pos : ∀ σ ∈ Icc (0 : ℝ) 1, 0 < stereoDen (ω σ)
  injOn : InjOn (fun σ => stereo (ω σ)) (Icc 0 1)

/-- The denominator is continuous. -/
theorem continuous_stereoDen : Continuous stereoDen := by
  unfold stereoDen; fun_prop

/-- The projection is continuous off the ray. -/
theorem continuousOn_stereo : ContinuousOn stereo {x | 0 < stereoDen x} := by
  have hl : Continuous fun x : Fin 3 → ℝ => (⟨x 0 - x 1 / 2, x 2⟩ : ℂ) :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      (((continuous_apply (0 : Fin 3)).sub ((continuous_apply 1).div_const 2)).prodMk
        (continuous_apply 2))).congr fun x => by apply Complex.ext <;> simp
  exact (continuous_stereoDen.continuousOn.inv₀ fun x hx => ne_of_gt hx).smul hl.continuousOn

/-- A side arc is read continuously in the plane. -/
theorem IsSideArc.continuousOn_stereo {ω : ℝ → Fin 3 → ℝ} (h : IsSideArc ω) :
    ContinuousOn (fun σ => stereo (ω σ)) (Icc 0 1) :=
  LineField.continuousOn_stereo.comp h.continuousOn h.den_pos

/-- The inverse projection is continuous. -/
theorem continuous_stereoInv : Continuous stereoInv :=
  continuous_pi fun i => by fin_cases i <;> simp [stereoInv] <;> fun_prop

/-- The slopes from the start of a side arc with straight start, in the plane, extend continuously
to the start and have no zero. -/
theorem IsSideArc.exists_slope {ω : ℝ → Fin 3 → ℝ} (h : IsSideArc ω) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {v : Fin 3 → ℝ} (hv : ∀ σ ∈ Icc 0 δ, ω σ = ![1, 0, 0] + σ • v) :
    ∃ Q : ℝ → ℂ, ContinuousOn Q (Icc 0 1) ∧ (∀ σ ∈ Icc (0 : ℝ) 1, Q σ ≠ 0) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, (σ : ℂ) * Q σ = stereo (ω σ) - 1 := by
  classical
  let β : ℝ → ℂ := fun σ => stereo (![1, 0, 0] + σ • v)
  have hd0 : HasDerivAt (fun σ : ℝ => ![1, 0, 0] + σ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ![1, 0, 0]
  have hden : DifferentiableAt ℝ stereoDen ![1, 0, 0] := by
    unfold stereoDen
    exact ((by fun_prop : DifferentiableAt ℝ
      (fun x : Fin 3 → ℝ => (x 0 - x 1 / 2) ^ 2 + x 2 ^ 2 + x 1 ^ 2) ![1, 0, 0]).sqrt
        (by simp)).add (by fun_prop)
  have hst : DifferentiableAt ℝ stereo ![1, 0, 0] := by
    have hlin : (fun x : Fin 3 → ℝ => (⟨x 0 - x 1 / 2, x 2⟩ : ℂ)) =
        fun x => ((x 0 - x 1 / 2 : ℝ) : ℂ) + ((x 2 : ℝ) : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp
    have hl : DifferentiableAt ℝ (fun x : Fin 3 → ℝ => (⟨x 0 - x 1 / 2, x 2⟩ : ℂ)) ![1, 0, 0] := by
      rw [hlin]
      exact (Complex.ofRealCLM.differentiableAt.comp (f := fun x : Fin 3 → ℝ => x 0 - x 1 / 2) _
        (by fun_prop)).add ((Complex.ofRealCLM.differentiableAt.comp
          (f := fun x : Fin 3 → ℝ => x 2) _ (by fun_prop)).mul_const Complex.I)
    exact (hden.inv (by rw [stereo_first.1]; exact one_ne_zero)).smul hl
  have hβ : HasDerivAt β (deriv β 0) 0 := by
    refine DifferentiableAt.hasDerivAt ?_
    have e : (![1, 0, 0] : Fin 3 → ℝ) + (0 : ℝ) • v = ![1, 0, 0] := by simp
    exact DifferentiableAt.comp (0 : ℝ) (e.symm ▸ hst) hd0.differentiableAt
  let Q : ℝ → ℂ := fun σ => if σ = 0 then deriv β 0 else (σ : ℂ)⁻¹ * (stereo (ω σ) - 1)
  have h0 : stereo (ω 0) = 1 := by rw [h.apply_zero]; exact stereo_first.2
  have hQmul : ∀ σ ∈ Icc (0 : ℝ) 1, (σ : ℂ) * Q σ = stereo (ω σ) - 1 := by
    intro σ _
    by_cases hσ : σ = 0
    · simp [hσ, h0]
    · simp [Q, hσ]
  refine ⟨Q, ?_, fun σ hσ hQ => ?_, hQmul⟩
  · intro σ hσ
    by_cases hσ0 : σ = 0
    · subst hσ0
      have hs := hasDerivAt_iff_tendsto_slope.1 hβ
      rw [ContinuousWithinAt, show Q 0 = deriv β 0 from if_pos rfl,
        ← sdiff_union_of_subset (singleton_subset_iff.2 hσ), nhdsWithin_union,
        tendsto_sup, nhdsWithin_singleton]
      refine ⟨(hs.mono_left (nhdsWithin_mono _ fun x hx => hx.2)).congr' ?_, by
        rw [tendsto_pure_left]; intro s hs'; exact (show Q 0 = deriv β 0 from if_pos rfl) ▸
          mem_of_mem_nhds hs'⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
        with s hs1 hs2
      have hs0 : s ≠ 0 := hs1.2
      have e1 : β s = stereo (ω s) :=
        (congrArg stereo (hv s ⟨hs1.1.1, (mem_Iio.1 hs2).le⟩)).symm
      have e2 : β 0 = 1 := by simp [β, stereo_first.2]
      simp [slope, Q, hs0, e1, e2, Algebra.smul_def]
    · have hc : ContinuousWithinAt (fun s : ℝ => (s : ℂ)⁻¹ * (stereo (ω s) - 1)) (Icc 0 1) σ := by
        exact ((Complex.continuous_ofReal.continuousWithinAt).inv₀ (by simpa using hσ0)).mul
          ((h.continuousOn_stereo σ hσ).sub continuousWithinAt_const)
      refine hc.congr_of_eventuallyEq ?_ (if_neg hσ0)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hσ0)] with s hs
      exact if_neg hs
  · by_cases hσ0 : σ = 0
    · subst hσ0
      have hβ0 : deriv β 0 = 0 := by simpa [Q] using hQ
      rw [hβ0] at hβ
      have hβe : β 0 = 1 := by simp [β, stereo_first.2]
      have hinv : DifferentiableAt ℝ stereoInv (β 0) := by
        have : ContDiff ℝ 1 stereoInv := contDiff_pi.2 fun i => by
          have hre : ContDiff ℝ 1 fun w : ℂ => w.re := Complex.reCLM.contDiff
          have him : ContDiff ℝ 1 fun w : ℂ => w.im := Complex.imCLM.contDiff
          fin_cases i <;> simp [stereoInv] <;> fun_prop
        exact this.differentiable (by norm_num) _
      have hcomp : HasDerivAt (fun s : ℝ => stereoInv (β s)) (0 : Fin 3 → ℝ) 0 := by
        have := hinv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hβ
        simp only [Function.comp_def, map_zero] at this
        exact this
      have hden' : HasDerivAt (fun s : ℝ => stereoDen (![1, 0, 0] + s • v))
          (deriv (fun s : ℝ => stereoDen (![1, 0, 0] + s • v)) 0) 0 :=
        DifferentiableAt.hasDerivAt (DifferentiableAt.comp (g := stereoDen) (0 : ℝ)
          (by simpa using hden) hd0.differentiableAt)
      have hprod := hden'.smul hcomp
      have hinv1 : stereoInv 1 = ![1, 0, 0] := by
        ext i; fin_cases i <;> simp [stereoInv]
      rw [smul_zero, zero_add, hβe, hinv1] at hprod
      have heq : (fun s : ℝ => stereoDen (![1, 0, 0] + s • v) • stereoInv (β s)) =ᶠ[𝓝 0]
          fun s => ![1, 0, 0] + s • v := by
        have hpos : ∀ᶠ s : ℝ in 𝓝 0, 0 < stereoDen (![1, 0, 0] + s • v) :=
          (continuous_stereoDen.comp (by fun_prop : Continuous fun s : ℝ =>
            (![1, 0, 0] : Fin 3 → ℝ) + s • v)).continuousAt.eventually
              (Ioi_mem_nhds (by simp [stereo_first.1]))
        filter_upwards [hpos] with s hs using stereoDen_smul_stereoInv hs
      set D := deriv (fun s : ℝ => stereoDen (![1, 0, 0] + s • v)) 0 with hD
      have huniq : v = D • (![1, 0, 0] : Fin 3 → ℝ) :=
        hd0.unique (hprod.congr_of_eventuallyEq heq.symm)
      obtain ⟨t, ht, hpos, ht0⟩ : ∃ t, t ∈ Icc 0 δ ∧ 0 < 1 + t * D ∧ t ≠ 0 := by
        have h1 : (0 : ℝ) < |D| + 1 := by positivity
        have ht := lt_min hδ (div_pos one_pos h1)
        refine ⟨min δ (1 / (|D| + 1)) / 2, ⟨by linarith, by linarith [min_le_left δ (1 / (|D| + 1))]⟩,
          ?_, by linarith⟩
        have h2 := min_le_right δ (1 / (|D| + 1))
        rw [le_div_iff₀ h1] at h2
        nlinarith [abs_nonneg D, neg_abs_le D]
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hδ1⟩
      refine ht0 (h.injOn htI (left_mem_Icc.2 zero_le_one) ?_)
      show stereo (ω t) = stereo (ω 0)
      rw [hv t ht, huniq, smul_smul, h.apply_zero,
        show (![1, 0, 0] : Fin 3 → ℝ) + (t * D) • ![1, 0, 0] = (1 + t * D) • ![1, 0, 0] by
          rw [add_smul, one_smul], stereo_smul hpos]
    · refine hσ0 (h.injOn hσ (left_mem_Icc.2 zero_le_one) ?_)
      show stereo (ω σ) = stereo (ω 0)
      have := hQmul σ hσ
      rw [hQ, mul_zero] at this
      rw [h0, sub_eq_zero.1 this.symm]

/-- Two side arcs with straight starts are joined by a family of side arcs. -/
theorem exists_sideArcs {ω ω' : ℝ → Fin 3 → ℝ} (h : IsSideArc ω) (h' : IsSideArc ω')
    (hl : ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∃ v : Fin 3 → ℝ, ∀ σ ∈ Icc 0 δ, ω σ = ![1, 0, 0] + σ • v)
    (hl' : ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∃ v : Fin 3 → ℝ, ∀ σ ∈ Icc 0 δ, ω' σ = ![1, 0, 0] + σ • v) :
    ∃ G : ℝ × ℝ → Fin 3 → ℝ, ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, G (0, σ) = ω σ ∧ G (1, σ) = ω' σ) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, IsSideArc fun σ => G (u, σ) := by
  obtain ⟨δ, hδ, hδ1, v, hv⟩ := hl
  obtain ⟨δ', hδ', hδ1', v', hv'⟩ := hl'
  obtain ⟨Q, hQ, hQ0, hQm⟩ := h.exists_slope hδ hδ1 hv
  obtain ⟨R, hR, hR0, hRm⟩ := h'.exists_slope hδ' hδ1' hv'
  set c : ℂ := stereo ![-(1 / 2), 1, 0] - 1
  have hc : c ≠ 0 := sub_ne_zero.2 stereo_side_ne
  let a : ℝ → ℝ := fun u => max 0 (1 - 2 * u)
  let b : ℝ → ℝ := fun u => max 0 (2 * u - 1)
  have ha : ∀ u ∈ Icc (0 : ℝ) 1, a u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [hu.1])⟩
  have hb : ∀ u ∈ Icc (0 : ℝ) 1, b u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [hu.2])⟩
  let γ : ℝ × ℝ → ℂ := fun p => (p.2 : ℂ) * (Q (a p.1 * p.2) / Q (a p.1)) *
    (R (b p.1 * p.2) / R (b p.1))
  let m : ℝ × ℝ → ℝ := fun p => (1 - p.1) * stereoDen (ω p.2) + p.1 * stereoDen (ω' p.2)
  let G : ℝ × ℝ → Fin 3 → ℝ := fun p => m p • stereoInv (1 + c * γ p)
  have hprod : ∀ w : ℝ → ℝ, (∀ u ∈ Icc (0 : ℝ) 1, w u ∈ Icc (0 : ℝ) 1) →
      MapsTo (fun p : ℝ × ℝ => w p.1 * p.2) (Icc 0 1 ×ˢ Icc 0 1) (Icc 0 1) := fun w hw p hp =>
    ⟨mul_nonneg (hw _ hp.1).1 hp.2.1, mul_le_one₀ (hw _ hp.1).2 hp.2.1 hp.2.2⟩
  have hm : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 < m p := fun p hp => by
    rcases hp.1.1.eq_or_lt with h0 | h0
    · simp [m, ← h0, h.den_pos _ hp.2]
    · have h1 := h.den_pos _ hp.2
      have h2 := h'.den_pos _ hp.2
      have h3 : 0 ≤ (1 - p.1) * stereoDen (ω p.2) := mul_nonneg (by linarith [hp.1.2]) h1.le
      have h4 : 0 < p.1 * stereoDen (ω' p.2) := mul_pos h0 h2
      simp only [m]; linarith
  have hside : stereo (ω 1) - 1 = c ∧ stereo (ω' 1) - 1 = c := by
    obtain ⟨k, hk, e⟩ := h.apply_one
    obtain ⟨k', hk', e'⟩ := h'.apply_one
    simp only [c, e, e', stereo_smul hk, stereo_smul hk', and_self]
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hQ1 : Q 1 = c := by simpa [hside.1] using hQm 1 hone
  have hR1 : R 1 = c := by simpa [hside.2] using hRm 1 hone
  have hGstereo : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      stereo (G p) = 1 + c * γ p ∧ 0 < stereoDen (G p) := fun p hp => by
    simp [G, stereo_smul (hm p hp), stereoDen_smul (hm p hp).le,
      (stereo_stereoInv _).1, (stereo_stereoInv _).2, hm p hp]
  have hGc : ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) := by
    have ha' : Continuous a := by fun_prop
    have hb' : Continuous b := by fun_prop
    have h2 : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (Icc 0 1 ×ˢ Icc 0 1) (Icc 0 1) := fun p hp => hp.2
    have hγ : ContinuousOn γ (Icc 0 1 ×ˢ Icc 0 1) :=
      ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.mul
        ((hQ.comp ((ha'.comp continuous_fst).mul continuous_snd).continuousOn (hprod a ha)).div
          (hQ.comp (ha'.comp continuous_fst).continuousOn fun p hp => ha _ hp.1)
          fun p hp => hQ0 _ (ha _ hp.1))).mul
        ((hR.comp ((hb'.comp continuous_fst).mul continuous_snd).continuousOn (hprod b hb)).div
          (hR.comp (hb'.comp continuous_fst).continuousOn fun p hp => hb _ hp.1)
          fun p hp => hR0 _ (hb _ hp.1))
    have hT : ContinuousOn (fun p : ℝ × ℝ => stereoInv (1 + c * γ p)) (Icc 0 1 ×ˢ Icc 0 1) :=
      continuous_stereoInv.comp_continuousOn (continuousOn_const.add (continuousOn_const.mul hγ))
    have hm' : ContinuousOn m (Icc 0 1 ×ˢ Icc 0 1) :=
      ((continuous_const.sub continuous_fst).continuousOn.mul (continuous_stereoDen.comp_continuousOn
        (h.continuousOn.comp continuous_snd.continuousOn h2))).add
      (continuous_fst.continuousOn.mul (continuous_stereoDen.comp_continuousOn
        (h'.continuousOn.comp continuous_snd.continuousOn h2)))
    exact hm'.smul hT
  refine ⟨G, hGc, fun σ hσ => ?_, fun u hu => ?_⟩
  · have e0 : R 0 ≠ 0 := hR0 0 (left_mem_Icc.2 zero_le_one)
    have e1 : Q 0 ≠ 0 := hQ0 0 (left_mem_Icc.2 zero_le_one)
    constructor
    · have : 1 + c * γ (0, σ) = stereo (ω σ) := by
        simp only [γ, a, b]
        norm_num [hQ1, e0]
        field_simp
        linear_combination hQm σ hσ
      simp [G, m, this, stereoDen_smul_stereoInv (h.den_pos σ hσ)]
    · have : 1 + c * γ (1, σ) = stereo (ω' σ) := by
        simp only [γ, a, b]
        norm_num [hR1, e1]
        field_simp
        linear_combination hRm σ hσ
      simp [G, m, this, stereoDen_smul_stereoInv (h'.den_pos σ hσ)]
  · refine ⟨?_, ?_, ?_, fun σ hσ => (hGstereo (u, σ) ⟨hu, hσ⟩).2, ?_⟩
    · exact hGc.comp (continuous_const.prodMk continuous_id).continuousOn fun σ hσ => ⟨hu, hσ⟩
    · have hd : stereoInv 1 = ![1, 0, 0] := by ext i; fin_cases i <;> simp [stereoInv]
      simp [G, γ, m, h.apply_zero, h'.apply_zero, stereo_first.1, hd]
    · have hp := hm (u, 1) ⟨hu, hone⟩
      have hA : 0 < stereoDen ![-(1 / 2), 1, 0] := stereoDen_pos (.inr (.inr (by simp)))
      refine ⟨m (u, 1) * (stereoDen ![-(1 / 2), 1, 0])⁻¹, mul_pos hp (inv_pos.2 hA), ?_⟩
      have : 1 + c * γ (u, 1) = stereo ![-(1 / 2), 1, 0] := by
        simp [γ, hQ0 _ (ha u hu), hR0 _ (hb u hu), c]
      show m (u, 1) • stereoInv (1 + c * γ (u, 1)) = _
      rw [this, mul_smul, ← inv_smul_smul₀ hA.ne' (stereoInv (stereo ![-(1 / 2), 1, 0]))]
      rw [stereoDen_smul_stereoInv hA]
    · intro s hs t ht hst
      have hst : 1 + c * γ (u, s) = 1 + c * γ (u, t) := by
        rw [← (hGstereo (u, s) ⟨hu, hs⟩).1, ← (hGstereo (u, t) ⟨hu, ht⟩).1]; exact hst
      have hγ := mul_left_cancel₀ hc (add_left_cancel hst)
      have hmem : ∀ w ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, w * x ∈ Icc (0 : ℝ) 1 :=
        fun w hw x hx => ⟨mul_nonneg hw.1 hx.1, mul_le_one₀ hw.2 hx.1 hx.2⟩
      rcases le_total u (1 / 2) with hu2 | hu2
      · have hbu : b u = 0 := max_eq_left (by linarith)
        simp only [γ, hbu, zero_mul, div_self (hR0 0 (left_mem_Icc.2 zero_le_one)), mul_one] at hγ
        rcases (ha u hu).1.eq_or_lt with hau | hau
        · rw [← hau] at hγ
          simpa [hQ0 0 (left_mem_Icc.2 zero_le_one)] using hγ
        · rw [← mul_div_assoc, ← mul_div_assoc, div_left_inj' (hQ0 _ (ha u hu))] at hγ
          refine mul_left_cancel₀ hau.ne' (h.injOn (hmem _ (ha u hu) s hs) (hmem _ (ha u hu) t ht) ?_)
          refine sub_left_injective (b := (1 : ℂ)) ?_
          show stereo (ω (a u * s)) - 1 = stereo (ω (a u * t)) - 1
          rw [← hQm _ (hmem _ (ha u hu) s hs), ← hQm _ (hmem _ (ha u hu) t ht)]
          push_cast
          linear_combination (a u : ℂ) * hγ
      · have hau : a u = 0 := max_eq_left (by linarith)
        simp only [γ, hau, zero_mul, div_self (hQ0 0 (left_mem_Icc.2 zero_le_one)), mul_one] at hγ
        rcases (hb u hu).1.eq_or_lt with hbu | hbu
        · rw [← hbu] at hγ
          simpa [hR0 0 (left_mem_Icc.2 zero_le_one)] using hγ
        · rw [← mul_div_assoc, ← mul_div_assoc, div_left_inj' (hR0 _ (hb u hu))] at hγ
          refine mul_left_cancel₀ hbu.ne'
            (h'.injOn (hmem _ (hb u hu) s hs) (hmem _ (hb u hu) t ht) ?_)
          refine sub_left_injective (b := (1 : ℂ)) ?_
          show stereo (ω' (b u * s)) - 1 = stereo (ω' (b u * t)) - 1
          rw [← hRm _ (hmem _ (hb u hu) s hs), ← hRm _ (hmem _ (hb u hu) t ht)]
          push_cast
          linear_combination (b u : ℂ) * hγ

end HandleCalculus.LineField

end
