/-
Maps to the circle on the complement of a fibre, changed in a collar of the fibre.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Orientation.Coorientation
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CollarMaps.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Laws
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Maps that are constant across a collar

A collar of the fibre of a map `E` to the circle has a smooth projection to the surface.  So a map
to the circle on the complement of the fibre can be changed in the collar until it does not depend
on the distance from the fibre, and is there any map of the surface in the same class.

## Main results

* `FurtherProofs.PropertyP.IsCollar.reverse`
* `FurtherProofs.PropertyP.IsCollar.exists_constant`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {E Φ : N → ℂ} {J : S × ℝ → N} {ρ : ℝ} {η : S → ℝ}

namespace IsCollar

/-- The collar with its sides exchanged is one of the conjugate map. -/
theorem reverse (hJ : IsCollar E J ρ) (hρ : ρ ≤ Real.pi) :
    IsCollar (fun x => conj (E x)) (fun p => J (p.1, -p.2)) ρ := by
  have h1 : ∀ {t}, t ∈ Ioo (-ρ) ρ → -t ∈ Ioo (-ρ) ρ := fun ht => ⟨neg_lt_neg ht.2, neg_lt.1 ht.1⟩
  have hr : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      fun p : S × ℝ => (p.1, -p.2) :=
    ((Diffeomorph.refl (𝓡 2) S ∞).prodCongr
      (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph).isLocalDiffeomorph
  refine ⟨hJ.pos, hJ.contMDiff.comp hr.contMDiff, fun p hp p' hp' h => ?_, fun s t ht => ?_,
    fun s t ht => ?_, fun x hx => ?_⟩
  · have := hJ.injOn (show (p.1, -p.2) ∈ univ ×ˢ Ioo (-ρ) ρ from ⟨mem_univ _, h1 hp.2⟩)
      (show (p'.1, -p'.2) ∈ univ ×ˢ Ioo (-ρ) ρ from ⟨mem_univ _, h1 hp'.2⟩) h
    exact Prod.ext (Prod.ext_iff.1 this).1 (neg_injective (Prod.ext_iff.1 this).2)
  · exact (hr (s, t)).comp _ _ (hJ.isLocalDiffeomorphAt s (-t) (h1 ht))
  · rw [hJ.apply_eq s _ (h1 ht), ← exp_conj]
    simp
  · have h2 : arg (E x) ≠ Real.pi := fun h => by
      rw [arg_conj, if_pos h, abs_of_pos Real.pi_pos] at hx
      exact hx.not_ge hρ
    rw [arg_conj, if_neg h2] at hx ⊢
    rw [abs_neg] at hx
    simpa using hJ.exists_eq x hx

/-- The dual curves of the fibre are ones of the surface. -/
theorem hasDualCurves [Nonempty S] (hJ : IsCollar E J ρ) (hρ : ρ ≤ Real.pi) {m : ℕ}
    (h : HasDualCurves {x | E x = 1} m) : HasDualCurves (univ : Set S) m := by
  obtain ⟨u, c, h1, h2⟩ := h
  obtain ⟨r, hrJ, hr⟩ := hJ.exists_projection hρ
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  have hE0 : ∀ s, E (J (s, 0)) = 1 := fun s => by simp [hJ.apply_eq s 0 h0]
  have hr1 : ∀ x, E x = 1 → J (r x, 0) = x ∧ ContinuousAt r x := fun x hx => by
    have h3 := hr x (by rw [hx, arg_one, abs_zero]; exact hJ.pos)
    rw [hx, arg_one] at h3
    exact ⟨h3.1, h3.2.continuousAt⟩
  refine ⟨fun i s => u i (J (s, 0)), fun i t => r (c i t), fun i => ⟨(h1 i).1.comp
    (hJ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    fun s _ => hE0 s, fun s _ => (h1 i).2.1 _ (hE0 s), continuous_iff_continuousAt.2 fun t =>
    (hr1 _ ((h1 i).2.2.mem t)).2.comp (h1 i).2.2.continuous.continuousAt,
    fun t => congrArg r ((h1 i).2.2.periodic t), fun _ => mem_univ _⟩, fun i j => ?_⟩
  obtain ⟨θ, h3, h4, h5⟩ := h2 i j
  exact ⟨θ, h3, h4, fun t => by simp only [(hr1 _ ((h1 j).2.2.mem t)).1, h5]⟩

/-- The surface of a collar in an oriented manifold has an orientation. -/
theorem nonempty_orientation [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 2) ∞ S] [Nonempty S]
    (hJ : IsCollar E J ρ) (hρ : ρ ≤ Real.pi) (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E)
    (o : Manifold.Orientation (𝓡 3) N) : Nonempty (Manifold.Orientation (𝓡 2) S) := by
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  have hE0 : ∀ s, E (J (s, 0)) = 1 := fun s => by simp [hJ.apply_eq s 0 h0]
  have hι : ContMDiff (𝓡 2) (𝓡 3) ∞ fun s => J (s, 0) :=
    hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (E x).im := imCLM.contDiff.comp_contMDiff hE
  obtain ⟨r, hrJ, hr⟩ := hJ.exists_projection hρ
  have hinj : ∀ s, Injective (mfderiv (𝓡 2) (𝓡 3) (fun s => J (s, 0)) s) := fun s => by
    have h1 := ((hr (J (s, 0)) (by rw [hE0, arg_one, abs_zero]; exact hJ.pos)).2.mdifferentiableAt
      (by simp)).hasMFDerivAt.comp s (hι.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡 2) (𝓡 2) (r ∘ fun s => J (s, 0)) s
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :=
      (hasMFDerivAt_id s).congr_of_eventuallyEq (.of_forall fun s => hrJ s 0 h0)
    exact LeftInverse.injective (g := mfderiv (𝓡 3) (𝓡 2) r (J (s, 0))) fun v =>
      DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) v
  have hreg : ∀ s, mvfderiv (𝓡 3) (fun x => (E x).im) (J (s, 0)) ≠ 0 := fun s h => by
    have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (E x).im) (J (s, 0)) 0 := by
      have h2 := (him.mdifferentiableAt (x := J (s, 0)) (by simp)).hasMFDerivAt
      exact h2.congr_mfderiv h
    have h2 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => J (s, t) :=
      hJ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    have h3 : HasFDerivAt ((fun x => (E x).im) ∘ fun t : ℝ => J (s, t)) (0 : ℝ →L[ℝ] ℝ) 0 :=
      (h1.comp (0 : ℝ) (h2.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
    have h4 : HasDerivAt ((fun x => (E x).im) ∘ fun t : ℝ => J (s, t)) (Real.cos 0) 0 := by
      refine (Real.hasDerivAt_sin 0).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
      rw [comp_apply, hJ.apply_eq s t ht, exp_ofReal_mul_I_im]
    have h5 := h3.hasDerivAt.unique h4
    rw [Real.cos_zero] at h5
    exact zero_ne_one h5
  obtain ⟨R, -⟩ := o.exists_coorientation (I := 𝓡 2) (Y := S) (Module.finBasis ℝ ℝ).orientation
    (hι.of_le (by simp)) (him.of_le (by simp)) (fun s => by rw [hE0, one_im]) hinj hreg (by simp)
  exact ⟨R⟩

variable [CompactSpace S] [Nonempty S] [T2Space N]

/-- **Constancy next to a fibre.**  A map to the circle on the complement of the fibre is changed on
one side of a collar so that next to the fibre it does not depend on the distance, and is there a
given map of the surface in its class. -/
theorem exists_constant (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi)
    (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) (hΦ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ {x | E x ≠ 1})
    (hΦ1 : ∀ x, E x ≠ 1 → ‖Φ x‖ = 1) (hη : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ η) :
    ∃ Φ' : N → ℂ, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ' {x | E x ≠ 1} ∧ (∀ x, E x ≠ 1 → ‖Φ' x‖ = 1) ∧
      (∀ s, ∀ t ∈ Ioo 0 (ρ / 4), Φ' (J (s, t)) = Φ (J (s, ρ / 2)) * exp (η s * I)) ∧
      ∀ x, arg (E x) ∉ Ioo 0 ρ → Φ' x = Φ x := by
  classical
  have hρ0 := hJ.pos
  obtain ⟨r, hrJ, hr⟩ := hJ.exists_projection hρ.le
  -- the new distance
  set τ : ℝ → ℝ := fun t => Real.smoothTransition ((t - ρ / 4) / (ρ / 4)) with hτ
  have hτs : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hτ0 : ∀ t, t ≤ ρ / 4 → τ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hτ1 : ∀ t, ρ / 2 ≤ t → τ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have hτI : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set σ : ℝ → ℝ := fun t => ρ / 2 + τ t * (t - ρ / 2) with hσ
  have hσs : ContDiff ℝ ∞ σ := contDiff_const.add (hτs.mul (contDiff_id.sub contDiff_const))
  have hσI : ∀ t ∈ Ioo 0 ρ, σ t ∈ Ioo 0 ρ := fun t ht => by
    have := hτI t
    constructor
    · have : 0 < (1 - τ t) * (ρ / 2) + τ t * t := by
        rcases this.1.eq_or_lt with h | h
        · rw [← h]; linarith
        · nlinarith [mul_pos h ht.1, this.2]
      simp only [hσ]; linarith
    · have : 0 < (1 - τ t) * (ρ / 2) + τ t * (ρ - t) := by
        rcases this.1.eq_or_lt with h | h
        · rw [← h]; linarith
        · nlinarith [mul_pos h (sub_pos.2 ht.2), this.2]
      simp only [hσ]; linarith
  have hJ1 : ∀ s, ∀ t ∈ Ioo 0 ρ, E (J (s, t)) ≠ 1 := fun s t ht h => by
    have := hJ.arg_apply hρ.le s (t := t) ⟨by linarith [ht.1], ht.2⟩
    rw [h, arg_one] at this
    exact ht.1.ne this
  -- the new map
  set Φ₁ : N → ℂ := fun x => Φ (J (r x, σ (arg (E x)))) *
    exp (((1 - τ (arg (E x))) * η (r x) : ℝ) * I) with hΦ₁
  let Φ' : N → ℂ := fun x => if arg (E x) ∈ Ioo 0 ρ then Φ₁ x else Φ x
  have hfar : ∀ x, arg (E x) ∉ Ioc 0 (ρ / 2) → Φ' x = Φ x := fun x hx => by
    by_cases h : arg (E x) ∈ Ioo 0 ρ
    · have h1 : ρ / 2 < arg (E x) := not_le.1 fun h1 => hx ⟨h.1, h1⟩
      have h2 : σ (arg (E x)) = arg (E x) := by rw [hσ]; simp [hτ1 _ h1.le]
      simp only [Φ', if_pos h, hΦ₁, h2, hτ1 _ h1.le]
      rw [(hr x (by rw [abs_of_pos h.1]; exact h.2)).1]
      simp
    · exact if_neg h
  refine ⟨Φ', fun x hx => ContMDiffAt.contMDiffWithinAt ?_, fun x hx => ?_, fun s t ht => ?_,
    fun x hx => if_neg hx⟩
  · by_cases h : arg (E x) ∈ Ioo 0 ρ
    · have hx0 : E x ∈ slitPlane := mem_slitPlane_iff_arg.2
        ⟨(h.2.trans hρ).ne, fun h0 => h.1.ne (by rw [h0, arg_zero])⟩
      have ha : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => arg (E y)) x :=
        (Manifold.contDiffAt_arg hx0).contMDiffAt.comp x (hE x)
      have ho : ∀ᶠ y in 𝓝 x, arg (E y) ∈ Ioo 0 ρ :=
        ha.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds h)
      have hrx := (hr x (by rw [abs_of_pos h.1]; exact h.2)).2
      have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun y => Φ (J (r y, σ (arg (E y))))) x :=
        ((hΦ _ (hJ1 _ _ (hσI _ h))).contMDiffAt ((isOpen_ne_fun hE.continuous
          continuous_const).mem_nhds (hJ1 _ _ (hσI _ h)))).comp x
          ((hJ.contMDiff _).comp x (hrx.prodMk (hσs.contMDiff.contMDiffAt.comp x ha)))
      have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => (1 - τ (arg (E y))) * η (r y)) x :=
        (contMDiffAt_const.sub (hτs.contMDiff.contMDiffAt.comp x ha)).mul ((hη _).comp x hrx)
      have h3 : ContDiff ℝ ∞ fun t : ℝ => exp (t * I) :=
        (ofRealCLM.contDiff.mul contDiff_const).cexp
      refine ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp x
        (h1.prodMk_space (h3.contMDiff.contMDiffAt.comp x h2))).congr_of_eventuallyEq ?_
      filter_upwards [ho] with y hy
      exact if_pos hy
    · have hC : IsClosed (J '' univ ×ˢ Icc 0 (ρ / 2)) :=
        ((isCompact_univ.prod isCompact_Icc).image hJ.contMDiff.continuous).isClosed
      have hxC : x ∉ J '' univ ×ˢ Icc 0 (ρ / 2) := by
        rintro ⟨⟨s, t⟩, ⟨-, ht : t ∈ Icc 0 (ρ / 2)⟩, rfl⟩
        have h1 := hJ.arg_apply hρ.le s (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rcases ht.1.eq_or_lt with h2 | h2
        · refine hx ?_
          rw [hJ.apply_eq s t ⟨by linarith, by linarith⟩, ← h2]
          simp
        · exact h (by rw [h1]; exact ⟨h2, by linarith [ht.2]⟩)
      refine ((hΦ x hx).contMDiffAt ((isOpen_ne_fun hE.continuous continuous_const).mem_nhds
        hx)).congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds hxC] with y hy
      refine hfar y fun h1 => hy ⟨(r y, arg (E y)), ⟨mem_univ _, h1.1.le, h1.2⟩, (hr y ?_).1⟩
      rw [abs_of_pos h1.1]
      linarith [h1.2]
  · by_cases h : arg (E x) ∈ Ioo 0 ρ
    · simp only [Φ', if_pos h, hΦ₁]
      rw [norm_mul, norm_exp_ofReal_mul_I, hΦ1 _ (hJ1 _ _ (hσI _ h)), one_mul]
    · rw [show Φ' x = Φ x from if_neg h, hΦ1 x hx]
  · have ht' : t ∈ Ioo (-ρ) ρ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hJ.arg_apply hρ.le s ht'
    have h2 : σ t = ρ / 2 := by rw [hσ]; simp [hτ0 t ht.2.le]
    simp only [Φ', h1, if_pos (show t ∈ Ioo 0 ρ from ⟨ht.1, ht'.2⟩), hΦ₁, h2, hτ0 t ht.2.le,
      hrJ s t ht']
    simp

end IsCollar

end FurtherProofs.PropertyP

end
