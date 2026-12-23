/-
Generic height on a concordance: nondegenerate critical points with distinct critical values.
-/
import Canon.Lemmas.Analysis.GenericShear
import Canon.Lemmas.Analysis.NormalBand
import Canon.Lemmas.Analysis.VerticalShear
import Canon.Lemmas.Knot.Concordance.MorseHeight
import Canon.Lemmas.Knot.Concordance.Perturbation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Generic height on a concordance

A concordance between two knots of a finite-dimensional space can be moved, along the vertical
lines of `E × ℝ`, to a concordance whose height is a Morse function with distinct critical
values.

## Main results

* `Knot.IsConcordance.comp_vertical`: the image of a concordance under a map
  `(x, s) ↦ (x, s + σ (x, s))` that is increasing on the vertical lines through the annulus and
  fixes the heights near `0` and `1` is a concordance between the same knots.
* `Knot.IsConcordance.exists_nondegenerate_height`: a generic small linear shear, cut off near
  the two ends, makes all critical points of the height nondegenerate.
* `Knot.IsConcordance.exists_isMorseHeight_of_nondegenerate`: small bumps at the finitely many
  critical points separate the critical values.
* `Knot.Concordant.exists_isMorseHeight`: concordant knots are joined by a concordance whose
  height is a Morse function with distinct critical values.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K₀ K₁ : Link 𝓘(ℝ, E) E 1}
  {F : ℝ × ℝ → E × ℝ}

/-! ### Moving a concordance along the vertical lines -/

/-- **Moving a concordance along the vertical lines.**  Let `F` be a concordance in `E × ℝ` and
let `σ` be a smooth function on `E × ℝ` that vanishes below a positive height and above a height
smaller than `1`, such that on every vertical line through a point of the annulus the function
`s ↦ s + σ (x, s)` has positive derivative.  Then `(x, s) ↦ (x, s + σ (x, s))` carries the
annulus to a concordance between the same knots. -/
theorem IsConcordance.comp_vertical (hF : IsConcordance K₀ K₁ F) {σ : E × ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ x s, s ≤ ε → σ (x, s) = 0) (h1 : ∀ x s, 1 - ε ≤ s → σ (x, s) = 0)
    (hpos : ∀ p s, 0 < 1 + fderiv ℝ σ ((F p).1, s) (0, 1)) :
    IsConcordance K₀ K₁ fun p => ((F p).1, (F p).2 + σ (F p)) := by
  obtain ⟨hsm, hper, ⟨ε₀, hε₀, hbot⟩, ⟨ε₁, hε₁, htop⟩, hmem, hinj, himm⟩ :=
    isConcordance_iff_fderiv.1 hF
  have hσd : Differentiable ℝ σ := hσ.differentiable (by simp)
  have hmono : ∀ p, StrictMono fun s => s + σ ((F p).1, s) := fun p =>
    VerticalShear.strictMono_vertical hσd _ (hpos p)
  have hΨ : ContDiff ℝ ∞ fun z : E × ℝ => (z.1, z.2 + σ z) :=
    contDiff_fst.prodMk (contDiff_snd.add hσ)
  refine isConcordance_iff_fderiv.2
    ⟨hΨ.comp hsm, fun t u => by simp only [hper], ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨min ε₀ ε, lt_min hε₀ hε, fun t u hu => ?_⟩
    rw [hbot t u (hu.trans_le (min_le_left _ _))]
    simp only [h0 _ u (hu.le.trans (min_le_right _ _)), add_zero]
  · refine ⟨min ε₁ ε, lt_min hε₁ hε, fun t u hu => ?_⟩
    rw [htop t u (by linarith [min_le_left ε₁ ε])]
    simp only [h1 _ u (by linarith [min_le_right ε₁ ε]), add_zero]
  · intro t u hu0 hu1
    obtain ⟨hs0, hs1⟩ := hmem t u hu0 hu1
    have hm := hmono (t, u)
    have e0 : (0 : ℝ) + σ ((F (t, u)).1, 0) = 0 := by rw [h0 _ 0 hε.le, add_zero]
    have e1 : (1 : ℝ) + σ ((F (t, u)).1, 1) = 1 := by rw [h1 _ 1 (by linarith), add_zero]
    have l0 := hm hs0
    have l1 := hm hs1
    simp only [e0, e1, Prod.mk.eta] at l0 l1
    exact ⟨l0, l1⟩
  · intro s t u v h
    have hx : (F (s, u)).1 = (F (t, v)).1 := (Prod.mk.inj h).1
    have hy : (F (s, u)).2 + σ (F (s, u)) = (F (t, v)).2 + σ (F (t, v)) := (Prod.mk.inj h).2
    have hy' : (fun s' => s' + σ ((F (s, u)).1, s')) (F (s, u)).2 =
        (fun s' => s' + σ ((F (s, u)).1, s')) (F (t, v)).2 := by
      simp only [Prod.mk.eta]
      rw [hy, hx, Prod.mk.eta]
    exact hinj s t u v (Prod.ext hx ((hmono (s, u)).injective hy'))
  · intro p
    have hΨd := VerticalShear.hasFDerivAt_vertical (hσd (F p))
    have hFd : HasFDerivAt F (fderiv ℝ F p) p := (hsm.differentiable (by simp) p).hasFDerivAt
    have hcomp := hΨd.comp p hFd
    rw [show (fun p => ((F p).1, (F p).2 + σ (F p))) = (fun z : E × ℝ => (z.1, z.2 + σ z)) ∘ F
      from rfl, hcomp.fderiv]
    have hp := hpos p (F p).2
    rw [Prod.mk.eta] at hp
    have hinjΨ := VerticalShear.injective_fderiv (hσd (F p)) hp.ne'
    rw [hΨd.fderiv] at hinjΨ
    exact hinjΨ.comp (himm p)

/-! ### A concordance with nondegenerate height -/

namespace Annulus

/-- At a point near which the annulus is a product, a sheared height has no critical point. -/
theorem fderiv_shear_ne_zero {F : ℝ × ℝ → E × ℝ} (hF : Differentiable ℝ F) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) {ℓ : E →L[ℝ] ℝ} {p : ℝ × ℝ} {x : E}
    (hprod : ∀ᶠ u in 𝓝 p.2, F (p.1, u) = (x, u)) (hsmall : |deriv β p.2 * ℓ x| < 1) :
    fderiv ℝ (fun q => (F q).2 + β (F q).2 * ℓ (F q).1) p ≠ 0 := by
  intro h0
  have hβd : Differentiable ℝ β := hβ.differentiable (by simp)
  have hH : Differentiable ℝ fun q : ℝ × ℝ => (F q).2 + β (F q).2 * ℓ (F q).1 :=
    (differentiable_snd.comp hF).add ((hβd.comp (differentiable_snd.comp hF)).mul
      (ℓ.differentiable.comp (differentiable_fst.comp hF)))
  have h1 := VerticalShear.hasDerivAt_vertical (hH (p.1, p.2))
  rw [Prod.mk.eta, h0] at h1
  have h2 : HasDerivAt (fun u => u + β u * ℓ x) (1 + deriv β p.2 * ℓ x) p.2 :=
    (hasDerivAt_id _).add ((hβd p.2).hasDerivAt.mul_const _)
  have h3 : (fun u => (F (p.1, u)).2 + β (F (p.1, u)).2 * ℓ (F (p.1, u)).1) =ᶠ[𝓝 p.2]
      fun u => u + β u * ℓ x := by
    filter_upwards [hprod] with u hu
    rw [hu]
  have h4 := (h1.congr_of_eventuallyEq h3.symm).unique h2
  have h5 := abs_lt.1 hsmall
  simp only [zero_apply] at h4
  linarith [h5.1]

end Annulus

/-- The shear of a concordance by a small linear functional, cut off near the two ends, is a
concordance between the same knots. -/
theorem IsConcordance.comp_shear (hF : IsConcordance K₀ K₁ F) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    {a : ℝ} (ha : 0 < a) (h0 : ∀ s, s ≤ a → β s = 0) (h1 : ∀ s, 1 - a ≤ s → β s = 0) {C R : ℝ}
    (hC : ∀ s, |deriv β s| ≤ C) (hR : ∀ p, ‖(F p).1‖ ≤ R) {ℓ : E →L[ℝ] ℝ}
    (hℓ : ‖ℓ‖ * (C * R) < 1) :
    IsConcordance K₀ K₁ fun p => ((F p).1, (F p).2 + β (F p).2 * ℓ (F p).1) := by
  have hσ : ContDiff ℝ ∞ fun z : E × ℝ => β z.2 * ℓ z.1 :=
    (hβ.comp contDiff_snd).mul (ℓ.contDiff.comp contDiff_fst)
  refine hF.comp_vertical hσ ha (fun x s hs => by simp [h0 s hs]) (fun x s hs => by simp [h1 s hs])
    fun p s => ?_
  rw [VerticalShear.fderiv_shearFun (hβ.differentiable (by simp))]
  linarith [(abs_lt.1 (VerticalShear.abs_deriv_mul_lt_one hC hℓ (hR p) s)).1]

/-- **Nondegenerate height.**  Every concordance between two knots of a finite-dimensional space
can be replaced by one whose height function has only nondegenerate critical points. -/
theorem IsConcordance.exists_nondegenerate_height [FiniteDimensional ℝ E]
    (hF : IsConcordance K₀ K₁ F) :
    ∃ F', IsConcordance K₀ K₁ F' ∧ ∀ p, fderiv ℝ (fun q => (F' q).2) p = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ fun q => (F' q).2) p) := by
  obtain ⟨hsm, hper, ⟨ε₀, hε₀, hbot⟩, ⟨ε₁, hε₁, htop⟩, hmem, hinj, himm⟩ :=
    isConcordance_iff_fderiv.1 hF
  have hFd : Differentiable ℝ F := hsm.differentiable (by simp)
  -- the ends
  obtain ⟨ε, hε, hε', hbot', htop'⟩ : ∃ ε, 0 < ε ∧ ε ≤ 1 / 2 ∧
      (∀ t u, u < ε → F (t, u) = (K₀ 0 t, u)) ∧ ∀ t u, 1 - ε < u → F (t, u) = (K₁ 0 t, u) :=
    ⟨min (min ε₀ ε₁) (1 / 2), lt_min (lt_min hε₀ hε₁) (by norm_num), min_le_right _ _,
      fun t u hu => hbot t u (hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
      fun t u hu => htop t u (by
        have := (min_le_left (min ε₀ ε₁) (1 / 2)).trans (min_le_right ε₀ ε₁)
        linarith)⟩
  obtain ⟨δ, hδ, hbd⟩ := hF.exists_height_bounds hε hε'
  obtain ⟨β, hβ, hβ0, hβ1, hβ2, C, hC⟩ :=
    VerticalShear.exists_cutoff 0 1 (δ := δ / 4) (by positivity)
  simp only [zero_add] at hβ0 hβ2
  obtain ⟨R, hR⟩ := hF.exists_norm_fst_le
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  -- a generic small functional
  let _ : MeasurableSpace (E →L[ℝ] ℝ) := borel _
  have : BorelSpace (E →L[ℝ] ℝ) := ⟨rfl⟩
  have hae : ∀ᵐ ℓ ∂(Measure.addHaar : Measure (E →L[ℝ] ℝ)), ∀ p,
      fderiv ℝ (fun q => (F q).2 + ℓ (F q).1) p = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ fun q => (F q).2 + ℓ (F q).1) p) :=
    (GenericShear.ae_forall_injective_fderiv_shear _ isOpen_univ hsm.contDiffOn).mono
      fun ℓ hℓ p => hℓ p (Set.mem_univ p) (himm p)
  have hη : (0 : ℝ) < 1 / (C * R + 1) := by positivity
  obtain ⟨ℓ, hℓ, hgood⟩ : ∃ ℓ : E →L[ℝ] ℝ, ℓ ∈ Metric.ball (0 : E →L[ℝ] ℝ) (1 / (C * R + 1)) ∧
      ∀ p, fderiv ℝ (fun q => (F q).2 + ℓ (F q).1) p = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ fun q => (F q).2 + ℓ (F q).1) p) := by
    by_contra hcon
    push Not at hcon
    have hnull : (Measure.addHaar : Measure (E →L[ℝ] ℝ))
        (Metric.ball (0 : E →L[ℝ] ℝ) (1 / (C * R + 1))) = 0 :=
      measure_mono_null (fun ℓ hℓ => by
        obtain ⟨p, hp, hni⟩ := hcon ℓ hℓ
        simp only [Set.mem_ofPred_eq, not_forall]
        exact ⟨p, hp, hni⟩) (ae_iff.1 hae)
    exact (Metric.measure_ball_pos _ _ hη).ne' hnull
  have hℓ' : ‖ℓ‖ * (C * R) < 1 := by
    have h1 : ‖ℓ‖ < 1 / (C * R + 1) := by simpa using hℓ
    have h2 : 0 ≤ C * R := mul_nonneg hC0 hR0
    calc ‖ℓ‖ * (C * R) ≤ 1 / (C * R + 1) * (C * R) :=
          mul_le_mul_of_nonneg_right h1.le h2
      _ < 1 := by
          rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
          linarith
  refine ⟨fun p => ((F p).1, (F p).2 + β (F p).2 * ℓ (F p).1),
    hF.comp_shear hβ (by positivity) hβ0 hβ1 hC hR hℓ', fun p hp => ?_⟩
  change fderiv ℝ (fun q => (F q).2 + β (F q).2 * ℓ (F q).1) p = 0 at hp
  change Function.Injective (fderiv ℝ (fderiv ℝ fun q => (F q).2 + β (F q).2 * ℓ (F q).1) p)
  rcases lt_or_ge p.2 ε with h | h
  · -- the lower end
    exfalso
    refine Annulus.fderiv_shear_ne_zero hFd hβ (x := K₀ 0 p.1) ?_ ?_ hp
    · filter_upwards [Iio_mem_nhds h] with u hu using hbot' p.1 u hu
    · refine VerticalShear.abs_deriv_mul_lt_one hC hℓ' ?_ _
      have := hR p
      rwa [show p = (p.1, p.2) from rfl, hbot' p.1 p.2 h] at this
  rcases lt_or_ge (1 - ε) p.2 with h' | h'
  · -- the upper end
    exfalso
    refine Annulus.fderiv_shear_ne_zero hFd hβ (x := K₁ 0 p.1) ?_ ?_ hp
    · filter_upwards [Ioi_mem_nhds h'] with u hu using htop' p.1 u hu
    · refine VerticalShear.abs_deriv_mul_lt_one hC hℓ' ?_ _
      have := hR p
      rwa [show p = (p.1, p.2) from rfl, htop' p.1 p.2 h'] at this
  · -- the middle, where the cutoff is one
    obtain ⟨hb1, hb2⟩ := hbd p.1 p.2 h h'
    have hc : Continuous fun q => (F q).2 := (contDiff_snd.comp hsm).continuous
    have hev : (fun q => (F q).2 + β (F q).2 * ℓ (F q).1) =ᶠ[𝓝 p]
        fun q => (F q).2 + ℓ (F q).1 := by
      have hnb : Set.Ioo (δ / 2) (1 - δ / 2) ∈ 𝓝 (F p).2 :=
        Ioo_mem_nhds (by rw [show p = (p.1, p.2) from rfl]; linarith)
          (by rw [show p = (p.1, p.2) from rfl]; linarith)
      filter_upwards [hc.continuousAt.eventually hnb] with q hq
      rw [hβ2 _ (by linarith [hq.1]) (by linarith [hq.2]), one_mul]
    rw [hev.fderiv_eq] at hp
    rw [hev.fderiv.fderiv_eq]
    exact hgood p hp

/-! ### The critical points of a nondegenerate height -/

namespace Annulus

/-- A nondegenerate critical point of a smooth function on the plane is isolated among the
critical points. -/
theorem eventually_fderiv_ne_zero {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {p : ℝ × ℝ}
    (hnd : Function.Injective (fderiv ℝ (fderiv ℝ h) p)) :
    ∀ᶠ z in 𝓝[≠] p, fderiv ℝ h z ≠ 0 := by
  have hd : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) p) p :=
    ((hh.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith
    (fderiv ℝ (fderiv ℝ h) p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ →L[ℝ] ℝ) (LinearMap.ker_eq_bot.2 hnd)
  exact hd.eventually_ne ⟨K, hK⟩

end Annulus

/-- A concordance whose height has only nondegenerate critical points has finitely many
critical points with first parameter in `[0, 2π)`. -/
theorem IsConcordance.finite_critical (hF : IsConcordance K₀ K₁ F)
    (hnd : ∀ p, fderiv ℝ (fun q => (F q).2) p = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ fun q => (F q).2) p)) :
    {p : ℝ × ℝ | fderiv ℝ (fun q => (F q).2) p = 0 ∧
      p.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi)}.Finite := by
  have hsm := (isConcordance_iff_fderiv.1 hF).1
  have hhs : ContDiff ℝ ∞ fun q => (F q).2 := contDiff_snd.comp hsm
  have hcont : Continuous (fderiv ℝ fun q => (F q).2) := hhs.continuous_fderiv (by simp)
  set S : Set (ℝ × ℝ) := {p | fderiv ℝ (fun q => (F q).2) p = 0} ∩
    Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) 1 with hS
  have hSc : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).inter_left (isClosed_eq hcont continuous_const)
  have hSd : IsDiscrete S := by
    rw [isDiscrete_iff_nhdsNE]
    intro x hx
    rw [Filter.inf_principal_eq_bot]
    filter_upwards [Annulus.eventually_fderiv_ne_zero hhs (hnd x hx.1)] with z hz hzS
    exact hz hzS.1
  refine (hSc.finite hSd).subset ?_
  rintro p ⟨hp, hp1⟩
  obtain ⟨h0, h1⟩ := hF.snd_mem_of_fderiv_eq_zero hp
  exact ⟨hp, ⟨hp1.1, hp1.2.le⟩, h0.le, h1.le⟩

/-- The points of a concordance over the critical points of a nondegenerate height: finitely
many points `y i`, pairwise at distance at least `4r` and at heights between `3r` and `1 - 3r`,
such that every critical point is sent to one of them. -/
theorem IsConcordance.exists_critical_values (hF : IsConcordance K₀ K₁ F)
    (hnd : ∀ p, fderiv ℝ (fun q => (F q).2) p = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ fun q => (F q).2) p)) :
    ∃ (n : ℕ) (y : Fin n → E × ℝ) (r : ℝ), 0 < r ∧
      (∀ i j, i ≠ j → 4 * r ≤ dist (y i) (y j)) ∧
      (∀ i, 3 * r ≤ (y i).2 ∧ (y i).2 ≤ 1 - 3 * r) ∧
      ∀ p, fderiv ℝ (fun q => (F q).2) p = 0 → ∃ i, F p = y i := by
  obtain ⟨-, -, -, -, hmem, hinj, -⟩ := isConcordance_iff_fderiv.1 hF
  obtain ⟨n, f, hf⟩ := (hF.finite_critical hnd).fin_embedding
  have hfcrit : ∀ i, fderiv ℝ (fun q => (F q).2) (f i) = 0 ∧
      (f i).1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := fun i => by
    have h : f i ∈ Set.range f := ⟨i, rfl⟩
    rw [hf] at h
    exact h
  have hyinj : Function.Injective fun i => F (f i) := by
    intro i j hij
    have h1 := hinj (f i).1 (f j).1 (f i).2 (f j).2 hij
    obtain ⟨h2, k, hk⟩ := h1
    have hi := (hfcrit i).2
    have hj := (hfcrit j).2
    have hk0 : k = 0 := by
      by_contra hne
      have h3 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h4 : |(f i).1 - (f j).1| < 2 * Real.pi := by
        rw [abs_lt]
        constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]
      rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at h4
      nlinarith [Real.two_pi_pos]
    rw [hk0] at hk
    have h5 : (f i).1 = (f j).1 := by simpa [sub_eq_zero] using hk
    exact f.injective (Prod.ext h5 h2)
  have hcover : ∀ p, fderiv ℝ (fun q => (F q).2) p = 0 → ∃ i, F p = F (f i) := by
    intro p hp
    obtain ⟨k, hk⟩ := exists_add_deck_mem_Ico p
    have h1 : fderiv ℝ (fun q => (F q).2) (p + deck k) = 0 := by
      rw [hF.isAnnulusHeight.fderiv_add_deck p k]
      exact hp
    have h2 : p + deck k ∈ Set.range f := by
      rw [hf]
      exact ⟨h1, hk⟩
    obtain ⟨i, hi⟩ := h2
    exact ⟨i, by rw [hi, hF.apply_add_deck]⟩
  have hy01 : ∀ i, 0 < (F (f i)).2 ∧ (F (f i)).2 < 1 := fun i => by
    obtain ⟨h0, h1⟩ := hF.snd_mem_of_fderiv_eq_zero (hfcrit i).1
    exact hmem (f i).1 (f i).2 h0 h1
  obtain ⟨r₁, hr₁, hr₁'⟩ := NormalBand.exists_pos_forall_le
    (fun ij : Fin n × Fin n => if ij.1 = ij.2 then 1 else dist (F (f ij.1)) (F (f ij.2)) / 4)
    (fun ij => by
      by_cases h : ij.1 = ij.2
      · simp [h]
      · simp only [h, if_false]
        exact div_pos (dist_pos.2 fun h' => h (hyinj h')) (by norm_num))
  obtain ⟨r₂, hr₂, hr₂'⟩ := NormalBand.exists_pos_forall_le
    (fun i : Fin n => min (F (f i)).2 (1 - (F (f i)).2) / 3)
    (fun i => div_pos (lt_min (hy01 i).1 (by linarith [(hy01 i).2])) (by norm_num))
  refine ⟨n, fun i => F (f i), min r₁ r₂, lt_min hr₁ hr₂, fun i j hij => ?_, fun i => ?_, hcover⟩
  · have h := hr₁' (i, j)
    simp only [hij, if_false] at h
    linarith [min_le_left r₁ r₂]
  · have h := hr₂' i
    have h1 : 3 * r₂ ≤ min (F (f i)).2 (1 - (F (f i)).2) := by linarith
    have h2 := h1.trans (min_le_left _ _)
    have h3 := h1.trans (min_le_right _ _)
    constructor <;> linarith [min_le_right r₁ r₂]

/-! ### Separating the critical values -/

namespace Annulus

/-- A smooth function on a finite-dimensional space that is `1` on the closed ball of radius
`r` about the origin, vanishes outside the ball of radius `2r`, and has bounded derivative. -/
theorem exists_bump {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {r : ℝ} (hr : 0 < r) :
    ∃ b : V → ℝ, ContDiff ℝ ∞ b ∧ (∀ z, ‖z‖ ≤ r → b z = 1) ∧ (∀ z, 2 * r ≤ ‖z‖ → b z = 0) ∧
      ∃ L : ℝ, ∀ z, ‖fderiv ℝ b z‖ ≤ L := by
  let ρ : ContDiffBump (0 : V) := ⟨r, 2 * r, hr, by linarith⟩
  have hρ : ContDiff ℝ ∞ ρ := ρ.contDiff
  refine ⟨ρ, hρ, fun z hz => ρ.one_of_mem_closedBall (by simpa using hz),
    fun z hz => ρ.zero_of_le_dist (by simpa using hz), ?_⟩
  exact (hρ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (ρ.hasCompactSupport.fderiv ℝ)

/-- Bumps of prescribed heights at finitely many points of `E × ℝ`: if the points `y i` are
pairwise at distance at least `4r` and lie at heights between `3r` and `1 - 3r`, then for all
reals `c i` there is a smooth function `σ` that is constantly `c i` on the ball of radius `r`
about `y i`, vanishes below the height `r` and above the height `1 - r`, and whose derivative
is bounded by a fixed multiple of `∑ i, |c i|`. -/
theorem exists_bump_sum [FiniteDimensional ℝ E] {n : ℕ} {y : Fin n → E × ℝ} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ i j, i ≠ j → 4 * r ≤ dist (y i) (y j))
    (hy : ∀ i, 3 * r ≤ (y i).2 ∧ (y i).2 ≤ 1 - 3 * r) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ c : Fin n → ℝ, ∃ σ : E × ℝ → ℝ, ContDiff ℝ ∞ σ ∧
      (∀ x s, s ≤ r → σ (x, s) = 0) ∧ (∀ x s, 1 - r ≤ s → σ (x, s) = 0) ∧
      (∀ z, ‖fderiv ℝ σ z‖ ≤ (∑ i, |c i|) * L) ∧ ∀ i z, ‖z - y i‖ ≤ r → σ z = c i := by
  obtain ⟨b, hb, hb1, hb0, L, hL⟩ := exists_bump (V := E × ℝ) hr
  have hbd : Differentiable ℝ b := hb.differentiable (by simp)
  refine ⟨L, (norm_nonneg _).trans (hL 0), fun c => ⟨fun z => ∑ i, c i * b (z - y i), ?_, ?_, ?_,
    ?_, ?_⟩⟩
  · exact ContDiff.sum fun i _ => contDiff_const.mul (hb.comp (contDiff_id.sub contDiff_const))
  · intro x s hs
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hb0, mul_zero]
    refine le_trans ?_ (norm_snd_le _)
    rw [Prod.snd_sub, Real.norm_eq_abs]
    exact le_trans (by linarith [(hy i).1]) (neg_le_abs _)
  · intro x s hs
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hb0, mul_zero]
    refine le_trans ?_ (norm_snd_le _)
    rw [Prod.snd_sub, Real.norm_eq_abs]
    exact le_trans (by linarith [(hy i).2]) (le_abs_self _)
  · intro z
    have h : HasFDerivAt (fun z => ∑ i, c i * b (z - y i))
        (∑ i, c i • fderiv ℝ b (z - y i)) z := by
      refine HasFDerivAt.fun_sum fun i _ => ?_
      have h1 : HasFDerivAt (fun z => b (z - y i)) (fderiv ℝ b (z - y i)) z := by
        rw [← fderiv_comp_sub]
        exact ((hbd _).comp z (differentiableAt_id.sub_const _)).hasFDerivAt
      exact h1.const_mul (c i)
    rw [h.fderiv, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hL _) (abs_nonneg _)
  · intro i z hz
    show ∑ j, c j * b (z - y j) = c i
    rw [Finset.sum_eq_single i, hb1 _ hz, mul_one]
    · intro j _ hji
      rw [hb0, mul_zero]
      have h1 := hsep j i hji
      have h2 : dist (y j) (y i) ≤ ‖z - y j‖ + ‖z - y i‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, dist_comm z (y j)]
        exact dist_triangle _ _ _
      linarith
    · intro h
      exact absurd (Finset.mem_univ i) h

end Annulus

/-- **Separating the critical values.**  A concordance in a finite-dimensional space whose
height has only nondegenerate critical points can be moved, by small bumps of distinct sizes
near the finitely many critical points, to a concordance between the same knots whose height
is a Morse function with distinct critical values.  Each of its critical points is a critical
point of the old height with the same second derivative. -/
theorem IsConcordance.exists_isMorseHeight_of_nondegenerate [FiniteDimensional ℝ E]
    (hF : IsConcordance K₀ K₁ F)
    (hnd : ∀ p, fderiv ℝ (fun q => (F q).2) p = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ fun q => (F q).2) p)) :
    ∃ F' : ℝ × ℝ → E × ℝ, IsConcordance K₀ K₁ F' ∧ IsMorseHeight (fun p => (F' p).2) ∧
      ∀ p, fderiv ℝ (fun q => (F' q).2) p = 0 → fderiv ℝ (fun q => (F q).2) p = 0 ∧
        fderiv ℝ (fderiv ℝ fun q => (F' q).2) p = fderiv ℝ (fderiv ℝ fun q => (F q).2) p := by
  obtain ⟨n, y, r, hr, hsep, hy, hcover⟩ := hF.exists_critical_values hnd
  obtain ⟨L, hL, hσ⟩ := Annulus.exists_bump_sum hr hsep hy
  have hsm : ContDiff ℝ ∞ F := hF.contDiff
  have hFd : Differentiable ℝ F := hsm.differentiable (by simp)
  have hgs : ContDiff ℝ ∞ fun q => (F q).2 := contDiff_snd.comp hsm
  have hgd : Differentiable ℝ fun q => (F q).2 := hgs.differentiable (by simp)
  -- the part of a fundamental rectangle away from the critical points
  set T : Set (ℝ × ℝ) := (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) 1) ∩
    ⋂ i, {p | r ≤ ‖F p - y i‖} with hT
  have hTc : IsCompact T := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_iInter fun i => isClosed_le continuous_const
      (hsm.continuous.sub continuous_const).norm)
  obtain ⟨M, hM⟩ := hTc.exists_bound_of_continuousOn
    (hsm.continuous_fderiv (by simp)).continuousOn
  obtain ⟨m, hm, hm'⟩ : ∃ m > 0, ∀ p ∈ T, m ≤ ‖fderiv ℝ (fun q => (F q).2) p‖ := by
    refine hTc.exists_forall_le' (hgs.continuous_fderiv (by simp)).norm.continuousOn (a := 0)
      fun p hp => ?_
    rw [norm_pos_iff]
    intro h0
    obtain ⟨i, hi⟩ := hcover p h0
    have h1 : r ≤ ‖F p - y i‖ := Set.mem_iInter.1 hp.2 i
    rw [hi, sub_self, norm_zero] at h1
    linarith
  -- the sizes of the bumps
  set N : ℝ := ∑ i : Fin n, ((i : ℝ) + 1) with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => by positivity
  have hA0 : 0 ≤ N * L := mul_nonneg hN0 hL
  have hM1 : 1 ≤ max M 1 := le_max_right _ _
  have hτ₀ : 0 < min 1 m / (N * L * max M 1 + 1) := by positivity
  obtain ⟨τ, ⟨hτ0, hτ1⟩, hτbad⟩ := (Set.Ioo_infinite hτ₀).exists_notMem_finite
    (Set.finite_range fun ij : Fin n × Fin n => ((y ij.2).2 - (y ij.1).2) / ((ij.1 : ℝ) - ij.2))
  obtain ⟨σ, hσs, hσ0, hσ1, hσL, hσc⟩ := hσ fun i => τ * ((i : ℝ) + 1)
  have hσd : Differentiable ℝ σ := hσs.differentiable (by simp)
  have hσL' : ∀ z, ‖fderiv ℝ σ z‖ ≤ τ * (N * L) := fun z => by
    have h1 : ∑ i : Fin n, |τ * ((i : ℝ) + 1)| = τ * N := by
      rw [hN, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (by positivity)
    have h2 := hσL z
    rw [h1, mul_assoc] at h2
    exact h2
  rw [lt_div_iff₀ (by positivity)] at hτ1
  have hτm : τ * (N * L) * max M 1 < m := by
    have := min_le_right 1 m
    nlinarith
  have hτ1' : τ * (N * L) < 1 := by
    have := min_le_left 1 m
    nlinarith [mul_nonneg hτ0.le hA0]
  -- the new concordance
  have hF' : IsConcordance K₀ K₁ fun p => ((F p).1, (F p).2 + σ (F p)) := by
    refine hF.comp_vertical hσs hr hσ0 hσ1 fun p s => ?_
    have h1 := (fderiv ℝ σ ((F p).1, s)).le_opNorm (0, 1)
    have h2 : ‖((0 : E), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rw [h2, mul_one, Real.norm_eq_abs] at h1
    have h3 := neg_abs_le (fderiv ℝ σ ((F p).1, s) (0, 1))
    linarith [hσL' ((F p).1, s)]
  have hg'd : ∀ p, HasFDerivAt (fun q => (F q).2 + σ (F q))
      (fderiv ℝ (fun q => (F q).2) p + (fderiv ℝ σ (F p)).comp (fderiv ℝ F p)) p := fun p =>
    (hgd p).hasFDerivAt.add ((hσd (F p)).hasFDerivAt.comp p (hFd p).hasFDerivAt)
  -- near a critical value the new height is the old one plus a constant
  have hnear : ∀ p i, ‖F p - y i‖ < r → (fun q => (F q).2 + σ (F q)) =ᶠ[𝓝 p]
      fun q => (F q).2 + τ * ((i : ℝ) + 1) := by
    intro p i hp
    have hopen : IsOpen {q | ‖F q - y i‖ < r} :=
      isOpen_lt (hsm.continuous.sub continuous_const).norm continuous_const
    filter_upwards [hopen.mem_nhds hp] with q hq
    rw [hσc i (F q) (le_of_lt hq)]
  -- no critical point of the new height away from the critical values
  have hfar : ∀ p ∈ T, fderiv ℝ (fun q => (F q).2 + σ (F q)) p ≠ 0 := by
    intro p hp h0
    rw [(hg'd p).fderiv, add_eq_zero_iff_eq_neg] at h0
    have h1 := hm' p hp
    rw [h0, norm_neg] at h1
    have h2 := (fderiv ℝ σ (F p)).opNorm_comp_le (fderiv ℝ F p)
    have h3 : ‖fderiv ℝ σ (F p)‖ * ‖fderiv ℝ F p‖ ≤ τ * (N * L) * max M 1 :=
      mul_le_mul (hσL' _) ((hM p hp).trans (le_max_left _ _)) (norm_nonneg _)
        (mul_nonneg hτ0.le hA0)
    linarith
  -- the critical points of the new height
  have hcrit : ∀ p, fderiv ℝ (fun q => (F q).2 + σ (F q)) p = 0 → ∃ i, F p = y i ∧
      fderiv ℝ (fun q => (F q).2) p = 0 ∧
      fderiv ℝ (fderiv ℝ fun q => (F q).2 + σ (F q)) p =
        fderiv ℝ (fderiv ℝ fun q => (F q).2) p := by
    intro p hp
    obtain ⟨hp0, hp1⟩ := hF'.snd_mem_of_fderiv_eq_zero hp
    obtain ⟨k, hk⟩ := exists_add_deck_mem_Ico p
    have hpk : fderiv ℝ (fun q => (F q).2 + σ (F q)) (p + deck k) = 0 := by
      rw [hF'.isAnnulusHeight.fderiv_add_deck p k]
      exact hp
    have hnotT : p + deck k ∉ T := fun h => hfar _ h hpk
    have hex : ∃ i, ‖F p - y i‖ < r := by
      by_contra hne
      push Not at hne
      refine hnotT ⟨⟨⟨hk.1, hk.2.le⟩, ?_⟩, Set.mem_iInter.2 fun i => ?_⟩
      · simpa [deck_snd] using And.intro hp0.le hp1.le
      · rw [Set.mem_ofPred_eq, hF.apply_add_deck]
        exact hne i
    obtain ⟨i, hi⟩ := hex
    have hev := hnear p i hi
    have hpg : fderiv ℝ (fun q => (F q).2) p = 0 := by
      rw [hev.fderiv_eq, fderiv_add_const] at hp
      exact hp
    obtain ⟨j, hj⟩ := hcover p hpg
    have hji : j = i := by
      by_contra hne
      have h1 := hsep j i hne
      rw [← hj, dist_eq_norm] at h1
      linarith
    refine ⟨i, hji ▸ hj, hpg, ?_⟩
    rw [hev.fderiv.fderiv_eq]
    congr 1
    funext q
    exact fderiv_add_const _
  refine ⟨_, hF', ⟨fun p hp => ?_, fun p q hp hq hpq => ?_⟩,
    fun p hp => (hcrit p hp).elim fun _ h => h.2⟩
  · obtain ⟨i, -, hpg, h2⟩ := hcrit p hp
    have h3 := hnd p hpg
    rw [← h2] at h3
    exact h3
  · obtain ⟨i, hi, -, -⟩ := hcrit p hp
    obtain ⟨j, hj, -, -⟩ := hcrit q hq
    have hval : (y i).2 + τ * ((i : ℝ) + 1) = (y j).2 + τ * ((j : ℝ) + 1) := by
      have h1 : (F p).2 + σ (F p) = (F q).2 + σ (F q) := hpq
      rw [hi, hj, hσc i (y i) (by simpa using hr.le), hσc j (y j) (by simpa using hr.le)] at h1
      exact h1
    have hij : i = j := by
      by_contra hne
      have h1 : ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) ≠ 0 := by
        rw [sub_ne_zero]
        exact fun h => hne (Fin.ext (by exact_mod_cast h))
      refine hτbad ⟨(i, j), ?_⟩
      show ((y j).2 - (y i).2) / (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) = τ
      rw [div_eq_iff h1]
      linarith
    refine hF.exists_eq_add_deck ?_
    rw [hj, hi, hij]

/-! ### Concordant knots -/

/-- Concordant knots of a finite-dimensional space are joined by a concordance whose height
function has only nondegenerate critical points. -/
theorem Concordant.exists_nondegenerate [FiniteDimensional ℝ E] (h : Concordant K₀ K₁) :
    ∃ F : ℝ × ℝ → E × ℝ, IsConcordance K₀ K₁ F ∧ ∀ p, fderiv ℝ (fun q => (F q).2) p = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ fun q => (F q).2) p) := by
  obtain ⟨F, hF⟩ := h
  exact hF.exists_nondegenerate_height

/-- Concordant knots of a finite-dimensional space are joined by a concordance whose height is
a Morse function with distinct critical values. -/
theorem Concordant.exists_isMorseHeight [FiniteDimensional ℝ E] (h : Concordant K₀ K₁) :
    ∃ F : ℝ × ℝ → E × ℝ, IsConcordance K₀ K₁ F ∧ IsMorseHeight fun p => (F p).2 := by
  obtain ⟨F, hF, hnd⟩ := h.exists_nondegenerate
  obtain ⟨F', hF', hM, -⟩ := hF.exists_isMorseHeight_of_nondegenerate hnd
  exact ⟨F', hF', hM⟩

end Knot
