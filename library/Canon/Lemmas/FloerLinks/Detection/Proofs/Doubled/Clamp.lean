/-
A piece with height and suture function made constant away from the edge and the sutures.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Flow
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.Isotopy
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.Cuts

/-!
# A piece with clamped height and suture function

A profile is the identity near zero, increasing up to a bound and constant beyond.  Composed with
it the height and a multiple of the suture function cut out the same piece with the same sutures,
and along the segment to them the cuts of small width of a sheet are followed by an isotopy that
stays inside the open piece off the sheet.

## Main definitions

* `FloerLinks.Detection.IsClamp`, `FloerLinks.Detection.clampedAt`

## Main results

* `FloerLinks.Detection.exists_isClamp`
* `FloerLinks.Detection.exists_carriesSide_clamped`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection

/-- The identity up to `a / 2`, increasing up to `a` and constant beyond. -/
structure IsClamp (σ : ℝ → ℝ) (a : ℝ) : Prop where
  pos : 0 < a
  contDiff : ContDiff ℝ ∞ σ
  eq_self : ∀ t, |t| ≤ a / 2 → σ t = t
  deriv_pos : ∀ t, |t| < a → 0 < deriv σ t
  deriv_zero : ∀ t, a ≤ |t| → deriv σ t = 0
  bound : ∀ t, |σ t| ≤ a

/-- There is a clamp to every bound. -/
theorem exists_isClamp {a : ℝ} (ha : 0 < a) : ∃ σ, IsClamp σ a := by
  obtain ⟨ψ, hψ, hmono, hle, hid, hflat, hpos, hb, hb'⟩ :=
    exists_collarProfile (b := -a) (c := -(a / 2)) (by linarith)
  have hd : ∀ t, HasDerivAt (fun t => ψ t - ψ (-t) - t) (deriv ψ t + deriv ψ (-t) - 1) t :=
    fun t => by
    have h := (hψ.differentiable (by simp) t).hasDerivAt
    have h' := (hψ.differentiable (by simp) (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
    exact ((h.sub h').sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hone : ∀ t, -(a / 2) < t → deriv ψ t = 1 := fun t ht => by
    rw [Filter.EventuallyEq.deriv_eq (f := id) (eventually_of_mem (Ioi_mem_nhds ht) fun y hy =>
      hid y (le_of_lt hy)), deriv_id]
  refine ⟨fun t => ψ t - ψ (-t) - t, ha, (hψ.sub (hψ.comp contDiff_neg)).sub contDiff_id,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 ht
    show ψ t - ψ (-t) - t = t
    rw [hid t h1, hid (-t) (by linarith)]
    ring
  · obtain ⟨h1, h2⟩ := abs_lt.1 ht
    rw [(hd t).deriv]
    rcases le_total 0 t with h | h
    · rw [hone t (by linarith)]
      linarith [hpos (-t) (by linarith)]
    · rw [hone (-t) (by linarith)]
      linarith [hpos t h1]
  · rw [(hd t).deriv]
    rcases le_abs.1 ht with h | h
    · rw [hone t (by linarith), (hflat (-t) (by linarith)).1]
      ring
    · rw [hone (-t) (by linarith), (hflat t (by linarith)).1]
      ring
  · have key : ∀ s, 0 ≤ s → |ψ s - ψ (-s) - s| ≤ a := fun s hs => by
      rw [hid s (by linarith)]
      have h2 : ψ (-a) ≤ ψ (-s) := by
        rcases le_total (-a) (-s) with h | h
        · exact hmono h
        · exact (hflat (-s) h).2.ge
      have h3 : ψ (-s) ≤ ψ 0 := hmono (by linarith)
      have h4 : ψ 0 = 0 := hid 0 (by linarith)
      rw [abs_le]
      constructor <;> linarith
    rcases le_total 0 t with h | h
    · exact key t h
    · rw [show ψ t - ψ (-t) - t = -(ψ (-t) - ψ (- -t) - -t) by rw [neg_neg]; ring, abs_neg]
      exact key (-t) (by linarith)

namespace IsClamp

variable {σ : ℝ → ℝ} {a : ℝ} (h : IsClamp σ a)
include h

/-- The clamp is monotone. -/
theorem monotone : Monotone σ :=
  monotone_of_deriv_nonneg (h.contDiff.differentiable (by simp)) fun t => by
    rcases lt_or_ge |t| a with ht | ht
    · exact (h.deriv_pos t ht).le
    · exact (h.deriv_zero t ht).ge

/-- From half the bound on the clamp is at least that. -/
theorem half_le {t : ℝ} (ht : a / 2 ≤ t) : a / 2 ≤ σ t :=
  (h.eq_self (a / 2) (by rw [abs_of_pos (half_pos h.pos)])).ge.trans (h.monotone ht)

/-- Below minus half the bound the clamp is at most that. -/
theorem le_neg_half {t : ℝ} (ht : t ≤ -(a / 2)) : σ t ≤ -(a / 2) :=
  (h.monotone ht).trans (h.eq_self _ (by rw [abs_neg, abs_of_pos (half_pos h.pos)])).le

/-- The clamp keeps the sign. -/
theorem sign_iff (t : ℝ) : (0 < σ t ↔ 0 < t) ∧ (σ t = 0 ↔ t = 0) := by
  have ha := h.pos
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have : σ t < 0 := by
      rcases le_total t (-(a / 2)) with h' | h'
      · exact (h.le_neg_half h').trans_lt (by linarith)
      · rwa [h.eq_self t (by rw [abs_of_neg ht]; linarith)]
    exact ⟨iff_of_false this.not_gt ht.not_gt, iff_of_false this.ne ht.ne⟩
  · simp [h.eq_self 0 (by rw [abs_zero]; linarith)]
  · have : 0 < σ t := by
      rcases le_total (a / 2) t with h' | h'
      · linarith [h.half_le h']
      · rwa [h.eq_self t (by rw [abs_of_pos ht]; linarith)]
    exact ⟨iff_of_true this ht, iff_of_false this.ne' ht.ne'⟩

/-- Beyond the bound the size of the clamp is at least half of it. -/
theorem half_le_abs {t : ℝ} (ht : a ≤ |t|) : a / 2 ≤ |σ t| := by
  rcases le_abs.1 ht with h' | h'
  · exact (h.half_le (by linarith [h.pos])).trans (le_abs_self _)
  · exact (le_neg.1 (h.le_neg_half (by linarith [h.pos]))).trans (neg_le_abs _)

/-- At zero the slope is one. -/
theorem deriv_of_zero : deriv σ 0 = 1 := by
  rw [Filter.EventuallyEq.deriv_eq (f := id) (eventually_of_mem
    (Icc_mem_nhds (neg_lt_zero.2 (half_pos h.pos)) (half_pos h.pos)) fun y hy =>
      h.eq_self y (abs_le.2 hy)), deriv_id]

end IsClamp

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The differential of the mixture of a function with a multiple of its clamp. -/
theorem mvfderiv_mixed {σ f : ℝ → ℝ} {g : N → ℝ} {x : N} {c : ℝ} (hσ : HasDerivAt σ c (g x))
    (hf : f = σ) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x) (s k : ℝ)
    (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => (1 - s) * g y + s * (k * f (g y))) x v =
      ((1 - s) + s * (k * c)) * mvfderiv (𝓡 3) g x v := by
  subst hf
  have h := (((hasFDerivAt_id (g x)).const_mul (1 - s)).add
    ((hσ.hasFDerivAt.const_mul k).const_mul s)).hasMFDerivAt.comp x hg.hasMFDerivAt
  refine (DFunLike.congr_fun h.mfderiv v).trans ?_
  show (1 - s) * mvfderiv (𝓡 3) g x v + s * (k * (mvfderiv (𝓡 3) g x v * c)) = _
  ring

variable {σ : ℝ → ℝ} {a : ℝ}

/-- Mixing a number with a multiple of its clamp keeps the sign. -/
theorem IsClamp.mixed_sign (h : IsClamp σ a) {s k : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hk : 0 < k)
    (t : ℝ) :
    (0 < (1 - s) * t + s * (k * σ t) ↔ 0 < t) ∧ ((1 - s) * t + s * (k * σ t) = 0 ↔ t = 0) := by
  obtain ⟨h1, h2⟩ := h.sign_iff t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hσ : σ t < 0 := lt_of_le_of_ne (not_lt.1 (mt h1.1 ht.not_gt)) (mt h2.1 ht.ne)
    have : (1 - s) * t + s * (k * σ t) < 0 := by
      have h3 := mul_neg_of_pos_of_neg hk hσ
      rcases hs.2.eq_or_lt with rfl | hs1
      · simpa using h3
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.2 hs1) ht)
          (mul_nonpos_of_nonneg_of_nonpos hs.1 h3.le)
    exact ⟨iff_of_false this.not_gt ht.not_gt, iff_of_false this.ne ht.ne⟩
  · simp [h2.2 rfl]
  · have : 0 < (1 - s) * t + s * (k * σ t) := by
      have h3 := mul_pos hk (h1.2 ht)
      rcases hs.2.eq_or_lt with rfl | hs1
      · simpa using h3
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hs1) ht) (mul_nonneg hs.1 h3.le)
    exact ⟨iff_of_true this ht, iff_of_false this.ne' ht.ne'⟩

/-- Where the mixed suture function is at most one, the suture function is at most one and the
mixture has positive slope. -/
theorem IsClamp.mixed_band (h : IsClamp σ a) (ha1 : a ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : |(1 - s) * t + s * (4 / a * σ t)| ≤ 1) :
    |t| ≤ 1 ∧ 0 < (1 - s) + s * (4 / a * deriv σ t) := by
  have ha := h.pos
  have h2 : ∀ {t}, a / 2 ≤ σ t → 2 ≤ 4 / a * σ t := fun {t} hσ => by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith
  have h2' : ∀ {t}, σ t ≤ -(a / 2) → 4 / a * σ t ≤ -2 := fun {t} hσ => by
    rw [div_mul_eq_mul_div, div_le_iff₀ ha]
    linarith
  obtain ⟨hl, hr⟩ := abs_le.1 ht
  have h4 : 0 < 4 / a := div_pos four_pos ha
  refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · by_contra! hlt
    have h3 := mul_le_mul_of_nonneg_left (h2' (h.le_neg_half (t := t) (by linarith))) hs.1
    have h5 := mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.2 hs.2)
    rcases hs.1.eq_or_lt with rfl | h0
    · linarith
    · linarith
  · by_contra! hlt
    have h3 := mul_le_mul_of_nonneg_left (h2 (h.half_le (t := t) (by linarith))) hs.1
    have h5 := mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.2 hs.2)
    rcases hs.1.eq_or_lt with rfl | h0
    · linarith
    · linarith
  · rcases lt_or_ge |t| a with hta | hta
    · rcases hs.2.eq_or_lt with rfl | hs1
      · simpa using mul_pos h4 (h.deriv_pos t hta)
      · exact add_pos_of_pos_of_nonneg (sub_pos.2 hs1)
          (mul_nonneg hs.1 (mul_nonneg h4.le (h.deriv_pos t hta).le))
    · rcases hs.2.eq_or_lt with rfl | hs1
      · rcases le_abs.1 hta with h' | h'
        · linarith [h2 (h.half_le (t := t) (by linarith))]
        · linarith [h2' (h.le_neg_half (t := t) (by linarith))]
      · simpa [h.deriv_zero t hta] using hs1

variable (P : Piece N)

/-- The piece with its height and suture function mixed with their clamps. -/
def clampedAt (h : IsClamp σ a) (ha1 : a ≤ 1) (s : ℝ) : Piece N where
  height x := (1 - Real.smoothTransition s) * P.height x +
    Real.smoothTransition s * (1 * σ (P.height x))
  sign x := (1 - Real.smoothTransition s) * P.sign x +
    Real.smoothTransition s * (4 / a * σ (P.sign x))
  filled := P.filled
  isCompactSide := by
    set S := Real.smoothTransition s
    have hS : S ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    refine ⟨(contMDiff_const.mul P.isCompactSide.contMDiff).add (contMDiff_const.mul
      (contMDiff_const.mul (h.contDiff.contMDiff.comp P.isCompactSide.contMDiff))),
      fun x hx h0 => ?_, ?_⟩
    · have hx' := (h.mixed_sign hS one_pos _).2.1 hx
      refine P.isCompactSide.regular x hx' (ContinuousLinearMap.ext fun v => ?_)
      have e := (mvfderiv_mixed (σ := σ) (h.contDiff.differentiable (by simp) _).hasDerivAt rfl
        ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)) S 1 v).symm.trans
          (DFunLike.congr_fun h0 v)
      rw [hx', h.deriv_of_zero] at e
      refine (mul_eq_zero.1 e).resolve_left ?_
      ring_nf
      exact one_ne_zero
    · refine P.isCompactSide.isCompact.of_isClosed_subset (isClosed_le continuous_const
        ((continuous_const.mul P.continuous_height).add (continuous_const.mul
          (continuous_const.mul (h.contDiff.continuous.comp P.continuous_height))))) fun x hx => ?_
      show (0 : ℝ) ≤ P.height x
      refine not_lt.1 fun hlt => ?_
      rcases (show 0 ≤ (1 - S) * P.height x + S * (1 * σ (P.height x)) from hx).eq_or_lt
        with e | e
      · exact hlt.ne ((h.mixed_sign hS one_pos _).2.1 e.symm)
      · exact hlt.not_gt ((h.mixed_sign hS one_pos _).1.1 e)
  contMDiff_sign := (contMDiff_const.mul P.contMDiff_sign).add (contMDiff_const.mul
    (contMDiff_const.mul (h.contDiff.contMDiff.comp P.contMDiff_sign)))
  transverse x hx hle := by
    set S := Real.smoothTransition s
    have hS : S ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hx' := (h.mixed_sign hS one_pos _).2.1 hx
    obtain ⟨hT, hk⟩ := h.mixed_band ha1 hS hle
    have hdH := (P.isCompactSide.contMDiff x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hdT := (P.contMDiff_sign x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hσd := (h.contDiff.contMDiff (n := ∞)).mdifferentiable (by simp)
    refine (Canon.surjective_mfderiv_pair_iff
      (((mdifferentiableAt_const.mul hdH).add (mdifferentiableAt_const.mul
        (mdifferentiableAt_const.mul ((hσd _).comp x hdH)))))
      (((mdifferentiableAt_const.mul hdT).add (mdifferentiableAt_const.mul
        (mdifferentiableAt_const.mul ((hσd _).comp x hdT)))))).2 fun p q => ?_
    obtain ⟨v, hv₁, hv₂⟩ := (Canon.surjective_mfderiv_pair_iff hdH hdT).1
      (P.transverse x hx' hT) p (q / ((1 - S) + S * (4 / a * deriv σ (P.sign x))))
    refine ⟨v, ?_, ?_⟩
    · refine (mvfderiv_mixed (σ := σ) (h.contDiff.differentiable (by simp) _).hasDerivAt rfl hdH
        S 1 v).trans ?_
      rw [hv₁, hx', h.deriv_of_zero]
      ring
    · refine (mvfderiv_mixed (σ := σ) (h.contDiff.differentiable (by simp) _).hasDerivAt rfl hdT
        S _ v).trans ?_
      rw [hv₂, mul_div_cancel₀ _ hk.ne']
  isConnected := by
    have hS : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have he : {x | 0 ≤ P.height x} = {x | 0 ≤ (1 - Real.smoothTransition s) * P.height x +
        Real.smoothTransition s * (1 * σ (P.height x))} := Set.ext fun x => by
      obtain ⟨h1, h2⟩ := h.mixed_sign hS one_pos (P.height x)
      simp only [mem_ofPred_eq]
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, ← h1, ← h2, eq_comm]
    exact he ▸ P.isConnected
  filled_subset x hx := by
    have hS : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    exact ⟨(h.mixed_sign hS one_pos _).2.2 (P.filled_subset hx).1,
      (h.mixed_sign hS (div_pos four_pos h.pos) _).2.2 (P.filled_subset hx).2⟩
  filled_components x hx := by
    have hS : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have he : {y | P.height y = 0 ∧ P.sign y = 0} = {y | (1 - Real.smoothTransition s) * P.height y
        + Real.smoothTransition s * (1 * σ (P.height y)) = 0 ∧ (1 - Real.smoothTransition s) *
          P.sign y + Real.smoothTransition s * (4 / a * σ (P.sign y)) = 0} :=
      Set.ext fun y => (and_congr (h.mixed_sign hS one_pos _).2
        (h.mixed_sign hS (div_pos four_pos h.pos) _).2).symm
    exact he ▸ P.filled_components x hx

/-- The clamped piece. -/
abbrev clamped (h : IsClamp σ a) (ha1 : a ≤ 1) : Piece N := clampedAt P h ha1 1

/-- The height and the suture function of the clamped piece. -/
theorem clamped_apply (h : IsClamp σ a) (ha1 : a ≤ 1) (x : N) :
    (clamped P h ha1).height x = σ (P.height x) ∧
      (clamped P h ha1).sign x = 4 / a * σ (P.sign x) := by
  simp [clampedAt, Real.smoothTransition.one_of_one_le le_rfl]

/-- The clamped piece has the side of the piece, and at every time. -/
theorem clampedAt_side (h : IsClamp σ a) (ha1 : a ≤ 1) (s : ℝ) (x : N) :
    (0 < (clampedAt P h ha1 s).height x ↔ 0 < P.height x) ∧
      ((clampedAt P h ha1 s).height x = 0 ↔ P.height x = 0) :=
  h.mixed_sign ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ one_pos _

variable {P} {ψ : N → ℂ}

/-- A sheet of the piece is one of the clamped pieces. -/
theorem isSheet_clampedAt (hψ : P.IsSheet ψ) (h : IsClamp σ a) (ha1 : a ≤ 1) (s : ℝ) :
    (clampedAt P h ha1 s).IsSheet ψ := by
  set S := Real.smoothTransition s
  have hS : S ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hside := clampedAt_side P h ha1 s
  have hside' : ∀ x, 0 ≤ (clampedAt P h ha1 s).height x → 0 ≤ P.height x := fun x hx => by
    rcases hx.eq_or_lt with e | e
    · exact ((hside x).2.1 e.symm).ge
    · exact ((hside x).1.1 e).le
  have hmd : ∀ {g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x := fun hg x => (hg x).mdifferentiableAt (by simp)
  have hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (ψ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hψ.contMDiff
  -- on the edge the differentials are positive multiples
  have hdH : ∀ x, (clampedAt P h ha1 s).height x = 0 → ∀ v,
      mvfderiv (𝓡 3) (clampedAt P h ha1 s).height x v = mvfderiv (𝓡 3) P.height x v :=
    fun x hx v => (mvfderiv_mixed (σ := σ) (h.contDiff.differentiable (by simp) _).hasDerivAt rfl
      (hmd P.isCompactSide.contMDiff x) S 1 v).trans <| by
        rw [(hside x).2.1 hx, h.deriv_of_zero]
        ring
  refine ⟨hψ.contMDiff, fun x hx => hψ.norm_eq_one x (hside' x hx),
    fun x hx => hψ.regular x (hside' x hx), fun x hx h1 => ?_, fun x hx hs h1 => ?_,
    hψ.ne_one_of_filled⟩
  · refine (Canon.surjective_mfderiv_pair_iff
      (hmd (clampedAt P h ha1 s).isCompactSide.contMDiff x) (hmd hI x)).2 fun p q => ?_
    obtain ⟨v, h₁, h₂⟩ := (Canon.surjective_mfderiv_pair_iff (hmd P.isCompactSide.contMDiff x)
      (hmd hI x)).1 (hψ.transverse x ((hside x).2.1 hx) h1) p q
    exact ⟨v, (hdH x hx v).trans h₁, h₂⟩
  · have hT : P.sign x = 0 := (h.mixed_sign hS (div_pos four_pos h.pos) _).2.1 hs
    obtain ⟨-, hk⟩ := h.mixed_band ha1 hS (t := P.sign x) (by simp [hT, (h.sign_iff 0).2.2 rfl])
    intro w
    obtain ⟨p, q, r⟩ := (w : ℝ × ℝ × ℝ)
    obtain ⟨v, hv⟩ := hψ.transverse_sutures x ((hside x).2.1 hx) hT h1
      (p, q / ((1 - S) + S * (4 / a * deriv σ (P.sign x))), r)
    have e := (mfderiv_pair_apply (hmd P.isCompactSide.contMDiff x)
      ((hmd P.contMDiff_sign x).prodMk_space (hmd hI x)) v).symm.trans hv
    have e' := (mfderiv_pair_apply (hmd P.contMDiff_sign x) (hmd hI x) v).symm.trans
      (congrArg Prod.snd e)
    refine ⟨v, (mfderiv_pair_apply (hmd (clampedAt P h ha1 s).isCompactSide.contMDiff x)
      ((hmd (clampedAt P h ha1 s).contMDiff_sign x).prodMk_space (hmd hI x)) v).trans
        (Prod.ext ?_ ?_)⟩
    · exact (hdH x hx v).trans (congrArg Prod.fst e :)
    refine (mfderiv_pair_apply (hmd (clampedAt P h ha1 s).contMDiff_sign x) (hmd hI x) v).trans
      (Prod.ext ?_ (congrArg Prod.snd e' :))
    refine (mvfderiv_mixed (σ := σ) (h.contDiff.differentiable (by simp) _).hasDerivAt rfl
      (hmd P.contMDiff_sign x) S _ v).trans ?_
    rw [show mvfderiv (𝓡 3) P.sign x v = q / ((1 - S) + S * (4 / a * deriv σ (P.sign x))) from
      congrArg Prod.fst e']
    exact mul_div_cancel₀ _ hk.ne'

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- **Clamping carries the cuts**: for small widths some diffeomorphism carries the cut of the piece
to that of the clamped piece with the signs, moving each point inside the open piece off the
sheet. -/
theorem exists_carriesSide_clamped (hψ : P.IsSheet ψ) (h : IsClamp σ a) (ha1 : a ≤ 1) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, P.IsAdmissibleWidth ψ ε ∧
      (clamped P h ha1).IsAdmissibleWidth ψ ε ∧ ∃ E : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
        CarriesSide E (P.cutHeight ψ ε) (P.cutSign ψ) ((clamped P h ha1).cutHeight ψ ε)
          ((clamped P h ha1).cutSign ψ) ∧
        ∀ x, 0 ≤ P.cutHeight ψ ε x →
          E x ∈ connectedComponentIn {y | 0 < P.height y ∧ 0 < Piece.cutGauge ψ y} x := by
  have hS : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × N => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  have hfam : ∀ {g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → ∀ k : ℝ,
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N =>
        (1 - Real.smoothTransition p.1) * g p.2 + Real.smoothTransition p.1 * (k * σ (g p.2)) :=
    fun hg k => ((contMDiff_const.sub hS).mul (hg.comp contMDiff_snd)).add
      (hS.mul (contMDiff_const.mul ((h.contDiff.contMDiff.comp hg).comp contMDiff_snd)))
  have hH := hfam P.isCompactSide.contMDiff 1
  have hT := hfam P.contMDiff_sign (4 / a)
  have hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × N => ψ p.2 :=
    hψ.contMDiff.comp contMDiff_snd
  obtain ⟨ε₀, -, hpos, hadm⟩ := Piece.exists_isAdmissibleWidth_family (P := clampedAt P h ha1)
    (Φ := fun _ => ψ) isCompact_Icc isCompact_univ (fun _ _ => subset_univ _) hH hT hΦ
    (I := Icc (0 : ℝ) 1) (fun s _ => isSheet_clampedAt hψ h ha1 s) one_pos
  have h0 : (clampedAt P h ha1 0).height = P.height ∧ (clampedAt P h ha1 0).sign = P.sign := by
    simp [clampedAt, Real.smoothTransition.zero_of_nonpos le_rfl]
  have hc0 : ∀ ε, (clampedAt P h ha1 0).cutHeight ψ ε = P.cutHeight ψ ε ∧
      (clampedAt P h ha1 0).cutSign ψ = P.cutSign ψ := fun ε =>
    ⟨funext fun x => by simp only [Piece.cutHeight, h0.1],
      funext fun x => by simp only [Piece.cutSign, h0.1, h0.2]⟩
  refine ⟨ε₀, hpos, fun ε hε => ⟨⟨hε.1, fun e he => ?_⟩, ?_, ?_⟩⟩
  · have := (hadm 0 (left_mem_Icc.2 zero_le_one)).2 e ⟨he.1, he.2.trans hε.2⟩
    rwa [(hc0 e).1, (hc0 e).2] at this
  · exact (hadm 1 (right_mem_Icc.2 zero_le_one)).mono hε
  have hg : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => Piece.cutGauge ψ p.2 :=
    (Piece.contMDiff_cutGauge hψ.contMDiff).comp contMDiff_snd
  have him : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => (ψ p.2).im :=
    Complex.imCLM.contDiff.contMDiff.comp hΦ
  obtain ⟨e, hec, he0, -, he⟩ := exists_isotopy_of_family
    (H := fun t => (clampedAt P h ha1 t).cutHeight ψ ε)
    (S := fun t => (clampedAt P h ha1 t).cutSign ψ) (L := univ) (W := univ)
    ((hg.mul hH).sub contMDiff_const) ((hg.mul hT).sub (hH.mul him)) isCompact_univ isOpen_univ
    subset_rfl (fun _ _ _ _ => mem_univ _)
    (fun t ht x hx => ((hadm t ht).2 ε hε).1.regular x hx)
    fun t ht x hx hs => ((hadm t ht).2 ε hε).2 x hx hs
  refine ⟨e 1, ?_, fun x hx => ?_⟩
  · have := he 1 (right_mem_Icc.2 zero_le_one)
    rw [(hc0 ε).1, (hc0 ε).2] at this
    exact this
  -- the track of a point of the cut stays inside
  have hin : (fun t => e t x) '' Icc 0 1 ⊆ {y | 0 < P.height y ∧ 0 < Piece.cutGauge ψ y} := by
    rintro _ ⟨t, ht, rfl⟩
    have hnn : 0 ≤ (clampedAt P h ha1 t).cutHeight ψ ε (e t x) := by
      rcases hx.eq_or_lt with q | q
      · exact (((he t ht x).2.1).2 (by rw [(hc0 ε).1, ← q])).ge
      · exact (((he t ht x).1).2 (by rw [(hc0 ε).1]; exact q)).le
    have hprod : 0 < Piece.cutGauge ψ (e t x) * (clampedAt P h ha1 t).height (e t x) :=
      hε.1.trans_le (sub_nonneg.1 hnn)
    have hg0 : 0 < Piece.cutGauge ψ (e t x) :=
      (Complex.normSq_nonneg _).lt_of_ne fun q => by
        rw [Piece.cutGauge, ← q] at hprod
        simp at hprod
    exact ⟨((clampedAt_side P h ha1 t _).1).1 (pos_of_mul_pos_right hprod hg0.le), hg0⟩
  exact (isPreconnected_Icc.image _ (hec.comp
    (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
      ⟨0, left_mem_Icc.2 zero_le_one, he0 x⟩ hin ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩

end FloerLinks.Detection
