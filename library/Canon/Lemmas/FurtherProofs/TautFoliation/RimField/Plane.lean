/-
A plane field with a source, a sink and a saddle, vertical off a disc.
-/
import Canon.Lemmas.Analysis.FlowOrbit
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The plane model of a flow near a disc

In the half plane of the squared radius `s ≥ 0` and the height `t` consider the field with
components `2 k t s` and `(1 - k) M + k (s + t² - 1) / 2`, where `k` is a cut-off in `s + t²`, one
up to `1 + ε` and zero from `1 + 2 ε` on.  It has a source at `(0, 1)`, a sink at `(0, -1)` and a
saddle at `(1, 0)`, and is vertical where `k` vanishes.  Here is what becomes of an orbit: it
leaves upwards or tends to one of the three zeros.

## Main results

* `RimField.escape`: an orbit above level one in the upper half leaves upwards;
* `RimField.tendsto_sink`: an orbit below level one in the lower half tends to the sink;
* `RimField.fate`: every orbit leaves upwards or tends to a zero.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace FurtherProofs.TautFoliation.RimField

/-- A smooth function which is one up to `1 + ε` and zero from `1 + 2 ε` on. -/
def cut (ε u : ℝ) : ℝ := Real.smoothTransition ((1 + 2 * ε - u) / ε)

/-- The speed upwards at level `u`. -/
def lift (ε M u : ℝ) : ℝ := (1 - cut ε u) * M + cut ε u * ((u - 1) / 2)

/-- The level of a point of the half plane: the square of its distance from the origin. -/
def level (p : ℝ × ℝ) : ℝ := p.1 + p.2 ^ 2

/-- The field on the half plane. -/
def planeField (ε M : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * cut ε (level p) * p.2 * p.1, lift ε M (level p))

variable {ε M u : ℝ}

theorem cut_nonneg (ε u : ℝ) : 0 ≤ cut ε u := Real.smoothTransition.nonneg _

theorem cut_le_one (ε u : ℝ) : cut ε u ≤ 1 := Real.smoothTransition.le_one _

theorem cut_eq_one (hε : 0 < ε) (hu : u ≤ 1 + ε) : cut ε u = 1 :=
  Real.smoothTransition.one_of_one_le <| (one_le_div hε).2 (by linarith)

theorem cut_eq_zero (hε : 0 < ε) (hu : 1 + 2 * ε ≤ u) : cut ε u = 0 :=
  Real.smoothTransition.zero_of_nonpos <| div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le

theorem contDiff_cut (ε : ℝ) : ContDiff ℝ ∞ (cut ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε)

theorem contDiff_lift (ε M : ℝ) : ContDiff ℝ ∞ (lift ε M) :=
  ((contDiff_const.sub (contDiff_cut ε)).mul contDiff_const).add
    ((contDiff_cut ε).mul ((contDiff_id.sub contDiff_const).div_const 2))

theorem contDiff_level : ContDiff ℝ ∞ level := contDiff_fst.add (contDiff_snd.pow 2)

theorem contDiff_planeField (ε M : ℝ) : ContDiff ℝ ∞ (planeField ε M) :=
  (((contDiff_const.mul ((contDiff_cut ε).comp contDiff_level)).mul contDiff_snd).mul
    contDiff_fst).prodMk ((contDiff_lift ε M).comp contDiff_level)

theorem lift_eq (hε : 0 < ε) (hu : u ≤ 1 + ε) : lift ε M u = (u - 1) / 2 := by
  simp [lift, cut_eq_one hε hu]

theorem lift_eq_of_le (hε : 0 < ε) (hu : 1 + 2 * ε ≤ u) : lift ε M u = M := by
  simp [lift, cut_eq_zero hε hu]

theorem min_le_lift {a : ℝ} (hau : a ≤ u) : min M ((a - 1) / 2) ≤ lift ε M u := by
  have h0 := cut_nonneg ε u
  have h1 := cut_le_one ε u
  calc min M ((a - 1) / 2) = (1 - cut ε u) * min M ((a - 1) / 2)
        + cut ε u * min M ((a - 1) / 2) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))
        (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (by linarith)) h0)

theorem lift_pos (hM : 0 < M) (hu : 1 < u) : 0 < lift ε M u :=
  (lt_min hM (by linarith)).trans_le (min_le_lift le_rfl)

theorem lift_nonneg (hM : 0 < M) (hu : 1 ≤ u) : 0 ≤ lift ε M u :=
  (le_min hM.le (by linarith)).trans (min_le_lift le_rfl)

theorem lift_neg (hε : 0 < ε) (hu : u < 1) : lift ε M u < 0 := by
  rw [lift_eq hε (by linarith)]
  linarith

/-- A function with non-negative derivative between two times does not decrease. -/
theorem le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ τ, HasDerivAt f (f' τ) τ) (h : ∀ τ ∈ Ioo a b, 0 ≤ f' τ) : f a ≤ f b := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun τ _ => (hf τ).continuousAt.continuousWithinAt)
    (fun τ _ => (hf τ).differentiableAt.differentiableWithinAt) (fun τ hτ => ?_)
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  rw [interior_Icc] at hτ
  exact (hf τ).deriv ▸ h τ hτ

/-- A closed condition on times that lasts for a while whenever it holds, holds for ever. -/
theorem forall_ge_of_closed {S : Set ℝ} {a : ℝ} (hS : IsClosed S) (ha : a ∈ S)
    (h : ∀ τ ∈ S, a ≤ τ → ∃ δ > τ, Ioo τ δ ⊆ S) {τ : ℝ} (hτ : a ≤ τ) : τ ∈ S :=
  (hS.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin ha
    (fun x ⟨hx, hax, _⟩ => by
      obtain ⟨δ, hδ, hsub⟩ := h x hx hax
      exact mem_of_superset (Ioo_mem_nhdsGT hδ) hsub) ⟨hτ, le_rfl⟩

/-- A function that does not decrease from some time on and is bounded above converges. -/
theorem exists_tendsto_of_nonneg {f f' : ℝ → ℝ} {a C : ℝ} (hf : ∀ τ, HasDerivAt f (f' τ) τ)
    (h : ∀ τ, a ≤ τ → 0 ≤ f' τ) (hC : ∀ τ, a ≤ τ → f τ ≤ C) : ∃ L, Tendsto f atTop (𝓝 L) := by
  have hm : Monotone fun τ => f (max a τ) := fun σ τ hστ =>
    le_of_hasDerivAt_nonneg (max_le_max_left a hστ) hf fun x hx =>
      h x ((le_max_left a σ).trans hx.1.le)
  refine ⟨_, (tendsto_atTop_ciSup hm ⟨C, ?_⟩).congr' ?_⟩
  · rintro _ ⟨τ, rfl⟩
    exact hC _ (le_max_left a τ)
  · filter_upwards [eventually_ge_atTop a] with τ hτ
    rw [max_eq_right hτ]

/-- A function that does not increase from some time on and is bounded below converges. -/
theorem exists_tendsto_of_nonpos {f f' : ℝ → ℝ} {a C : ℝ} (hf : ∀ τ, HasDerivAt f (f' τ) τ)
    (h : ∀ τ, a ≤ τ → f' τ ≤ 0) (hC : ∀ τ, a ≤ τ → C ≤ f τ) : ∃ L, Tendsto f atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := exists_tendsto_of_nonneg (fun τ => (hf τ).neg)
    (fun τ hτ => neg_nonneg.2 (h τ hτ)) fun τ hτ => neg_le_neg (hC τ hτ)
  exact ⟨-L, by simpa using hL.neg⟩

/-- The derivative of a function that converges cannot have a positive limit. -/
theorem nonpos_of_tendsto {f f' : ℝ → ℝ} {L L' : ℝ} (hf : ∀ τ, HasDerivAt f (f' τ) τ)
    (h : Tendsto f atTop (𝓝 L)) (h' : Tendsto f' atTop (𝓝 L')) : L' ≤ 0 := by
  by_contra! hL
  obtain ⟨a, ha⟩ := (h'.eventually (lt_mem_nhds (half_lt_self hL))).exists_forall_of_atTop
  refine not_tendsto_nhds_of_tendsto_atTop ?_ L h
  refine tendsto_atTop_mono' _ ?_ ((tendsto_id.const_mul_atTop (half_pos hL)).atTop_add
    (tendsto_const_nhds (x := f a - L' / 2 * a)))
  filter_upwards [eventually_ge_atTop a] with τ hτ
  have := le_of_hasDerivAt_nonneg hτ (fun σ => (hf σ).sub ((hasDerivAt_id σ).const_mul (L' / 2)))
    fun σ hσ => by simpa using (ha σ hσ.1.le).le
  simp only [Pi.sub_apply, id] at this ⊢
  linarith

theorem eq_zero_of_tendsto {f f' : ℝ → ℝ} {L L' : ℝ} (hf : ∀ τ, HasDerivAt f (f' τ) τ)
    (h : Tendsto f atTop (𝓝 L)) (h' : Tendsto f' atTop (𝓝 L')) : L' = 0 :=
  (nonpos_of_tendsto hf h h').antisymm <| neg_nonpos.1 <|
    nonpos_of_tendsto (fun τ => (hf τ).neg) h.neg h'.neg

/-- The field vanishes at three points of the half plane only. -/
theorem eq_of_planeField_eq_zero (hε : 0 < ε) (hM : 0 < M) {p : ℝ × ℝ}
    (h : planeField ε M p = 0) : p = (0, 1) ∨ p = (0, -1) ∨ p = (1, 0) := by
  have h2 : lift ε M (level p) = 0 := congrArg Prod.snd h
  have hl : level p = 1 := by
    rcases lt_trichotomy (level p) 1 with h1 | h1 | h1
    · exact absurd h2 (lift_neg hε h1).ne
    · exact h1
    · exact absurd h2 (lift_pos hM h1).ne'
  have h1 : 2 * cut ε (level p) * p.2 * p.1 = 0 := congrArg Prod.fst h
  rw [hl, cut_eq_one hε (by linarith)] at h1
  have hl' : p.1 + p.2 ^ 2 = 1 := hl
  rcases mul_eq_zero.1 h1 with h3 | h3
  · have h4 : p.2 = 0 := by linarith
    rw [h4] at hl'
    exact .inr (.inr (Prod.ext (by simpa using hl') h4))
  · rw [h3] at hl'
    rcases mul_self_eq_one_iff.1 (show p.2 * p.2 = 1 by linarith [sq p.2]) with h4 | h4
    exacts [.inl (Prod.ext h3 h4), .inr (.inl (Prod.ext h3 h4))]

section Orbit

variable {γ : ℝ → ℝ × ℝ} (hγ : ∀ τ, HasDerivAt γ (planeField ε M (γ τ)) τ)
include hγ

theorem hasDerivAt_fst (τ : ℝ) :
    HasDerivAt (fun σ => (γ σ).1) (2 * cut ε (level (γ τ)) * (γ τ).2 * (γ τ).1) τ :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := γ τ)).comp_hasDerivAt τ (hγ τ)

theorem hasDerivAt_snd (τ : ℝ) : HasDerivAt (fun σ => (γ σ).2) (lift ε M (level (γ τ))) τ :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := γ τ)).comp_hasDerivAt τ (hγ τ)

theorem hasDerivAt_level (τ : ℝ) : HasDerivAt (fun σ => level (γ σ))
    (2 * (γ τ).2 * (cut ε (level (γ τ)) * (γ τ).1 + lift ε M (level (γ τ)))) τ := by
  refine ((hasDerivAt_fst hγ τ).add ((hasDerivAt_snd hγ τ).pow 2)).congr_deriv ?_
  push_cast
  ring

theorem continuous_orbit : Continuous γ :=
  continuous_iff_continuousAt.2 fun τ => (hγ τ).continuousAt

theorem continuous_level : Continuous fun τ => level (γ τ) :=
  contDiff_level.continuous.comp (continuous_orbit hγ)

/-- Turned upside down and run backwards an orbit is an orbit. -/
theorem hasDerivAt_reverse (τ : ℝ) : HasDerivAt (fun σ => ((γ (-σ)).1, -(γ (-σ)).2))
    (planeField ε M ((γ (-τ)).1, -(γ (-τ)).2)) τ := by
  have h1 := (hasDerivAt_fst hγ (-τ)).scomp τ (hasDerivAt_neg τ)
  have h2 := ((hasDerivAt_snd hγ (-τ)).scomp τ (hasDerivAt_neg τ)).neg
  refine (h1.prodMk h2).congr_deriv ?_
  simp [planeField, level]

/-- An orbit above level one in the upper half rises for ever, at a positive speed. -/
theorem escape (hM : 0 < M) (h0 : ∀ τ, 0 ≤ (γ τ).1) {a : ℝ} (ha : 0 ≤ (γ a).2)
    (hu : 1 < level (γ a)) {τ : ℝ} (hτ : a ≤ τ) :
    level (γ a) ≤ level (γ τ) ∧ (γ a).2 + min M ((level (γ a) - 1) / 2) * (τ - a) ≤ (γ τ).2 := by
  have hS : ∀ σ, a ≤ σ → σ ∈ {σ | 0 ≤ (γ σ).2 ∧ level (γ a) ≤ level (γ σ)} := fun σ hσ => by
    refine forall_ge_of_closed
      ((isClosed_le continuous_const (continuous_snd.comp (continuous_orbit hγ))).inter
        (isClosed_le continuous_const (continuous_level hγ))) ⟨ha, le_refl (level (γ a))⟩
      (fun x hx _ => ?_) hσ
    obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := x)).1 <| nhdsWithin_le_nhds <|
      (continuous_level hγ).continuousAt.eventually (lt_mem_nhds (hu.trans_le hx.2))
    have ht : ∀ y ∈ Ioo x δ, 0 ≤ (γ y).2 := fun y hy =>
      hx.1.trans <| le_of_hasDerivAt_nonneg hy.1.le (hasDerivAt_snd hγ) fun z hz =>
        (lift_pos hM (hsub ⟨hz.1, hz.2.trans hy.2⟩)).le
    exact ⟨δ, hδ, fun y hy => ⟨ht y hy, hx.2.trans <| le_of_hasDerivAt_nonneg hy.1.le
      (hasDerivAt_level hγ) fun z hz => mul_nonneg
        (mul_nonneg two_pos.le (ht z ⟨hz.1, hz.2.trans hy.2⟩))
        (add_nonneg (mul_nonneg (cut_nonneg _ _) (h0 z))
          (lift_pos hM (hsub ⟨hz.1, hz.2.trans hy.2⟩)).le)⟩⟩
  refine ⟨(hS τ hτ).2, ?_⟩
  have h := le_of_hasDerivAt_nonneg hτ (f := fun σ => (γ σ).2 - min M ((level (γ a) - 1) / 2) * σ)
    (fun σ => (hasDerivAt_snd hγ σ).sub ((hasDerivAt_id σ).const_mul _)) fun σ hσ => by
      simpa using min_le_lift (hS σ hσ.1.le).2
  linarith

/-- An orbit below level one in the lower half stays there. -/
theorem stay (hε : 0 < ε) (h0 : ∀ τ, 0 ≤ (γ τ).1) {a : ℝ} (ha : (γ a).2 ≤ 0)
    (hu : level (γ a) < 1) {τ : ℝ} (hτ : a ≤ τ) : (γ τ).2 ≤ 0 ∧ level (γ τ) < 1 := by
  have hc : Continuous fun σ => (γ σ).2 := continuous_snd.comp (continuous_orbit hγ)
  set I : ℝ → ℝ := fun σ => ∫ x in a..σ, (γ x).2
  have hI : ∀ σ, HasDerivAt I (γ σ).2 σ := fun σ =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  set g : ℝ → ℝ := fun σ => (1 - level (γ σ)) * Real.exp (-I σ)
  have hg : ∀ σ, HasDerivAt g ((-(2 * (γ σ).2 * (cut ε (level (γ σ)) * (γ σ).1 +
      lift ε M (level (γ σ)))) - (1 - level (γ σ)) * (γ σ).2) * Real.exp (-I σ)) σ := fun σ =>
    (((hasDerivAt_const σ (1 : ℝ)).sub (hasDerivAt_level hγ σ)).mul (hI σ).neg.exp).congr_deriv
      (by simp only [Pi.sub_apply, Pi.neg_apply]; ring)
  have hga : 0 < g a := mul_pos (by linarith) (Real.exp_pos _)
  have hgl : ∀ σ, 0 < g σ → level (γ σ) < 1 := fun σ h => by
    have := pos_of_mul_pos_left h (Real.exp_pos (-I σ)).le
    linarith
  have hS : τ ∈ {σ | (γ σ).2 ≤ 0 ∧ g a ≤ g σ} := by
    refine forall_ge_of_closed ((isClosed_le hc continuous_const).inter
      (isClosed_le continuous_const (continuous_iff_continuousAt.2 fun σ => (hg σ).continuousAt)))
      ⟨ha, le_refl (g a)⟩ (fun x hx _ => ?_) hτ
    obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := x)).1 <| nhdsWithin_le_nhds <|
      (continuous_level hγ).continuousAt.eventually (gt_mem_nhds (hgl x (hga.trans_le hx.2)))
    have ht : ∀ y ∈ Ioo x δ, (γ y).2 ≤ 0 := fun y hy => by
      have := le_of_hasDerivAt_nonneg hy.1.le (fun σ => (hasDerivAt_snd hγ σ).neg) fun z hz =>
        neg_nonneg.2 (lift_neg (M := M) hε (hsub ⟨hz.1, hz.2.trans hy.2⟩)).le
      exact (neg_le_neg_iff.1 this).trans hx.1
    refine ⟨δ, hδ, fun y hy => ⟨ht y hy, hx.2.trans <| le_of_hasDerivAt_nonneg hy.1.le hg
      fun z hz => ?_⟩⟩
    have hz' : level (γ z) < 1 := hsub ⟨hz.1, hz.2.trans hy.2⟩
    have h2 := mul_nonneg_of_nonpos_of_nonpos (ht z ⟨hz.1, hz.2.trans hy.2⟩)
      (neg_nonpos.2 (h0 z))
    rw [lift_eq hε (by linarith), cut_eq_one hε (by linarith)]
    exact mul_nonneg (by linarith) (Real.exp_pos (-I z)).le
  exact ⟨hS.1, hgl τ (hga.trans_le hS.2)⟩

/-- The limit of an orbit is a zero of the field. -/
theorem planeField_eq_zero_of_tendsto {p : ℝ × ℝ} (h : Tendsto γ atTop (𝓝 p)) :
    planeField ε M p = 0 := by
  have h' : Tendsto (fun τ => planeField ε M (γ τ)) atTop (𝓝 (planeField ε M p)) :=
    ((contDiff_planeField ε M).continuous.tendsto p).comp h
  exact Prod.ext
    (eq_zero_of_tendsto (hasDerivAt_fst hγ) ((continuous_fst.tendsto p).comp h)
      ((continuous_fst.tendsto _).comp h'))
    (eq_zero_of_tendsto (hasDerivAt_snd hγ) ((continuous_snd.tendsto p).comp h)
      ((continuous_snd.tendsto _).comp h'))

/-- An orbit through a zero of the field is constant. -/
theorem eq_of_field_eq_zero {a : ℝ} (h : planeField ε M (γ a) = 0) (τ : ℝ) : γ τ = γ a :=
  congrFun (FlowOrbit.eq_of_hasDerivAt ((contDiff_planeField ε M).of_le (by simp)) hγ
    (g := fun _ => γ a) (fun σ => by simpa [h] using hasDerivAt_const σ (γ a)) (c := a) rfl) τ

/-- An orbit below level one in the lower half tends to the sink. -/
theorem tendsto_sink (hε : 0 < ε) (hM : 0 < M) (h0 : ∀ τ, 0 ≤ (γ τ).1) {a : ℝ}
    (ha : (γ a).2 ≤ 0) (hu : level (γ a) < 1) : Tendsto γ atTop (𝓝 (0, -1)) := by
  have hs := fun τ hτ => stay hγ hε h0 ha hu (τ := τ) hτ
  have h2 : ∀ τ, a ≤ τ → 2 * cut ε (level (γ τ)) * (γ τ).2 * (γ τ).1 ≤ 0 := fun τ hτ =>
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg two_pos.le (cut_nonneg _ _)) (hs τ hτ).1) (h0 τ)
  obtain ⟨S, hS⟩ := exists_tendsto_of_nonpos (hasDerivAt_fst hγ) h2 fun τ _ => h0 τ
  obtain ⟨T, hT⟩ := exists_tendsto_of_nonpos (hasDerivAt_snd hγ) (C := -1)
    (fun τ hτ => (lift_neg hε (hs τ hτ).2).le) fun τ hτ => by
      have h3 : (γ τ).1 + (γ τ).2 ^ 2 < 1 := (hs τ hτ).2
      nlinarith [h0 τ]
  have h := hS.prodMk_nhds hT
  have hT0 : T ≤ 0 := le_of_tendsto hT <| (eventually_ge_atTop a).mono fun τ hτ => (hs τ hτ).1
  have hS1 : S < 1 := by
    have h3 : (γ a).1 + (γ a).2 ^ 2 < 1 := hu
    refine (le_of_tendsto hS ?_).trans_lt (show (γ a).1 < 1 by nlinarith [sq_nonneg (γ a).2])
    filter_upwards [eventually_ge_atTop a] with τ hτ
    exact neg_le_neg_iff.1 <| le_of_hasDerivAt_nonneg (f := fun σ => -(γ σ).1) hτ
      (fun σ => (hasDerivAt_fst hγ σ).neg) fun σ hσ => neg_nonneg.2 (h2 σ hσ.1.le)
  rcases eq_of_planeField_eq_zero hε hM (planeField_eq_zero_of_tendsto hγ h) with h3 | h3 | h3
  · simp only [Prod.mk.injEq] at h3
    linarith
  · exact h3 ▸ h
  · simp only [Prod.mk.injEq] at h3
    linarith

/-- **The fate of an orbit**: it comes above level one in the upper half, and then rises for
ever, or it tends to a zero of the field. -/
theorem fate (hε : 0 < ε) (hM : 0 < M) (h0 : ∀ τ, 0 ≤ (γ τ).1) (a : ℝ) :
    (∃ σ, a ≤ σ ∧ 0 ≤ (γ σ).2 ∧ 1 < level (γ σ)) ∨
      ∃ p : ℝ × ℝ, (p = (0, 1) ∨ p = (0, -1) ∨ p = (1, 0)) ∧ Tendsto γ atTop (𝓝 p) := by
  by_cases h1 : ∃ σ, a ≤ σ ∧ 0 ≤ (γ σ).2 ∧ 1 < level (γ σ)
  · exact .inl h1
  refine .inr ?_
  by_cases h2 : ∃ σ, a ≤ σ ∧ (γ σ).2 ≤ 0 ∧ level (γ σ) < 1
  · obtain ⟨σ, -, hσ, hu⟩ := h2
    exact ⟨_, .inr (.inl rfl), tendsto_sink hγ hε hM h0 hσ hu⟩
  push Not at h1 h2
  suffices h : ∃ p : ℝ × ℝ, Tendsto γ atTop (𝓝 p) by
    obtain ⟨p, hp⟩ := h
    exact ⟨p, eq_of_planeField_eq_zero hε hM (planeField_eq_zero_of_tendsto hγ hp), hp⟩
  have hc : Continuous fun σ => (γ σ).2 := continuous_snd.comp (continuous_orbit hγ)
  by_cases h3 : ∃ σ, a ≤ σ ∧ (γ σ).2 = 0
  · obtain ⟨σ, hσ, h4⟩ := h3
    have h5 : level (γ σ) = 1 := (h1 σ hσ h4.ge).antisymm (h2 σ hσ h4.le)
    refine ⟨γ σ, tendsto_const_nhds.congr fun τ => (eq_of_field_eq_zero hγ ?_ τ).symm⟩
    simp [planeField, h4, h5, lift_eq hε (show (1 : ℝ) ≤ 1 + ε by linarith)]
  push Not at h3
  have hsign : (∀ τ, a ≤ τ → 0 < (γ τ).2) ∨ ∀ τ, a ≤ τ → (γ τ).2 < 0 := by
    rcases (h3 a le_rfl).lt_or_gt with h4 | h4
    · refine .inr fun τ hτ => ?_
      by_contra! h5
      obtain ⟨σ, hσ, h6⟩ := intermediate_value_Icc hτ hc.continuousOn ⟨h4.le, h5⟩
      exact h3 σ hσ.1 h6
    · refine .inl fun τ hτ => ?_
      by_contra! h5
      obtain ⟨σ, hσ, h6⟩ := intermediate_value_Icc' hτ hc.continuousOn ⟨h5, h4.le⟩
      exact h3 σ hσ.1 h6
  rcases hsign with hs | hs
  · obtain ⟨S, hS⟩ := exists_tendsto_of_nonneg (hasDerivAt_fst hγ) (a := a) (C := 1)
      (fun τ hτ => mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (cut_nonneg _ _)) (hs τ hτ).le)
        (h0 τ)) fun τ hτ => by
          have : (γ τ).1 + (γ τ).2 ^ 2 ≤ 1 := h1 τ hτ (hs τ hτ).le
          nlinarith [sq_nonneg (γ τ).2]
    obtain ⟨T, hT⟩ := exists_tendsto_of_nonpos (hasDerivAt_snd hγ) (a := a) (C := 0)
      (fun τ hτ => by
        rw [lift_eq hε (by linarith [h1 τ hτ (hs τ hτ).le])]
        linarith [h1 τ hτ (hs τ hτ).le]) fun τ hτ => (hs τ hτ).le
    exact ⟨_, hS.prodMk_nhds hT⟩
  · obtain ⟨S, hS⟩ := exists_tendsto_of_nonpos (hasDerivAt_fst hγ) (a := a) (C := 0)
      (fun τ hτ => mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg two_pos.le (cut_nonneg _ _)) (hs τ hτ).le) (h0 τ)) fun τ _ => h0 τ
    obtain ⟨T, hT⟩ := exists_tendsto_of_nonneg (hasDerivAt_snd hγ) (a := a) (C := 0)
      (fun τ hτ => lift_nonneg hM (h2 τ hτ (hs τ hτ).le)) fun τ hτ => (hs τ hτ).le
    exact ⟨_, hS.prodMk_nhds hT⟩

end Orbit

end FurtherProofs.TautFoliation.RimField

end
