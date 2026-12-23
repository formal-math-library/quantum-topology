/-
A strip between the two feet of a 1-handle closes up to a loop through the handle.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.GluedBand

/-!
# Loops that run once through a 1-handle

A strip in space that runs from one foot of a 1-handle to the other one closes up to a loop in the
front boundary, which runs once through the handle.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Region.IsHoop R φ c γ f`: the strip `f` runs from one foot of the
  handle `φ` to the other one.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.IsHoop.exists_runsOnce`: the closed band.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The strip `f` runs from the foot `φ false` for `s = 0` to the foot `φ true` for `s = 1`.  Near
the feet it is radial, and otherwise it is off all feet. -/
structure Region.IsHoop (R : Region) (φ : AttachingMap) (c : ℝ) (γ : ℝ → Space)
    (f : ℝ × ℝ → Space) : Prop where
  mem_feet : φ ∈ R.feet
  two_lt : 2 < c
  contDiff : ContDiff ℝ ∞ f
  injective_fderiv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, |t| ≤ 1 → Injective (fderiv ℝ f (s, t))
  injective : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ∀ t t', |t| ≤ 1 → |t'| ≤ 1 →
    f (s, t) = f (s', t') → s = s' ∧ t = t'
  norm_eq : ∀ t, ‖γ t‖ = 1
  start : ∀ s t, |c * s| < 1 → f (s, t) = φ false ((2 : ℝ) ^ (c * s) • γ t)
  finish : ∀ s t, |c * s| < 1 → f (1 - s, t) = φ true ((2 : ℝ) ^ (c * s) • γ t)
  mem_carrier : ∀ s t, -1 < c * s → -1 < c * (1 - s) → f (s, t) ∈ R.carrier
  ne : ∀ s t, 1 ≤ c * s → 1 ≤ c * (1 - s) → ∀ ψ ∈ R.feet, ∀ b, ∀ v ∈ ball (0 : Space) 2,
    f (s, t) ≠ ψ b v

namespace Region.IsHoop

variable {R : Region} {φ : AttachingMap} {c : ℝ} {γ : ℝ → Space} {f : ℝ × ℝ → Space}

/-- The shell lies in the ball of radius `2`. -/
theorem mem_ball_of_mem_shell {v : Space} (hv : v ∈ shell) : v ∈ ball (0 : Space) 2 :=
  mem_ball_zero_iff.2 hv.2

/-- The radial points near the spheres lie in the shell. -/
theorem rpow_smul_mem_shell {v : Space} (hv : ‖v‖ = 1) {x : ℝ} (hx : |x| < 1) :
    (2 : ℝ) ^ x • v ∈ shell := by
  have hx := abs_lt.1 hx
  have h3 : (2 : ℝ) ^ x < 2 := by
    calc (2 : ℝ) ^ x < 2 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hx.2
      _ = 2 := Real.rpow_one 2
  have h4 : 1 / 2 < (2 : ℝ) ^ x := by
    calc (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
      _ < 2 ^ x := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hx.1
  rw [shell, mem_ofPred_eq, norm_smul, hv, mul_one, Real.norm_of_nonneg (by positivity)]
  exact ⟨h4, h3⟩

/-- The inversion turns the rays round. -/
theorem invert_rpow_smul {v : Space} (hv : ‖v‖ = 1) (x : ℝ) :
    invert ((2 : ℝ) ^ x • v) = (2 : ℝ) ^ (-x) • v := by
  rw [invert_smul hv (by positivity), Real.rpow_neg two_pos.le]

variable (h : R.IsHoop φ c γ f)

include h

/-- The points of the hoop that lie in feet. -/
theorem eq_of_apply_eq {s t : ℝ} (hs : -1 < c * s) (hs' : -1 < c * (1 - s)) {ψ : AttachingMap}
    (hψ : ψ ∈ R.feet) {b : Bool} {v : Space} (hv : v ∈ ball (0 : Space) 2)
    (e : f (s, t) = ψ b v) : ψ = φ ∧ |c * if b then 1 - s else s| < 1 ∧
      v = (2 : ℝ) ^ (c * if b then 1 - s else s) • γ t := by
  have key : ∀ (b' : Bool) (x : ℝ), |x| < 1 → f (s, t) = φ b' ((2 : ℝ) ^ x • γ t) →
      ψ = φ ∧ b = b' ∧ v = (2 : ℝ) ^ x • γ t := fun b' x hx e' =>
    R.isFeet.injective ψ hψ φ h.mem_feet b b' v (ball_subset_closedBall hv) _
      (mem_closedBall_of_mem_shell (rpow_smul_mem_shell (h.norm_eq t) hx)) (e.symm.trans e')
  obtain h1 | h1 := lt_or_ge (c * s) 1
  · obtain ⟨rfl, rfl, rfl⟩ := key false _ (abs_lt.2 ⟨hs, h1⟩) (h.start s t (abs_lt.2 ⟨hs, h1⟩))
    simpa using abs_lt.2 ⟨hs, h1⟩
  obtain h2 | h2 := lt_or_ge (c * (1 - s)) 1
  · have h3 := h.finish (1 - s) t (abs_lt.2 ⟨hs', h2⟩)
    rw [sub_sub_cancel] at h3
    obtain ⟨rfl, rfl, rfl⟩ := key true _ (abs_lt.2 ⟨hs', h2⟩) h3
    simpa using abs_lt.2 ⟨hs', h2⟩
  · exact (h.ne s t h1 h2 ψ hψ b v hv e).elim

/-- The hoop lies outside the feet. -/
theorem mem_outside {s : ℝ} (hs : -1 < c * s) (hs' : -1 < c * (1 - s)) (t : ℝ) :
    f (s, t) ∈ R.outside := by
  refine ⟨h.mem_carrier s t hs hs', fun hm => ?_⟩
  simp only [mem_iUnion] at hm
  obtain ⟨ψ, hψ, b, v, hv, e⟩ := hm
  obtain ⟨-, h1, rfl⟩ := h.eq_of_apply_eq hs hs' hψ
    (closedBall_subset_ball (by norm_num) hv) e.symm
  exact (rpow_smul_mem_shell (h.norm_eq t) h1).1.not_ge (mem_closedBall_zero_iff.1 hv)

/-- The identifications of the points of the hoop. -/
theorem rel_iff {p : Space} {s : ℝ} (hs : -1 < c * s) (hs' : -1 < c * (1 - s)) {t : ℝ} :
    R.Rel p (f (s, t)) ↔ p = f (s, t) ∨ |c * s| < 1 ∧ p = f (s + 1, t) ∨
      |c * (1 - s)| < 1 ∧ p = f (s - 1, t) := by
  have e1 : |c * s| < 1 → f (s + 1, t) = φ true (invert ((2 : ℝ) ^ (c * s) • γ t)) := fun h1 => by
    rw [invert_rpow_smul (h.norm_eq t), ← mul_neg, ← h.finish (-s) t (by rwa [mul_neg, abs_neg])]
    congr 2
    ring
  have e2 : |c * (1 - s)| < 1 →
      f (s - 1, t) = φ false (invert ((2 : ℝ) ^ (c * (1 - s)) • γ t)) := fun h1 => by
    rw [invert_rpow_smul (h.norm_eq t), ← mul_neg,
      ← h.start (-(1 - s)) t (by rwa [mul_neg, abs_neg])]
    congr 2
    ring
  constructor
  · rintro (rfl | ⟨ψ, hψ, b, v, hv, rfl, e⟩)
    · exact Or.inl rfl
    obtain ⟨rfl, h1, h2⟩ := h.eq_of_apply_eq hs hs' hψ
      (mem_ball_of_mem_shell (invert_mem_shell hv)) e
    have h3 : v = invert ((2 : ℝ) ^ (c * if !b then 1 - s else s) • γ t) := by
      rw [← h2, invert_invert]
    cases b
    · have h1 : |c * (1 - s)| < 1 := by simpa using h1
      exact Or.inr (Or.inr ⟨h1, by rw [e2 h1, h3]; simp⟩)
    · have h1 : |c * s| < 1 := by simpa using h1
      exact Or.inr (Or.inl ⟨h1, by rw [e1 h1, h3]; simp⟩)
  · rintro (rfl | ⟨h1, rfl⟩ | ⟨h1, rfl⟩)
    · exact Or.inl rfl
    · refine Rel.symm (Or.inr ⟨φ, h.mem_feet, false, _, rpow_smul_mem_shell (h.norm_eq t) h1, ?_,
        e1 h1⟩)
      exact h.start s t h1
    · refine Rel.symm (Or.inr ⟨φ, h.mem_feet, true, _, rpow_smul_mem_shell (h.norm_eq t) h1, ?_,
        e2 h1⟩)
      rw [← h.finish (1 - s) t h1, sub_sub_cancel]

/-- The hoop is embedded also a little beyond its ends. -/
theorem eq_of_eq {s s' t t' : ℝ} (hs : -1 < c * s) (hs' : -1 < c * (1 - s)) (ht : |t| ≤ 1)
    (ks : -1 < c * s') (ks' : -1 < c * (1 - s')) (kt : |t'| ≤ 1) (e : f (s, t) = f (s', t')) :
    s = s' ∧ t = t' := by
  have hc : 0 < c := by linarith [h.two_lt]
  have hmem : ∀ b : Bool, (if b then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by
    cases b <;> simp
  have key : ∀ b : Bool, |c * if b then 1 - s else s| < 1 → s = s' ∧ t = t' := fun b hb => by
    have h1 : ∀ {x u}, |c * x| < 1 →
        f (if b then 1 - x else x, u) = φ b ((2 : ℝ) ^ (c * x) • γ u) := fun hx => by
      cases b
      · exact h.start _ _ hx
      · exact h.finish _ _ hx
    have h2 : ∀ x : ℝ, (if b then 1 - (if b then 1 - x else x) else if b then 1 - x else x) = x :=
      fun x => by cases b <;> simp
    have h3 := h1 (u := t) hb
    rw [h2] at h3
    obtain ⟨-, h4, h5⟩ := h.eq_of_apply_eq ks ks' h.mem_feet
      (mem_ball_of_mem_shell (rpow_smul_mem_shell (h.norm_eq t) hb)) (e.symm.trans h3)
    have h6 : (if b then 1 - s else s) = if b then 1 - s' else s' := by
      have h7 := congrArg norm h5
      rw [norm_smul, norm_smul, h.norm_eq, h.norm_eq, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), mul_one, mul_one] at h7
      exact mul_left_cancel₀ hc.ne' ((Real.rpow_right_inj two_pos (by norm_num)).1 h7)
    refine ⟨by cases b <;> simpa using h6, ?_⟩
    rw [h6] at h5
    have h8 : γ t = γ t' := smul_right_injective _ (by positivity) h5
    have h9 : f (if b then 1 - 0 else 0, t) = f (if b then 1 - 0 else 0, t') := by
      rw [h1 (by simp), h1 (by simp), h8]
    rw [sub_zero] at h9
    exact (h.injective _ (hmem b) _ (hmem b) t t' ht kt h9).2
  obtain h1 | h1 := lt_or_ge (c * s) 1
  · exact key false (abs_lt.2 ⟨hs, h1⟩)
  obtain h2 | h2 := lt_or_ge (c * (1 - s)) 1
  · exact key true (abs_lt.2 ⟨hs', h2⟩)
  have key' : ∀ b : Bool, |c * if b then 1 - s' else s'| < 1 → False := fun b hb => by
    have h3 : f (s', t') = φ b ((2 : ℝ) ^ (c * if b then 1 - s' else s') • γ t') := by
      cases b
      · exact h.start _ _ hb
      · rw [← h.finish _ _ hb]
        simp
    exact h.ne s t h1 h2 φ h.mem_feet b _
      (mem_ball_of_mem_shell (rpow_smul_mem_shell (h.norm_eq t') hb)) (e.trans h3)
  obtain h3 | h3 := lt_or_ge (c * s') 1
  · exact (key' false (abs_lt.2 ⟨ks, h3⟩)).elim
  obtain h4 | h4 := lt_or_ge (c * (1 - s')) 1
  · exact (key' true (abs_lt.2 ⟨ks', h4⟩)).elim
  · exact h.injective s ⟨by nlinarith, by nlinarith⟩ s' ⟨by nlinarith, by nlinarith⟩ t t' ht kt e

/-- The two halves of the hoop, each run through from its foot, fit together. -/
theorem isStripPair : R.IsStripPair c⁻¹ fun b p => f (if b then 1 - p.1 else p.1, p.2) := by
  have hc := h.two_lt
  have hc0 : 0 < c := by linarith
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0.ne'
  have hc1 : c⁻¹ < 1 / 2 := by
    rw [one_div]
    exact inv_strictAnti₀ two_pos hc
  have hmul : ∀ {x}, |x| < c⁻¹ → |c * x| < 1 := fun hx => by
    rw [abs_mul, abs_of_pos hc0, ← hcc]
    exact mul_lt_mul_of_pos_left hx hc0
  have hlt : ∀ {x}, -c⁻¹ < x → -1 < c * x := fun hx => by nlinarith
  refine ⟨by positivity, hc1, fun b => ?_, fun b s hs t ht => ?_, fun b s hs t => ?_,
    fun b s t hs => ?_, fun b s t _ => Or.inl ?_, fun b b' s hs s' hs' t t' ht ht' hr => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => if b then 1 - p.1 else p.1 := by
      cases b
      · exact contDiff_fst
      · exact contDiff_const.sub contDiff_fst
    exact h.contDiff.comp (h1.prodMk contDiff_snd)
  · cases b
    · exact h.injective_fderiv s ⟨hs.1, by linarith [hs.2]⟩ t ht
    · have hA : HasFDerivAt (fun q : ℝ × ℝ => (1 - q.1, q.2))
          ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
          (s, t) := (hasFDerivAt_fst.const_sub _).prodMk hasFDerivAt_snd
      have h1 := HasFDerivAt.comp (g := f) (s, t)
        (h.contDiff.differentiable (by simp) (1 - s, t)).hasFDerivAt hA
      have h2 : (fun p : ℝ × ℝ => f (if true then 1 - p.1 else p.1, p.2)) =
          f ∘ fun q : ℝ × ℝ => (1 - q.1, q.2) := by
        ext p
        simp
      rw [h2, h1.fderiv]
      refine (h.injective_fderiv (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ t ht).comp ?_
      exact fun v w hvw => Prod.ext (neg_injective (congrArg Prod.fst hvw :))
        (congrArg Prod.snd hvw :)
  · cases b
    · exact h.mem_outside (hlt hs.1) (hlt (by linarith [hs.2])) t
    · refine h.mem_outside (hlt (by simp only [if_true]; linarith [hs.2])) ?_ t
      simp only [if_true, sub_sub_cancel]
      exact hlt hs.1
  · have h0 := abs_lt.1 hs
    cases b
    · refine (h.rel_iff (hlt (by simp; linarith)) (hlt (by simp; linarith))).2
        (Or.inr (Or.inr ⟨?_, ?_⟩))
      · simpa [abs_neg] using hmul hs
      · simp
    · refine (h.rel_iff (hlt (by simp; linarith)) (hlt (by simp; linarith))).2
        (Or.inr (Or.inl ⟨?_, ?_⟩))
      · simpa [abs_neg] using hmul hs
      · simp [neg_add_eq_sub]
  · cases b <;> simp
  · have hx : ∀ (b : Bool) {s : ℝ}, s ∈ Icc (0 : ℝ) (1 / 2) →
        (if b then 1 - s else s) ∈ Icc (0 : ℝ) 1 := fun b s hs => by
      cases b
      · exact ⟨hs.1, by simp; linarith [hs.2]⟩
      · exact ⟨by simp; linarith [hs.2], by simp; linarith [hs.1]⟩
    have hx1 := hx b hs
    have hx2 := hx b' hs'
    have h0 : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → -1 < c * x ∧ -1 < c * (1 - x) := fun hx =>
      ⟨hlt (by linarith [hx.1, inv_pos.2 hc0]), hlt (by linarith [hx.2, inv_pos.2 hc0])⟩
    have h1 := h0 hx1
    have key : ((if b then 1 - s else s) = (if b' then 1 - s' else s') ∨
        (if b then 1 - s else s) = (if b' then 1 - s' else s') + 1 ∨
        (if b then 1 - s else s) = (if b' then 1 - s' else s') - 1) ∧ t = t' := by
      obtain e | ⟨h2, e⟩ | ⟨h2, e⟩ := (h.rel_iff (h0 hx2).1 (h0 hx2).2).1 hr
      · exact (h.injective _ hx1 _ hx2 t t' ht ht' e).imp_left Or.inl
      · exact (h.eq_of_eq h1.1 h1.2 ht (by nlinarith [hx2.1]) (by linarith [(abs_lt.1 h2).2]) ht'
          e).imp_left (Or.inr ∘ Or.inl)
      · exact (h.eq_of_eq h1.1 h1.2 ht (by linarith [(abs_lt.1 h2).2]) (by nlinarith [hx2.2]) ht'
          e).imp_left (Or.inr ∘ Or.inr)
    obtain ⟨h2, h3⟩ := hs
    obtain ⟨h4, h5⟩ := hs'
    obtain ⟨e, rfl⟩ := key
    have h6 : s = s' := by
      obtain e | e | e := e <;> cases b <;> cases b' <;> simp at e <;> linarith
    subst h6
    refine ⟨rfl, rfl, ?_⟩
    obtain e | e | e := e <;> cases b <;> cases b' <;> simp at e ⊢ <;>
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith)

/-- **The hoop closes up** to a band that runs once through the handle. -/
theorem exists_runsOnce : ∃ k : ℝ × ℝ → R.Front, IsBandFamily (𝓡 3) (fun _ : Fin 1 => k) ∧
    Handlebody.RunsOnce R φ k ∧ R.trace (bandSet fun _ : Fin 1 => k) =
      f '' {p | -1 < c * p.1 ∧ -1 < c * (1 - p.1) ∧ |p.2| ≤ 1} := by
  have hc := h.two_lt
  have hc0 : 0 < c := by linarith
  let x₀ : R.Front := R.toFront ⟨f (0, 0), h.mem_outside (by simp) (by simp; linarith) 0⟩
  have hmem : ∀ {s}, s ∈ Icc (0 : ℝ) 1 → -1 < c * s ∧ -1 < c * (1 - s) := fun hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hside : ∀ (b : Bool) {r : ℝ} (t : ℝ), 0 ≤ r → c * r < 1 →
      f (if b then 1 - r else r, t) = φ b ((2 : ℝ) ^ (c * r) • γ t) := fun b r t hr hr' => by
    have h1 : |c * r| < 1 := abs_lt.2 ⟨by nlinarith, hr'⟩
    cases b
    · exact h.start r t h1
    · exact h.finish r t h1
  obtain ⟨k, hk, hk1, hk2⟩ := h.isStripPair.exists_runsOnce (x₀ := x₀) h.mem_feet h.two_lt
    h.norm_eq (fun r hr t _ => by
      rw [← h.start r t hr]
      have := abs_lt.1 hr
      exact h.mem_carrier r t this.1 (by linarith))
    (fun b r t hr hr' _ => hside b t hr hr') fun b r t hr hr' _ b' v hv e => by
      have h1 : r ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith, by linarith⟩
      have h2 : (if b then 1 - r else r) ∈ Icc (0 : ℝ) 1 := by
        cases b
        · exact h1
        · exact ⟨by simp; linarith [h1.2], by simp; linarith [h1.1]⟩
      obtain ⟨-, h3, -⟩ := h.eq_of_apply_eq (hmem h2).1 (hmem h2).2 h.mem_feet
        (mem_ball_of_mem_shell hv) e
      have h4 := abs_lt.1 h3
      cases b <;> cases b' <;> simp at h4 <;> nlinarith
  refine ⟨k, hk, hk1, ?_⟩
  rw [hk2, h.isStripPair.bandSet_gluedBand]
  ext p
  constructor
  · rintro ⟨hp, b, r, hr, t, ht, e⟩
    have h1 : (if b then 1 - r else r) ∈ Icc (0 : ℝ) 1 := by
      cases b
      · exact ⟨hr.1, by simp; linarith [hr.2]⟩
      · exact ⟨by simp; linarith [hr.2], by simp; linarith [hr.1]⟩
    have h2 := hmem h1
    rw [← point_of_mem (x₀ := x₀) hp, eq_comm, point_eq_point_iff hp (h.mem_outside h2.1 h2.2 t),
      h.rel_iff h2.1 h2.2] at e
    obtain rfl | ⟨h3, rfl⟩ | ⟨h3, rfl⟩ := e
    · exact ⟨_, ⟨h2.1, h2.2, ht⟩, rfl⟩
    · exact ⟨_, ⟨by nlinarith [h1.1], by linarith [(abs_lt.1 h3).2], ht⟩, rfl⟩
    · exact ⟨_, ⟨by linarith [(abs_lt.1 h3).2], by nlinarith [h1.2], ht⟩, rfl⟩
  · rintro ⟨⟨s, t⟩, ⟨hs, hs', ht⟩, rfl⟩
    have hp := h.mem_outside hs hs' t
    obtain ⟨x, hx, hr⟩ : ∃ x ∈ Icc (0 : ℝ) 1, R.Rel (f (s, t)) (f (x, t)) := by
      obtain h1 | h1 := lt_or_ge s 0
      · refine ⟨s + 1, ⟨by nlinarith, by linarith⟩, Rel.symm ?_⟩
        exact (h.rel_iff hs hs').2 (Or.inr (Or.inl ⟨abs_lt.2 ⟨hs, by nlinarith⟩, rfl⟩))
      obtain h2 | h2 := lt_or_ge 1 s
      · refine ⟨s - 1, ⟨by linarith, by nlinarith⟩, Rel.symm ?_⟩
        exact (h.rel_iff hs hs').2 (Or.inr (Or.inr ⟨abs_lt.2 ⟨hs', by nlinarith⟩, rfl⟩))
      · exact ⟨s, ⟨h1, h2⟩, Or.inl rfl⟩
    have h2 := hmem hx
    rw [mem_trace_iff_point (x₀ := x₀) hp,
      (point_eq_point_iff hp (h.mem_outside h2.1 h2.2 t)).2 hr]
    obtain h3 | h3 := le_total x (1 / 2)
    · exact ⟨false, x, ⟨hx.1, h3⟩, t, ht, by simp⟩
    · exact ⟨true, 1 - x, ⟨by linarith [hx.2], by linarith⟩, t, ht, by simp⟩

end Region.IsHoop

end FurtherNotions.RelativeHandlebody

end
