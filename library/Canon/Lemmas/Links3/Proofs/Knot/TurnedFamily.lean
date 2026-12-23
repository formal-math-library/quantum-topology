/-
Moving links some of whose components are turned round.
-/
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Events

/-!
# Turning round components of a moving link

A smooth family of links stays one when some of its components are run backwards, and its cusps,
tangencies and triple points do not depend on the directions of the components.

## Main definitions

* `Published3.Links.TurnedFamily.turned F r`: the moving link `F` with the components singled out by
  `r` turned round.

## Main results

* `Published3.Links.TurnedFamily.isCuspAt_turned`, `isTangencyAt_turned`, `isTripleAt_turned`: the
  three events.
-/

noncomputable section

open Canon
open scoped ContDiff

namespace Published3.Links.TurnedFamily

/-- The sign of a direction: `-1` for a component that is turned round. -/
def turn (b : Bool) : ℝ := if b then -1 else 1

/-- Turning twice changes nothing. -/
theorem turn_mul_self (b : Bool) : turn b * turn b = 1 := by
  cases b <;> simp [turn]

/-- A sign is not zero. -/
theorem turn_ne_zero (b : Bool) : turn b ≠ 0 := left_ne_zero_of_mul_eq_one (turn_mul_self b)

/-- Turning a component keeps the integers. -/
theorem exists_turn_mul_eq (b : Bool) (k : ℤ) : ∃ l : ℤ, turn b * k = l := by
  cases b
  exacts [⟨k, by simp [turn]⟩, ⟨-k, by simp [turn]⟩]

/-- Derivatives of a moving curve run with another speed, with values multiplied by a number. -/
theorem partialDeriv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E}
    (hf : ContDiff ℝ ∞ f) (a c : ℝ) :
    partialParam (fun q => a • f (q.1, c * q.2)) =
        (fun q => (a * c) • partialParam f (q.1, c * q.2)) ∧
      partialTime (fun q => a • f (q.1, c * q.2)) =
        fun q => a • partialTime f (q.1, c * q.2) := by
  have h : ∀ q : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => a • f (q.1, c * q.2))
      (a • (fderiv ℝ f (q.1, c * q.2)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ))) q := fun q =>
    ((hf.differentiable (by simp) _).hasFDerivAt.comp q
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_smul c))).const_smul a
  constructor <;> funext q
  · rw [partialParam, (h q).fderiv, partialParam, mul_smul, ← map_smul (fderiv ℝ f _) c]
    simp
  · rw [partialTime, (h q).fderiv, partialTime]
    simp

variable (F : CurveFamily) (r : Fin F.numComponents → Bool)

/-- A moving link with the components singled out by `r` turned round. -/
def turned : CurveFamily where
  numComponents := F.numComponents
  plane i q := F.plane i (q.1, turn (r i) * q.2)
  height i q := F.height i (q.1, turn (r i) * q.2)
  contDiff_plane i := (F.contDiff_plane i).comp
    (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  contDiff_height i := (F.contDiff_height i).comp
    (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  periodic_plane i τ t := by
    obtain ⟨k, hk⟩ := exists_turn_mul_eq (r i) 1
    rw [Int.cast_one] at hk
    rw [mul_add, hk, F.plane_add_int]
  periodic_height i τ t := by
    obtain ⟨k, hk⟩ := exists_turn_mul_eq (r i) 1
    rw [Int.cast_one] at hk
    rw [mul_add, hk, F.height_add_int]
  injective τ hτ i j s t h h' := by
    obtain ⟨rfl, k, hk⟩ := F.injective τ hτ i j _ _ h h'
    obtain ⟨l, hl⟩ := exists_turn_mul_eq (r i) k
    refine ⟨rfl, l, ?_⟩
    linear_combination (turn (r i)) * hk + (s - t) * turn_mul_self (r i) + hl
  immersed τ hτ i t := by
    have h1 := (partialDeriv_smul (F.contDiff_plane i) 1 (turn (r i))).1
    have h2 := (partialDeriv_smul (F.contDiff_height i) 1 (turn (r i))).1
    simp only [one_smul, one_mul] at h1 h2
    rw [h1, h2]
    exact (F.immersed τ hτ i _).imp (smul_ne_zero (turn_ne_zero _)) (smul_ne_zero (turn_ne_zero _))

/-- The parameter of the turned link at the point with a given parameter. -/
def turnParam (p : Fin F.numComponents × ℝ) : Fin F.numComponents × ℝ := (p.1, turn (r p.1) * p.2)

variable {F r}

/-- Turning twice leads back to the parameter. -/
theorem turnParam_turnParam (p : Fin F.numComponents × ℝ) :
    turnParam F r (turnParam F r p) = p :=
  Prod.ext rfl (by simp only [turnParam]; rw [← mul_assoc, turn_mul_self, one_mul])

/-- Parameters of one point are parameters of one point of the turned link. -/
theorem sameParam_turnParam {p q : Fin F.numComponents × ℝ} (h : SameParam p q) :
    SameParam (turnParam F r p) (turnParam F r q) := by
  obtain ⟨i, s⟩ := p
  obtain ⟨j, t⟩ := q
  obtain ⟨rfl : i = j, k, hk⟩ := h
  obtain ⟨l, hl⟩ := exists_turn_mul_eq (r i) k
  exact ⟨rfl, l, by simp only [turnParam] at hk ⊢; rw [hk, mul_add, hl]⟩

/-- Parameters of one point of the turned link, in terms of the link. -/
theorem sameParam_turnParam_left {p q : Fin F.numComponents × ℝ}
    (h : SameParam p (turnParam F r q)) : SameParam (turnParam F r p) q := by
  have := sameParam_turnParam (r := r) h
  rwa [turnParam_turnParam] at this

/-- Parameters of one point of the turned link are parameters of one point of the link. -/
theorem sameParam_of_turnParam {p q : Fin F.numComponents × ℝ}
    (h : SameParam (turnParam F r p) (turnParam F r q)) : SameParam p q := by
  have := sameParam_turnParam_left h
  rwa [turnParam_turnParam] at this

/-- The velocity of the projection of the turned link. -/
theorem partialParam_turned (i : Fin F.numComponents) :
    partialParam ((turned F r).plane i) =
      fun q => turn (r i) • partialParam (F.plane i) (q.1, turn (r i) * q.2) := by
  have h := (partialDeriv_smul (F.contDiff_plane i) 1 (turn (r i))).1
  simp only [one_smul, one_mul] at h
  exact h

/-- The speed of the projection of the turned link in the time. -/
theorem partialTime_turned (i : Fin F.numComponents) :
    partialTime ((turned F r).plane i) =
      fun q => partialTime (F.plane i) (q.1, turn (r i) * q.2) := by
  have h := (partialDeriv_smul (F.contDiff_plane i) 1 (turn (r i))).2
  simp only [one_smul] at h
  exact h

/-- The acceleration of the projection is not changed by turning. -/
theorem partialParam_partialParam_turned (i : Fin F.numComponents) :
    partialParam (partialParam ((turned F r).plane i)) =
      fun q => partialParam (partialParam (F.plane i)) (q.1, turn (r i) * q.2) := by
  rw [partialParam_turned, (partialDeriv_smul (contDiff_partialParam (F.contDiff_plane i)) _ _).1,
    turn_mul_self]
  simp only [one_smul]

/-- The meetings of the turned link are those of the link. -/
theorem isMeeting_turned_iff {τ : ℝ} {p q : Fin F.numComponents × ℝ} :
    (turned F r).IsMeeting τ p q ↔ F.IsMeeting τ (turnParam F r p) (turnParam F r q) := by
  exact and_congr Iff.rfl (not_congr ⟨sameParam_turnParam, sameParam_of_turnParam⟩)

/-- The determinants of two velocities of the turned link. -/
theorem cross_turned (τ : ℝ) (p q : Fin F.numComponents × ℝ) :
    (turned F r).cross τ p q =
      turn (r p.1) * turn (r q.1) * F.cross τ (turnParam F r p) (turnParam F r q) := by
  simp only [CurveFamily.cross]
  rw [partialParam_turned, partialParam_turned]
  simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, turnParam]
  ring

/-- Turning components round creates no triple point. -/
theorem hasNoTriple_turned {τ : ℝ} (h : F.HasNoTriple τ) : (turned F r).HasNoTriple τ :=
  fun _ _ _ hq hs =>
    sameParam_of_turnParam (h _ _ _ (isMeeting_turned_iff.1 hq) (isMeeting_turned_iff.1 hs))

/-- The double points stay transversal. -/
theorem cross_turned_ne_zero {τ : ℝ} (h : ∀ p q, F.IsMeeting τ p q → F.cross τ p q ≠ 0)
    (p q : Fin F.numComponents × ℝ) (hpq : (turned F r).IsMeeting τ p q) :
    (turned F r).cross τ p q ≠ 0 := by
  rw [cross_turned]
  exact mul_ne_zero (mul_ne_zero (turn_ne_zero _) (turn_ne_zero _))
    (h _ _ (isMeeting_turned_iff.1 hpq))

/-- A cusp stays one when components are turned round. -/
theorem isCuspAt_turned {τ : ℝ} {x : Fin F.numComponents × ℝ} (h : F.IsCuspAt τ x) :
    (turned F r).IsCuspAt τ (turnParam F r x) where
  eq_zero := by
    rw [partialParam_turned]
    simp only [turnParam, ← mul_assoc, turn_mul_self, one_mul, h.eq_zero, smul_zero]
  sameParam p hp := sameParam_turnParam_left (h.sameParam (turnParam F r p)
    ((smul_eq_zero.1 ((congrFun (partialParam_turned (F := F) p.1) (τ, p.2)).symm.trans
      hp)).resolve_left (turn_ne_zero _)))
  third_ne := by
    have h1 := partialDeriv_smul (contDiff_partialParam (contDiff_partialParam
      (F.contDiff_plane x.1))) 1 (turn (r x.1))
    simp only [one_smul, one_mul] at h1
    rw [partialParam_partialParam_turned, turnParam, h1.1]
    simp only [← mul_assoc, turn_mul_self, one_mul]
    have h2 := mul_ne_zero (turn_ne_zero (r x.1)) h.third_ne
    simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2 ⊢
    convert h2 using 1
    ring
  speed_ne := by
    rw [partialParam_partialParam_turned, partialParam_turned, turnParam,
      (partialDeriv_smul (contDiff_partialParam (F.contDiff_plane x.1)) _ _).2]
    simp only [← mul_assoc, turn_mul_self, one_mul]
    have h2 := mul_ne_zero (turn_ne_zero (r x.1)) h.speed_ne
    simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2 ⊢
    convert h2 using 1
    ring
  not_isMeeting q hq :=
    h.not_isMeeting _ (turnParam_turnParam (r := r) x ▸ isMeeting_turned_iff.1 hq)
  cross_ne := cross_turned_ne_zero h.cross_ne
  noTriple := hasNoTriple_turned h.noTriple

/-- A tangency stays one when components are turned round. -/
theorem isTangencyAt_turned {τ : ℝ} {x y : Fin F.numComponents × ℝ} (h : F.IsTangencyAt τ x y) :
    (turned F r).IsTangencyAt τ (turnParam F r x) (turnParam F r y) where
  immersed i t := (congrFun (partialParam_turned (F := F) i) (τ, t)).trans_ne
    (smul_ne_zero (turn_ne_zero _) (h.immersed _ _))
  isMeeting := isMeeting_turned_iff.2 (by
    rw [turnParam_turnParam, turnParam_turnParam]
    exact h.isMeeting)
  cross_eq_zero := by
    rw [cross_turned, turnParam_turnParam, turnParam_turnParam, h.cross_eq_zero, mul_zero]
  sameParam p q hpq h0 := (h.sameParam _ _ (isMeeting_turned_iff.1 hpq)
    ((mul_eq_zero.1 ((cross_turned (F := F) τ p q).symm.trans h0)).resolve_left
      (mul_ne_zero (turn_ne_zero _) (turn_ne_zero _)))).imp
    (And.imp sameParam_turnParam_left sameParam_turnParam_left)
    (And.imp sameParam_turnParam_left sameParam_turnParam_left)
  curvature_ne c := by
    rw [partialParam_partialParam_turned, partialParam_partialParam_turned, partialParam_turned,
      partialParam_turned]
    simp only [turnParam, ← mul_assoc, turn_mul_self, one_mul]
    intro hc
    have h1 := h.curvature_ne (turn (r x.1) * c * turn (r y.1)) (by
      rw [mul_smul, mul_smul, ← hc, smul_smul, turn_mul_self, one_smul])
    have h2 := mul_ne_zero (turn_ne_zero (r y.1)) h1
    rw [show (turn (r x.1) * c * turn (r y.1)) ^ 2 = c ^ 2 by
      linear_combination c ^ 2 * turn (r y.1) ^ 2 * turn_mul_self (r x.1) +
        c ^ 2 * turn_mul_self (r y.1)] at h2
    simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2 ⊢
    convert h2 using 1
    ring
  speed_ne := by
    rw [partialParam_turned, partialTime_turned, partialTime_turned]
    simp only [turnParam, ← mul_assoc, turn_mul_self, one_mul]
    have h2 := mul_ne_zero (turn_ne_zero (r y.1)) h.speed_ne
    simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2 ⊢
    convert h2 using 1
    ring
  noTriple := hasNoTriple_turned h.noTriple

/-- A triple point stays one when components are turned round. -/
theorem isTripleAt_turned {τ : ℝ} {x y z : Fin F.numComponents × ℝ} (h : F.IsTripleAt τ x y z) :
    (turned F r).IsTripleAt τ (turnParam F r x) (turnParam F r y) (turnParam F r z) where
  immersed i t := (congrFun (partialParam_turned (F := F) i) (τ, t)).trans_ne
    (smul_ne_zero (turn_ne_zero _) (h.immersed _ _))
  cross_ne := cross_turned_ne_zero h.cross_ne
  isMeeting_top_middle := isMeeting_turned_iff.2 (by
    rw [turnParam_turnParam, turnParam_turnParam]
    exact h.isMeeting_top_middle)
  isMeeting_top_bottom := isMeeting_turned_iff.2 (by
    rw [turnParam_turnParam, turnParam_turnParam]
    exact h.isMeeting_top_bottom)
  isMeeting_middle_bottom := isMeeting_turned_iff.2 (by
    rw [turnParam_turnParam, turnParam_turnParam]
    exact h.isMeeting_middle_bottom)
  middle_lt_top := by
    simpa only [turned, turnParam, ← mul_assoc, turn_mul_self, one_mul] using h.middle_lt_top
  bottom_lt_middle := by
    simpa only [turned, turnParam, ← mul_assoc, turn_mul_self, one_mul] using h.bottom_lt_middle
  sameParam p q s hq hs hne :=
    (h.sameParam _ _ _ (isMeeting_turned_iff.1 hq) (isMeeting_turned_iff.1 hs) fun h' =>
      hne (sameParam_of_turnParam h')).imp sameParam_turnParam_left
      (Or.imp sameParam_turnParam_left sameParam_turnParam_left)
  sameParam_of_isMeeting q hq :=
    (h.sameParam_of_isMeeting _ (turnParam_turnParam (r := r) x ▸ isMeeting_turned_iff.1 hq)).imp
      sameParam_turnParam_left sameParam_turnParam_left
  speed_ne := by
    simp only [partialParam_turned, partialTime_turned]
    simp only [turnParam, ← mul_assoc, turn_mul_self, one_mul, smul_smul]
    rintro ⟨α, β, γ, h1, h2⟩
    exact h.speed_ne ⟨_, _, _, h1, h2⟩

end Published3.Links.TurnedFamily
