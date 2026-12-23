/-
The events of an exchange by a sweep.
-/
import Canon.Lemmas.Diagram.TripleOrder
import Canon.Lemmas.Lasagna.CableBraid.Slide.Events
import Canon.Lemmas.Lasagna.CableBraid.Slide.Exchange
import Canon.Lemmas.Lasagna.CableBraid.Slide.Profile

/-!
# Sweeps

A sweep is the family of states with one half width and the turns of a profile.  When the pair is
small, the fixed end avoids the windows of the crossings and the two windows of a crossing of the
component with itself are apart, the projections of the links of a sweep are in general position
except for the birth and the death of the two crossings of the pair, which are nondegenerate
tangencies, and the passages of the moving crossing over or under the parallels through the
windows, which are nondegenerate triple points.

## Main definitions

* `Lasagna.CableBraid.Exchange.Sweep X`, with `state` and `winding`.
* `Lasagna.CableBraid.Exchange.Sweep.IsFine`: the hypotheses.
* `Lasagna.CableBraid.Exchange.Sweep.IsPassage`: the moving crossing meets another parallel.

## Main results

* `Lasagna.CableBraid.Exchange.Sweep.isGeneric`, `isTangencyTime`, `isTripleTime`.
-/

open scoped ContDiff
open Diagram Set

noncomputable section

namespace Lasagna.CableBraid

variable {m : ℕ}

namespace Winding

variable {W : Winding m}

/-- Whole turns may be added to parameters near a crossing. -/
theorem NearMeet.add_turns {η : ℝ} {i j : Fin m} {s t : ℝ} (h : W.NearMeet η i j s t) (a b : ℤ) :
    W.NearMeet η i j (s + a * (2 * Real.pi)) (t + b * (2 * Real.pi)) := by
  obtain ⟨s₀, t₀, hm, hs, ht, hN⟩ := h
  exact ⟨_, _, hm.add_turns a b, by simpa using hs, by simpa using ht, by simpa using hN⟩

theorem NearMeet.symm {η : ℝ} {i j : Fin m} {s t : ℝ} (h : W.NearMeet η i j s t) :
    W.NearMeet η j i t s := by
  obtain ⟨s₀, t₀, hm, hs, ht, hN⟩ := h
  exact ⟨t₀, s₀, hm.symm, ht, hs, hN.symm⟩

end Winding

/-- Whole turns may be added to parameters of points over each other. -/
theorem Parallels.Over.add_turns {W : Winding m} {n : ℕ} {P : Parallels W n} {a b : Fin n}
    {τ υ : ℝ} (h : P.Over a b τ υ) (p q : ℤ) :
    P.Over a b (τ + p * (2 * Real.pi)) (υ + q * (2 * Real.pi)) := by
  obtain ⟨⟨k, hk⟩, hr, hne⟩ := h
  refine ⟨⟨k + W.turns (P.comp a) * p - W.turns (P.comp b) * q, by push_cast; linarith⟩, ?_,
    fun ⟨e, l, hl⟩ => hne ⟨e, l - p + q, by push_cast; linarith⟩⟩
  rwa [(W.periodic_radius _).int_mul p, (W.periodic_radius _).int_mul q,
    (P.periodic_offset a).int_mul p, (P.periodic_offset b).int_mul q]

namespace Exchange

variable {W : Winding m} {n : ℕ}

/-- A half width of the pair and a profile of the turn. -/
structure Sweep (X : Exchange W n) where
  /-- The profile of the turn. -/
  profile : Profile
  /-- The half width. -/
  width : ℝ
  /-- The half width is positive. -/
  width_pos : 0 < width
  /-- The half width is within the room. -/
  width_le : width ≤ X.half

namespace Sweep

variable {X : Exchange W n} (S : X.Sweep)

/-- The states of a sweep. -/
def state (u : ℝ) : X.State where
  width _ := S.width
  turn := S.profile.turn u
  width_pos _ := S.width_pos
  width_le _ := S.width_le
  abs_turn_le := S.profile.abs_turn_le u
  contDiff_width := contDiff_const
  contDiff_turn := ContDiff.comp (g := fun p : ℝ × ℝ => S.profile.turn p.1 p.2)
    (f := fun τ : ℝ => (u, τ)) S.profile.contDiff_turn (contDiff_const.prodMk contDiff_id)
  periodic_width _ := rfl
  periodic_turn := S.profile.periodic_turn u

/-- The winding links of a sweep. -/
def winding (u : ℝ) : Winding n := (S.state u).parallels.winding

theorem turns_winding (u : ℝ) : (S.winding u).turns = (S.winding 0).turns := rfl

theorem contDiff_radius (a : Fin n) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (S.winding p.1).radius a p.2 := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((X.dir a : ℤ) : ℝ) * p.2 :=
    contDiff_const.mul contDiff_snd
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      S.width * S.profile.turn p.1 (((X.dir a : ℤ) : ℝ) * p.2) :=
    contDiff_const.mul (ContDiff.comp (g := fun p : ℝ × ℝ => S.profile.turn p.1 p.2)
      (f := fun p : ℝ × ℝ => (p.1, ((X.dir a : ℤ) : ℝ) * p.2)) S.profile.contDiff_turn
      (contDiff_fst.prodMk hs))
  refine ((W.contDiff_radius _).comp hs).add ?_
  show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
    ((S.state p.1).offset a (((X.dir a : ℤ) : ℝ) * p.2)).re
  by_cases h1 : a = X.fst
  · subst h1
    simp only [State.re_offset_fst]
    exact contDiff_const.add ht
  by_cases h2 : a = X.snd
  · subst h2
    simp only [State.re_offset_snd]
    exact contDiff_const.sub ht
  · simp only [State.offset_of_ne _ h1 h2]
    exact contDiff_const

/-- The radial offsets of a sweep change in time as the turn does. -/
theorem timeRate_winding (u : ℝ) (a : Fin n) (s : ℝ) :
    Winding.timeRate S.winding u a s = if a = X.fst then
        S.width * deriv (fun v => S.profile.turn v ((S.state u).parallels.sign a * s)) u
      else if a = X.snd then
        -(S.width * deriv (fun v => S.profile.turn v ((S.state u).parallels.sign a * s)) u)
      else 0 := by
  set σ := ((X.dir a : ℤ) : ℝ)
  have hd : DifferentiableAt ℝ (fun u => S.profile.turn u (σ * s)) u :=
    (ContDiff.comp (g := fun p : ℝ × ℝ => S.profile.turn p.1 p.2)
      (f := fun u : ℝ => (u, σ * s)) S.profile.contDiff_turn
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) u
  show deriv (fun u => W.radius (X.comp a) (σ * s) + ((S.state u).offset a (σ * s)).re) u = _
  split_ifs with h1 h2
  · subst h1
    simp only [State.re_offset_fst]
    exact ((hd.hasDerivAt.const_mul S.width).const_add X.centre).const_add _ |>.deriv
  · subst h2
    simp only [State.re_offset_snd]
    exact ((hd.hasDerivAt.const_mul S.width).const_sub X.centre).const_add _ |>.deriv
  · simp only [State.offset_of_ne _ h1 h2]
    exact deriv_const _ _

/-- The hypotheses on a sweep. -/
structure IsFine (η σ γ d : ℝ) : Prop where
  /-- Windows. -/
  windows : W.IsWindows η σ γ
  /-- Small states. -/
  isSmall : ∀ u, (S.state u).parallels.IsSmall η σ γ
  /-- The ramp is short. -/
  ramp_lt : S.profile.ramp < 2 * (1 - Real.cos d)
  /-- The fixed end is away from the windows. -/
  fixed_far : ∀ u, |S.profile.level u| ≤ 1 → ∀ j s₀ t₀, W.Meets (X.comp X.fst) j s₀ t₀ →
    ∀ τ, |τ - s₀| ≤ η → Real.cos (τ - S.profile.fixedEnd u) ≤ Real.cos d
  /-- The two windows of a crossing of the component with itself are apart. -/
  branches_far : ∀ s₀ t₀, W.Meets (X.comp X.fst) (X.comp X.fst) s₀ t₀ → ∀ τ υ, |τ - s₀| ≤ η →
    |υ - t₀| ≤ η → Real.cos (υ - τ) ≤ Real.cos d

/-- The moving crossing of the pair lies over or under another parallel. -/
def IsPassage (η u : ℝ) (k : Fin n) (υ : ℝ) : Prop :=
  |S.profile.level u| ≤ 1 ∧ (S.state u).parallels.Over X.fst k (S.profile.movingEnd u) υ ∧
    W.NearMeet η (X.comp X.fst) (X.comp k) (S.profile.movingEnd u) υ

variable {S} {η σ γ d : ℝ}

theorem IsFine.cos_lt_one (h : S.IsFine η σ γ d) : Real.cos d < 1 := by
  linarith [h.ramp_lt, S.profile.ramp_pos]

/-- In the windows of the component only the moving end is a zero. -/
theorem IsFine.eq_movingEnd (h : S.IsFine η σ γ d) {u : ℝ} {j : Fin m} {τ υ : ℝ}
    (hn : W.NearMeet η (X.comp X.fst) j τ υ) (h0 : S.profile.turn u τ = 0) :
    |S.profile.level u| < 1 ∧
      ∃ k : ℤ, τ = S.profile.movingEnd u + k * (2 * Real.pi) := by
  obtain ⟨hl, k, hk | hk⟩ := S.profile.exists_end_of_turn_eq_zero h0
  · obtain ⟨s₀, t₀, hm, hs, -, -⟩ := hn
    have := h.fixed_far u hl j s₀ t₀ hm τ hs.le
    rw [hk, add_sub_cancel_left, Real.cos_int_mul_two_pi] at this
    exact absurd this (not_le.2 h.cos_lt_one)
  refine ⟨hl.lt_of_ne fun e => ?_, k, hk⟩
  obtain ⟨s₀, t₀, hm, hs, -, -⟩ := hn
  have := h.fixed_far u hl j s₀ t₀ hm τ hs.le
  rw [hk, Profile.movingEnd, Profile.fixedEnd] at this
  rcases (abs_eq zero_le_one).1 e with e | e <;> rw [e] at this
  · rw [Real.arccos_one, add_zero, sub_zero, add_sub_cancel_left, Real.cos_int_mul_two_pi] at this
    exact absurd this (not_le.2 h.cos_lt_one)
  · rw [Real.arccos_neg_one, show S.profile.middle u + Real.pi + k * (2 * Real.pi) -
      (S.profile.middle u - Real.pi) = ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_int_mul_two_pi] at this
    exact absurd this (not_le.2 h.cos_lt_one)

/-- Two parallels at one pass over each other are the pair at a zero. -/
theorem pair_of_samePass {u : ℝ} {a b : Fin n} {τ υ : ℝ}
    (ho : (S.state u).parallels.Over a b τ υ) (hs : (S.state u).parallels.SamePass a b τ υ) :
    S.profile.turn u τ = 0 ∧ (a = X.fst ∧ b = X.snd ∨ a = X.snd ∧ b = X.fst) ∧
      ∃ k : ℤ, τ = υ + k * (2 * Real.pi) := by
  obtain ⟨e, hne, he, hk⟩ := ho.of_samePass hs
  exact ⟨((S.state u).eq_of_re_offset_eq e hne he).1, ((S.state u).eq_of_re_offset_eq e hne he).2,
    hk⟩

theorem comp_eq_fst {a : Fin n} (h : a = X.fst ∨ a = X.snd) : X.comp a = X.comp X.fst := by
  rcases h with rfl | rfl
  exacts [rfl, X.comp_snd]

/-- The pair lies over itself where the turn is zero. -/
theorem over_pair {u τ : ℝ} (h0 : S.profile.turn u τ = 0) :
    (S.state u).parallels.Over X.fst X.snd τ τ := by
  refine ⟨⟨0, ?_⟩, ?_, fun h => X.fst_ne_snd h.1⟩
  · show (W.turns (X.comp X.fst) : ℝ) * τ - W.turns (X.comp X.snd) * τ = _
    rw [X.comp_snd]
    simp
  · show W.radius (X.comp X.fst) τ + ((S.state u).offset X.fst τ).re =
      W.radius (X.comp X.snd) τ + ((S.state u).offset X.snd τ).re
    rw [X.comp_snd, State.re_offset_fst, State.re_offset_snd,
      show (S.state u).turn τ = 0 from h0]
    simp

theorem meets_pair {u τ : ℝ} (h0 : S.profile.turn u τ = 0) :
    (S.winding u).Meets X.fst X.snd ((S.state u).parallels.sign X.fst * τ)
      ((S.state u).parallels.sign X.snd * τ) := by
  rw [winding, Parallels.meets_iff, Parallels.sign_mul_sign_mul, Parallels.sign_mul_sign_mul]
  exact over_pair h0

/-- **Between the events a sweep is in general position.** -/
theorem isGeneric (h : S.IsFine η σ γ d) {u : ℝ} (hu : |S.profile.level u| ≠ 1)
    (hp : ∀ k υ, ¬ S.IsPassage η u k υ) : (S.winding u).IsGeneric := by
  refine (Parallels.isGeneric_iff (h.isSmall u) h.windows).2 ((S.state u).isSeparated_iff.2 ?_)
  intro τ h0
  obtain ⟨hl, -⟩ := S.profile.exists_end_of_turn_eq_zero h0
  refine ⟨S.profile.deriv_turn_ne_zero (hl.lt_of_ne hu) h0, fun k υ ho hn => ?_⟩
  obtain ⟨hlt, l, hl'⟩ := h.eq_movingEnd hn h0
  refine hp k υ ⟨hlt.le, ?_, ?_⟩
  · have := ho.add_turns (-l) 0
    simpa [hl'] using this
  · have := hn.add_turns (-l) 0
    simpa [hl'] using this

/-- The partner of the moving crossing keeps still. -/
theorem IsFine.partner (h : S.IsFine η σ γ d) {u : ℝ} (hl : |S.profile.level u| ≤ 1) {υ : ℝ}
    (hn : W.NearMeet η (X.comp X.fst) (X.comp X.fst) (S.profile.movingEnd u) υ) :
    S.profile.turn u υ ≠ 0 ∧ deriv (fun u => S.profile.turn u υ) u = 0 ∧
      deriv (S.profile.turn u) υ = 0 := by
  obtain ⟨s₀, t₀, hm, hs, ht, -⟩ := id hn
  have h1 := h.fixed_far u hl _ t₀ s₀ hm.symm υ ht.le
  have h2 := h.branches_far s₀ t₀ hm _ υ hs.le ht.le
  refine ⟨fun h0 => ?_, S.profile.deriv_turn_eq_zero_of_cos_le h.ramp_lt h1 h2 hl⟩
  obtain ⟨-, k, hk⟩ := h.eq_movingEnd hn.symm h0
  rw [hk, add_sub_cancel_left, Real.cos_int_mul_two_pi] at h2
  exact absurd h2 (not_le.2 h.cos_lt_one)

/-- One parallel passes at a time. -/
theorem sameParam_of_isPassage (h : S.IsFine η σ γ d) {u : ℝ} {k l : Fin n} {υ ξ : ℝ}
    (hk : S.IsPassage η u k υ) (hl : S.IsPassage η u l ξ) : SameParam k l υ ξ := by
  by_contra hne
  have key : ∀ {a : Fin n} {z : ℝ}, S.IsPassage η u a z → (a = X.fst ∨ a = X.snd) →
      S.profile.turn u z ≠ 0 := fun {a z} ha hp => by
    have hn := ha.2.2
    rw [comp_eq_fst hp] at hn
    exact (h.partner ha.1 hn).1
  rcases hk.2.1.symm.triple_cases (h.isSmall u).toIsClose h.windows hl.2.1 hne with
    ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨-, hs⟩ | ⟨ho, hs, -⟩
  · obtain ⟨h0, hp, -⟩ := pair_of_samePass hk.2.1.symm hs
    exact key hk (hp.imp And.left And.left) h0
  · obtain ⟨h0, hp, -⟩ := pair_of_samePass hk.2.1.symm hs
    exact key hk (hp.imp And.left And.left) h0
  · obtain ⟨h0, hp, q, hq⟩ := pair_of_samePass hl.2.1 hs
    refine key hl (hp.symm.imp And.right And.right) ?_
    rw [hq, (S.profile.periodic_turn u).int_mul q] at h0
    exact h0
  · obtain ⟨h0, hp, -⟩ := pair_of_samePass ho hs
    exact key hk (hp.imp And.left And.left) h0

/-- The pair passes as its sign says. -/
theorem height_fst_sub_snd {u τ : ℝ} (h0 : S.profile.turn u τ = 0) :
    (S.winding u).height X.fst ((S.state u).parallels.sign X.fst * τ) -
      (S.winding u).height X.snd ((S.state u).parallels.sign X.snd * τ) =
        2 * X.liftSign * S.width := by
  set P := (S.state u).parallels
  show W.height (X.comp X.fst) (P.sign X.fst * (P.sign X.fst * τ)) +
      ((S.state u).offset X.fst (P.sign X.fst * (P.sign X.fst * τ))).im -
    (W.height (X.comp X.snd) (P.sign X.snd * (P.sign X.snd * τ)) +
      ((S.state u).offset X.snd (P.sign X.snd * (P.sign X.snd * τ))).im) = _
  simp only [P.sign_mul_sign_mul, X.comp_snd, State.offset_fst, State.offset_snd,
    show (S.state u).turn τ = 0 from h0]
  simp [turnPoint, state]
  ring

/-- At a passage the height of the other parallel is above or below both heights of the pair. -/
theorem IsPassage.height_cases (h : S.IsFine η σ γ d) {u : ℝ} {k : Fin n} {υ : ℝ}
    (hk : S.IsPassage η u k υ) :
    let P := (S.state u).parallels
    let z := fun a x => (S.winding u).height a (P.sign a * x)
    let τ := S.profile.movingEnd u
    (z X.fst τ < z k υ ∧ z X.snd τ < z k υ) ∨ (z k υ < z X.fst τ ∧ z k υ < z X.snd τ) := by
  intro P z τ
  obtain ⟨s₀, t₀, hm, hs, ht, -⟩ := hk.2.2
  have hh : ∀ a x, z a x = W.height (X.comp a) x + ((S.state u).offset a x).im := fun a x => by
    show W.height _ (P.sign a * (P.sign a * x)) +
      ((S.state u).offset a (P.sign a * (P.sign a * x))).im = _
    rw [P.sign_mul_sign_mul]
    rfl
  have hi : ∀ a x, |((S.state u).offset a x).im| < σ / 2 := fun a x =>
    (Complex.abs_im_le_norm _).trans_lt ((h.isSmall u).norm_lt_height a x)
  have h1 := abs_lt.1 (hi X.fst τ)
  have h2 := abs_lt.1 (hi X.snd τ)
  have h3 := abs_lt.1 (hi k υ)
  simp only [hh, X.comp_snd]
  rcases h.windows.height _ _ _ _ hm τ υ hs.le ht.le with h4 | h4
  · exact Or.inr ⟨by linarith [h4.1], by linarith [h4.1]⟩
  · exact Or.inl ⟨by linarith [h4.1], by linarith [h4.1]⟩

theorem deriv_radius_winding (u : ℝ) (a : Fin n) (τ : ℝ) :
    deriv ((S.winding u).radius a) ((S.state u).parallels.sign a * τ) =
      (S.state u).parallels.sign a * (deriv (W.radius (X.comp a)) τ +
        if a = X.fst then S.width * deriv (S.profile.turn u) τ
        else if a = X.snd then -(S.width * deriv (S.profile.turn u) τ) else 0) := by
  set P := (S.state u).parallels
  have ht := ((S.state u).contDiff_turn.differentiable (by simp) τ).hasDerivAt
  have hd : HasDerivAt (fun x => W.radius (X.comp a) x + ((S.state u).offset a x).re)
      (deriv (W.radius (X.comp a)) τ + if a = X.fst then S.width * deriv (S.profile.turn u) τ
        else if a = X.snd then -(S.width * deriv (S.profile.turn u) τ) else 0) τ := by
    refine ((W.contDiff_radius _).differentiable (by simp) τ).hasDerivAt.add ?_
    split_ifs with h1 h2
    · subst h1
      simp only [State.re_offset_fst]
      exact (ht.const_mul S.width).const_add X.centre
    · subst h2
      simp only [State.re_offset_snd]
      exact (ht.const_mul S.width).const_sub X.centre
    · simp only [State.offset_of_ne _ h1 h2]
      exact hasDerivAt_const _ _
  rw [← P.sign_mul_sign_mul a τ] at hd
  refine (HasDerivAt.comp (h := fun x => P.sign a * x)
    (h₂ := fun x => W.radius (X.comp a) x + ((S.state u).offset a x).re)
    (P.sign a * τ) hd ((hasDerivAt_id _).const_mul (P.sign a))).deriv.trans ?_
  simp only [P.sign_mul_sign_mul]
  ring

theorem vertProj_eq_of_pair {u : ℝ} (hl : |S.profile.level u| ≤ 1) {a : Fin n}
    (ha : a = X.fst ∨ a = X.snd) {τ : ℝ} {k : ℤ}
    (hτ : τ = S.profile.movingEnd u + k * (2 * Real.pi)) :
    vertProj ((S.winding u).curve a ((S.state u).parallels.sign a * τ)) =
      vertProj ((S.winding u).curve X.fst
        ((S.state u).parallels.sign X.fst * S.profile.movingEnd u)) := by
  rw [hτ, mul_add, Parallels.sign_mul_turns, (Winding.periodic_curve (W := S.winding u) a).int_mul]
  rcases ha with rfl | rfl
  · rfl
  · exact (meets_pair (S.profile.turn_ends_eq_zero hl).2).vertProj_eq.symm

/-- **The passages are triple points.** -/
theorem isTripleTime (h : S.IsFine η σ γ d) {u : ℝ} {k : Fin n} {υ : ℝ}
    (hk : S.IsPassage η u k υ) :
    IsTripleTime (fun u i t => vertProj ((S.winding u).curve i t)) u X.fst X.snd k
      ((S.state u).parallels.sign X.fst * S.profile.movingEnd u)
      ((S.state u).parallels.sign X.snd * S.profile.movingEnd u)
      ((S.state u).parallels.sign k * υ) := by
  set P := (S.state u).parallels with hP
  set τ := S.profile.movingEnd u with hτ
  obtain ⟨hl, ho, hn⟩ := hk
  have h0 : S.profile.turn u τ = 0 := (S.profile.turn_ends_eq_zero hl).2
  have hl' : |S.profile.level u| < 1 := (h.eq_movingEnd hn h0).1
  have hpair := over_pair (S := S) h0
  have hkpair : k = X.fst ∨ k = X.snd →
      deriv (fun u => S.profile.turn u υ) u = 0 ∧ deriv (S.profile.turn u) υ = 0 := fun hp => by
    have hn' := hn
    rw [comp_eq_fst hp] at hn'
    exact (h.partner hl hn').2
  have hsk : P.Over X.snd k τ υ := by
    obtain ⟨⟨p, hp⟩, hr, hne⟩ := ho
    refine ⟨⟨p, ?_⟩, ?_, fun hs => ?_⟩
    · rw [show P.comp X.snd = P.comp X.fst from X.comp_snd]; exact hp
    · exact hpair.2.1.symm.trans hr
    · obtain ⟨rfl, q, hq⟩ := hs
      have hn' := hn
      rw [X.comp_snd] at hn'
      refine (h.partner hl hn').1 ?_
      rw [show υ = τ + (-q : ℤ) * (2 * Real.pi) by push_cast; linarith,
        (S.profile.periodic_turn u).int_mul]
      exact h0
  refine Winding.isTripleTime S.turns_winding S.contDiff_radius (meets_pair h0) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [winding, Parallels.meets_iff, P.sign_mul_sign_mul, P.sign_mul_sign_mul]
    exact hsk
  · rw [P.sameParam_sign_iff]
    exact ho.2.2
  · intro du ds dt dr e1 e2 r1 r2
    have et : ∀ a, ((S.winding u).turns a : ℝ) = P.sign a * W.turns (X.comp a) := fun a => by
      simp [winding, Parallels.winding, Parallels.sign, hP, State.parallels]
    simp only [hP, timeRate_winding, deriv_radius_winding, X.fst_ne_snd.symm, if_true, if_false,
      et, X.comp_snd, Parallels.sign_mul_sign_mul] at e1 e2 r1 r2
    simp only [← hP] at e1 e2 r1 r2
    set N := (W.turns (X.comp X.fst) : ℝ)
    set M := (W.turns (X.comp k) : ℝ)
    set A := deriv (fun u => S.profile.turn u τ) u
    set B := deriv (S.profile.turn u) τ
    have hN : N ≠ 0 := Int.cast_ne_zero.2 (W.turns_ne _)
    have hA : 0 < A := S.profile.timeRate_turn_movingEnd_pos hl 0 (by simp [hτ])
    have hw := S.width_pos
    have hx : P.sign X.fst * ds = P.sign X.snd * dt :=
      mul_left_cancel₀ hN (by linear_combination e1)
    have hrate : A * du + B * (P.sign X.fst * ds) = 0 := by
      have : 2 * S.width * (A * du + B * (P.sign X.fst * ds)) = 0 := by
        linear_combination r1 - (deriv (W.radius (X.comp X.fst)) τ - S.width * B) * hx
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    have hk' : deriv (W.radius (X.comp X.fst)) τ * (P.sign X.fst * ds) =
        deriv (W.radius (X.comp k)) υ * (P.sign k * dr) := by
      by_cases hp : k = X.fst ∨ k = X.snd
      · obtain ⟨h1, h2⟩ := hkpair hp
        rw [h1, h2] at r2
        simp at r2
        linear_combination r2 + (deriv (W.radius (X.comp X.fst)) τ - S.width * B) * hx +
          S.width * hrate
      · simp [not_or.1 hp] at r2
        linear_combination r2 + (deriv (W.radius (X.comp X.fst)) τ - S.width * B) * hx +
          S.width * hrate
    have hx0 : P.sign X.fst * ds = 0 := by
      obtain ⟨s₀, t₀, hm, hs, ht, -⟩ := hn
      have hsl : W.slope (X.comp X.fst) (X.comp k) τ υ ≠ 0 := by
        rcases h.windows.slope _ _ _ _ hm τ υ hs.le ht.le with h4 | h4
        · exact (h.windows.bound_pos.trans_le h4.1).ne'
        · exact (h4.1.trans_lt (neg_lt_zero.2 h.windows.bound_pos)).ne
      have : W.slope (X.comp X.fst) (X.comp k) τ υ * (P.sign X.fst * ds) = 0 := by
        rw [Winding.slope]
        linear_combination M * hk' - deriv (W.radius (X.comp k)) υ * e2 -
          deriv (W.radius (X.comp k)) υ * N * hx
      exact (mul_eq_zero.1 this).resolve_left hsl
    refine ⟨?_, (mul_eq_zero.1 hx0).resolve_left (left_ne_zero_of_mul_eq_one (P.sign_mul_self _))⟩
    rw [hx0, mul_zero, add_zero, mul_eq_zero] at hrate
    exact hrate.resolve_left hA.ne'
  · intro a b q q' hm h0'
    obtain ⟨e, hne, l, hl1, he, hd⟩ :=
      Parallels.exists_samePass_of_slope_eq_zero (h.isSmall u) h.windows hm h0'
    obtain ⟨hz, hp⟩ := (S.state u).eq_of_re_offset_eq e hne he
    refine S.profile.deriv_turn_ne_zero hl' hz ?_
    set x := P.sign b * q'
    have hc : ∀ c, c = X.fst ∨ c = X.snd → deriv (fun u' => ((S.state u).offset c u').re) x =
        if c = X.fst then S.width * deriv (S.profile.turn u) x
        else -(S.width * deriv (S.profile.turn u) x) := by
      intro c hc
      have ht := ((S.state u).contDiff_turn.differentiable (by simp) x).hasDerivAt
      rcases hc with rfl | rfl
      · simp only [State.re_offset_fst, if_true]
        exact ((ht.const_mul S.width).const_add X.centre).deriv
      · simp only [State.re_offset_snd, X.fst_ne_snd.symm, if_false]
        exact ((ht.const_mul S.width).const_sub X.centre).deriv
    have hf' : deriv (fun u' => ((S.state u).offset a u').re) x =
        deriv (fun u' => ((S.state u).offset b u').re) x := hd
    rw [hc a (hp.imp And.left And.left), hc b (hp.symm.imp And.right And.right)] at hf'
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [X.fst_ne_snd.symm, S.width_pos.ne', eq_neg_iff_add_eq_zero,
        neg_eq_iff_add_eq_zero] at hf'
    all_goals exact hf'
  · intro l q hm
    have hm' := (P.meets_iff X.fst l _ q).1 hm
    rw [P.sign_mul_sign_mul] at hm'
    rw [← P.sameParam_sign_iff, ← P.sameParam_sign_iff k l, P.sign_mul_sign_mul,
      P.sign_mul_sign_mul]
    rcases hm'.samePass_or_nearMeet (h.isSmall u).toIsClose h.windows with hs | hn'
    · obtain ⟨-, ⟨-, rfl⟩ | ⟨e, -⟩, p, hp⟩ := pair_of_samePass hm' hs
      · exact Or.inl ⟨rfl, p, sub_eq_iff_eq_add'.2 hp⟩
      · exact absurd e X.fst_ne_snd
    · exact Or.inr (sameParam_of_isPassage h ⟨hl, ho, hn⟩ ⟨hl, hm', hn'⟩)
  · intro a b c q q' q'' hm hm' hne
    have ho1 := (P.meets_iff a b q q').1 hm
    have ho2 := (P.meets_iff b c q' q'').1 hm'
    have hne' : ¬ SameParam a c (P.sign a * q) (P.sign c * q'') := by rwa [P.sameParam_sign_iff]
    have hv : ∀ {e : Fin n} {z : ℝ} {j : Fin m} {w : ℝ}, (e = X.fst ∨ e = X.snd) →
        S.profile.turn u (P.sign e * z) = 0 → W.NearMeet η (X.comp X.fst) j (P.sign e * z) w →
        vertProj ((S.winding u).curve e z) =
          vertProj ((S.winding u).curve X.fst (P.sign X.fst * τ)) := fun {e z j w} he hz hw => by
      obtain ⟨-, p, hp⟩ := h.eq_movingEnd hw hz
      have := vertProj_eq_of_pair (S := S) hl he hp
      rwa [← hP, P.sign_mul_sign_mul] at this
    rcases ho1.triple_cases (h.isSmall u).toIsClose h.windows ho2 hne' with
      ⟨hs, hs'⟩ | ⟨hs, hn'⟩ | ⟨hn', hs⟩ | ⟨ho3, hs, hn'⟩
    · obtain ⟨-, hp, p, hpk⟩ := pair_of_samePass ho1 hs
      obtain ⟨-, hp', p', hpk'⟩ := pair_of_samePass ho2 hs'
      refine absurd ⟨?_, p + p', by push_cast; linarith⟩ hne'
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      exacts [absurd h1.symm X.fst_ne_snd, rfl, rfl, absurd h1 X.fst_ne_snd]
    · obtain ⟨hz, hp, p, hpk⟩ := pair_of_samePass ho1 hs
      rw [hpk, (S.profile.periodic_turn u).int_mul p] at hz
      have hb := hp.symm.imp And.right And.right
      rw [show P.comp b = X.comp b from rfl, comp_eq_fst hb] at hn'
      exact hm.vertProj_eq.trans (hv hb hz hn')
    · obtain ⟨hz, hp, -⟩ := pair_of_samePass ho2 hs
      have hb := hp.imp And.left And.left
      have hn'' := hn'.symm
      rw [show P.comp b = X.comp b from rfl, comp_eq_fst hb] at hn''
      exact hm.vertProj_eq.trans (hv hb hz hn'')
    · obtain ⟨hz, hp, -⟩ := pair_of_samePass ho3 hs
      have ha := hp.imp And.left And.left
      rw [show P.comp a = X.comp a from rfl, comp_eq_fst ha] at hn'
      exact hv ha hz hn'

/-- **The birth and the death are tangencies.** -/
theorem isTangencyTime (h : S.IsFine η σ γ d) {u : ℝ} (hu : |S.profile.level u| = 1) :
    IsTangencyTime (fun u i t => vertProj ((S.winding u).curve i t)) u X.fst X.snd
      ((S.state u).parallels.sign X.fst * S.profile.movingEnd u)
      ((S.state u).parallels.sign X.snd * S.profile.movingEnd u) := by
  set P := (S.state u).parallels with hP
  set τ := S.profile.movingEnd u with hτ
  have h0 : S.profile.turn u τ = 0 := (S.profile.turn_ends_eq_zero hu.le).2
  have hB : deriv (S.profile.turn u) τ = 0 := by
    have hs : Real.sin (τ - S.profile.middle u) = 0 := by
      have := Real.sin_sq_add_cos_sq (τ - S.profile.middle u)
      rw [S.profile.turn_eq_zero_iff.1 h0, ← sq_abs (S.profile.level u), hu] at this
      nlinarith
    rw [S.profile.deriv_turn_zero h0, hs, mul_zero]
  have hcomp : P.comp X.snd = P.comp X.fst := X.comp_snd
  have hno : ∀ {a : Fin n} {z : ℝ} {j : Fin m} {w : ℝ}, (a = X.fst ∨ a = X.snd) →
      S.profile.turn u z = 0 → ¬ W.NearMeet η (X.comp a) j z w := fun {a z j w} ha hz hw => by
    rw [comp_eq_fst ha] at hw
    exact (h.eq_movingEnd hw hz).1.ne hu
  refine Winding.isTangencyTime S.turns_winding S.contDiff_radius (meets_pair h0) ?_ ?_ ?_ ?_ ?_
  · rw [Winding.slope, deriv_radius_winding, deriv_radius_winding, hB]
    simp [winding, Parallels.winding, State.parallels, X.comp_snd, Parallels.sign]
    ring
  · rw [timeRate_winding, timeRate_winding, if_pos rfl, if_neg X.fst_ne_snd.symm, if_pos rfl,
      ← hP, P.sign_mul_sign_mul, P.sign_mul_sign_mul]
    have hA : 0 < deriv (fun u => S.profile.turn u τ) u :=
      S.profile.timeRate_turn_movingEnd_pos hu.le 0 (by simp [hτ])
    intro e
    linarith [mul_pos S.width_pos hA]
  · set a := P.sign X.fst
    set b := P.sign X.snd
    set N := (W.turns (X.comp X.fst) : ℝ)
    have hN : N ≠ 0 := Int.cast_ne_zero.2 (W.turns_ne _)
    have et : ((S.winding u).turns X.fst : ℝ) = a * N ∧
        ((S.winding u).turns X.snd : ℝ) = b * N := by
      constructor <;>
        simp [winding, Parallels.winding, Parallels.sign, a, b, N, hP, State.parallels, X.comp_snd]
    have hfun : (fun x : ℝ => (S.winding u).slope X.fst X.snd
        (a * τ + x * (S.winding u).turns X.snd) (b * τ + x * (S.winding u).turns X.fst)) =
        fun x => 2 * a * b * N * S.width * deriv (S.profile.turn u) (τ + a * b * N * x) := by
      funext x
      rw [show a * τ + x * (S.winding u).turns X.snd = a * (τ + a * b * N * x) by
          rw [et.2]; linear_combination (-(b * N * x)) * P.sign_mul_self X.fst,
        show b * τ + x * (S.winding u).turns X.fst = b * (τ + a * b * N * x) by
          rw [et.1]; linear_combination (-(a * N * x)) * P.sign_mul_self X.snd]
      rw [Winding.slope, deriv_radius_winding, deriv_radius_winding, et.1, et.2, if_pos rfl,
        if_neg X.fst_ne_snd.symm, if_pos rfl, X.comp_snd, ← hP]
      ring
    rw [hfun]
    have h2 : HasDerivAt (fun x : ℝ => deriv (S.profile.turn u) (τ + a * b * N * x))
        (deriv (deriv (S.profile.turn u)) τ * (a * b * N)) 0 := by
      have hd : HasDerivAt (deriv (S.profile.turn u)) (deriv (deriv (S.profile.turn u)) τ) τ :=
        ((contDiff_infty_iff_deriv.1 (S.state u).contDiff_turn).2.differentiable
          (by simp) τ).hasDerivAt
      rw [← add_zero τ, ← mul_zero (a * b * N)] at hd
      simpa [Function.comp_def] using HasDerivAt.comp (h₂ := deriv (S.profile.turn u))
        (h := fun x : ℝ => τ + a * b * N * x) 0 hd
        (((hasDerivAt_id (0 : ℝ)).const_mul (a * b * N)).const_add τ)
    rw [(h2.const_mul _).deriv]
    have := S.profile.contact_turn_ne_zero hu h0
    have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one (P.sign_mul_self _)
    have hb : b ≠ 0 := left_ne_zero_of_mul_eq_one (P.sign_mul_self _)
    have := S.width_pos.ne'
    positivity
  · intro a b q q' hm h0'
    obtain ⟨e, hne, l, hl, he, -⟩ :=
      Parallels.exists_samePass_of_slope_eq_zero (h.isSmall u) h.windows hm h0'
    obtain ⟨hz, hp⟩ := (S.state u).eq_of_re_offset_eq e hne he
    obtain ⟨p, hp'⟩ : ∃ p : ℤ, P.sign b * q' = τ + p * (2 * Real.pi) := by
      obtain ⟨-, p, hp | hp⟩ := S.profile.exists_end_of_turn_eq_zero hz
      · rcases (abs_eq zero_le_one).1 hu with e | e
        · exact ⟨p, by rw [hp, hτ, Profile.fixedEnd, Profile.movingEnd, e, Real.arccos_one]; ring⟩
        · refine ⟨p - 1, ?_⟩
          rw [hp, hτ, Profile.fixedEnd, Profile.movingEnd, e, Real.arccos_neg_one]
          push_cast
          ring
      · exact ⟨p, hp⟩
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inl ⟨?_, ?_⟩ <;> rw [← P.sameParam_sign_iff, P.sign_mul_sign_mul]
      · exact ⟨rfl, -(l + p), by push_cast; linarith⟩
      · exact ⟨rfl, -p, by push_cast; linarith⟩
    · refine Or.inr ⟨?_, ?_⟩ <;> rw [← P.sameParam_sign_iff, P.sign_mul_sign_mul]
      · exact ⟨rfl, -(l + p), by push_cast; linarith⟩
      · exact ⟨rfl, -p, by push_cast; linarith⟩
  · intro a b c q q' q'' hm hm'
    rw [← P.sameParam_sign_iff]
    by_contra hne'
    have ho1 := (P.meets_iff a b q q').1 hm
    have ho2 := (P.meets_iff b c q' q'').1 hm'
    rcases ho1.triple_cases (h.isSmall u).toIsClose h.windows ho2 hne' with
      ⟨hs, hs'⟩ | ⟨hs, hn'⟩ | ⟨hn', hs⟩ | ⟨ho3, hs, hn'⟩
    · obtain ⟨-, hp, p, hpk⟩ := pair_of_samePass ho1 hs
      obtain ⟨-, hp', p', hpk'⟩ := pair_of_samePass ho2 hs'
      refine hne' ⟨?_, p + p', by push_cast; linarith⟩
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      exacts [absurd h1.symm X.fst_ne_snd, rfl, rfl, absurd h1 X.fst_ne_snd]
    · obtain ⟨hz, hp, p, hpk⟩ := pair_of_samePass ho1 hs
      rw [hpk, (S.profile.periodic_turn u).int_mul p] at hz
      exact hno (hp.symm.imp And.right And.right) hz hn'
    · obtain ⟨hz, hp, -⟩ := pair_of_samePass ho2 hs
      exact hno (hp.imp And.left And.left) hz hn'.symm
    · obtain ⟨hz, hp, -⟩ := pair_of_samePass ho3 hs
      exact hno (hp.imp And.left And.left) hz hn'

end Sweep

end Exchange

end Lasagna.CableBraid

end
