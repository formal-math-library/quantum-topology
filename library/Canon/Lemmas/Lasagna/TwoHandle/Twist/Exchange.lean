/-
The lanes of a triple sheet next to the outer sphere and the exchange of the two outer ones.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidMaps
import Canon.Lemmas.Lasagna.CableBraid.Reduction.SwapLabels
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Lanes
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Laws
import Canon.Lemmas.Lasagna.TwoHandle.Twist.TurnField

/-!
# The exchange of the lanes `-1` and `1`

Next to the outer sphere the sheets of a triple sheet among straight strands are straight lanes.
The strands at the lanes `-1` and `1` have one direction, so there is a permutation of the cable
that exchanges them, and the half turn about the middle lane is a braid with this permutation.

## Main definitions and results

* `Lasagna.TwistModel.exists_exchangePerm`: the permutation.
* `Lasagna.TwistModel.exchangeBraid`, `Lasagna.TwistModel.isBraidPath_exchange`: the braid.
* `Lasagna.TwistModel.outer_lanes`: the sheets next to the outer sphere.
* `Lasagna.TwistModel.fderiv_sheetMap_shellArg`: the coordinates along the disc.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {a : Strand k} {Φ : ℂ → ℂ}

/-- A lane at the outer sphere is one of the three about `a` or the middle one of another
strand. -/
theorem outerLane_cases (a : Strand k) (e : Strand (addPair k a.1)) :
    ((outerLane a e).1 = none ∧ e.1 = a.1) ∨
      ∃ c : {c : Strand k // c ≠ a}, outerLane a e = (some c, 0) ∧ e.1 = c.1.1 := by
  rcases Strand.old_or_born e with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rcases eq_or_ne b a with rfl | h
    · exact Or.inl ⟨by simp [outerLane_old, innerLane, laneIndex], rfl⟩
    · exact Or.inr ⟨⟨b, h⟩, by simp [outerLane_old, innerLane, laneIndex, h], rfl⟩
  · exact Or.inl ⟨by simp [outerLane_born], Strand.fst_born b⟩

/-- **The exchange of the lanes `-1` and `1`** keeps components and directions. -/
theorem exists_exchangePerm (a : Strand k) :
    ∃ σ : CablePerm (addPair k a.1), ∀ e,
      outerLane a (σ.onStrands e) = ((outerLane a e).1, -(outerLane a e).2) := by
  obtain ⟨σ, -, hσ⟩ := exists_onStrands_eq_swap (a := Strand.old a.1 a)
    (b := Strand.born k a.1 a.2.isLeft) (Strand.fst_born _).symm
    (by obtain ⟨i, x | x⟩ := a <;> rfl)
  have hsign : (if a.2.isLeft then 1 else -1 : ℝ) = a.direction := by
    obtain ⟨i, x | x⟩ := a <;> simp [Strand.direction]
  refine ⟨σ, fun e => ?_⟩
  rw [hσ]
  rcases Strand.old_or_born e with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rcases eq_or_ne b a with rfl | h
    · rw [Equiv.swap_apply_left, outerLane_born, outerLane_old, if_pos hsign]
      simp [innerLane, laneIndex]
    · rw [Equiv.swap_apply_of_ne_of_ne (fun e => h (Strand.old_injective e))
        (Strand.old_ne_born b _)]
      simp [outerLane_old, innerLane, laneIndex, h]
  · rcases eq_or_ne b a.2.isLeft with rfl | h
    · rw [Equiv.swap_apply_right, outerLane_born, outerLane_old, if_pos hsign]
      simp [innerLane, laneIndex]
    · have hne : ¬((if b then 1 else -1 : ℝ) = a.direction) := by
        rw [← hsign]
        revert h
        cases b <;> cases a.2.isLeft <;> norm_num
      rw [Equiv.swap_apply_of_ne_of_ne (fun e => Strand.old_ne_born _ _ e.symm) fun e => hne ?_,
        outerLane_born, if_neg hne]
      · simp
      · rw [← Strand.direction_born (k := k) (i := a.1), e, Strand.direction_born, hsign]

/-- The coordinates of the disc of a sheet. -/
def laneCoord (a : Strand k) (Φ : ℂ → ℂ) : Option {c : Strand k // c ≠ a} → ℂ → ℂ
  | none => Φ
  | some c => fun z => c.1.point + z

theorem coord_triplePieces (H : Slice → ℝ) (N : Slice → ℂ × ℂ) (n : Strand k → ℤ)
    (j : Option {c : Strand k // c ≠ a}) :
    (triplePieces a Φ H N n j).coord = laneCoord a Φ j := by
  cases j <;> rfl

theorem contDiff_laneCoord (hΦ : IsPairChart a Φ) (j : Option {c : Strand k // c ≠ a}) :
    ContDiff ℝ ∞ (laneCoord a Φ j) := by
  cases j
  exacts [hΦ.contDiff, contDiff_const.add contDiff_id]

/-- The lane of a strand is at its point. -/
theorem laneCoord_outerLane (hΦ : IsPairChart a Φ) (e : Strand (addPair k a.1)) :
    laneCoord a Φ (outerLane a e).1 (outerLane a e).2 = e.point := by
  rw [← coord_triplePieces switchForm (fun q => ((0 : ℂ), laneField Φ q.2)) 0]
  exact (isEdge_outer hΦ isTriple_switchForm 0 fun _ _ _ => rfl).coord_eq e

/-- The share of the half turn that is left at the radius `r` next to the outer sphere. -/
def exchangeShare (r : ℝ) : ℝ := rise (103 / 100) (1 / 200) ((2 - r) ^ 2)

theorem turnShare_eq_exchangeShare {r : ℝ} (h₁ : 9 / 10 ≤ r) (h₂ : r ≤ 11 / 10) :
    turnShare ((2 - r) ^ 2) = exchangeShare r := by
  rw [turnShare, exchangeShare, fall_eq_one (by norm_num) (by nlinarith), mul_one]

theorem exchangeShare_of_le {r : ℝ} (h : r ≤ 982 / 1000) : exchangeShare r = 1 :=
  rise_eq_one (by norm_num) (by nlinarith)

theorem exchangeShare_one : exchangeShare 1 = 0 := rise_eq_zero (by norm_num) (by norm_num)

theorem contDiff_exchangeShare : ContDiff ℝ ∞ exchangeShare :=
  contDiff_rise.comp ((contDiff_const.sub contDiff_id).pow 2)

/-- The strands of the cable turned about the middle lane until the outer ones are exchanged. -/
def exchangeBraid (a : Strand k) (Φ : ℂ → ℂ) (e : Strand (addPair k a.1)) (r : ℝ) : ℂ :=
  laneCoord a Φ (outerLane a e).1 (-turnUnit (exchangeShare r) * (outerLane a e).2)

theorem contDiff_exchangeBraid (hΦ : IsPairChart a Φ) (e : Strand (addPair k a.1)) :
    ContDiff ℝ ∞ (exchangeBraid a Φ e) :=
  (contDiff_laneCoord hΦ _).comp
    ((contDiff_turnUnit.comp contDiff_exchangeShare).neg.mul contDiff_const)

theorem exchangeBraid_of_le (hΦ : IsPairChart a Φ) (e : Strand (addPair k a.1)) {r : ℝ}
    (h : r ≤ 982 / 1000) : exchangeBraid a Φ e r = e.point := by
  rw [exchangeBraid, exchangeShare_of_le h, turnUnit_one, neg_neg, one_mul,
    laneCoord_outerLane hΦ]

/-- **The exchange is a braid.** -/
theorem isBraidPath_exchange (hΦ : IsPairChart a Φ) {σ : CablePerm (addPair k a.1)}
    (hσ : ∀ e, outerLane a (σ.onStrands e) = ((outerLane a e).1, -(outerLane a e).2)) :
    IsBraidPath σ (exchangeBraid a Φ) := by
  refine ⟨contDiff_exchangeBraid hΦ, fun e => ⟨exchangeBraid_of_le hΦ e (by norm_num), ?_⟩,
    fun e r _ => ?_, fun e e' r _ hi h => ?_⟩
  · rw [← laneCoord_outerLane hΦ (σ.onStrands e), hσ, exchangeBraid, exchangeShare_one,
      turnUnit_zero]
    congr 1
    push_cast
    ring
  · rcases outerLane_cases a e with ⟨h, -⟩ | ⟨c, h, -⟩
    · rw [exchangeBraid, h]
      exact hΦ.norm_lt _
    · rw [exchangeBraid, h]
      simpa [laneCoord] using norm_point_lt_one c.1
  · refine Strand.point_injective hi ?_
    rw [← laneCoord_outerLane hΦ e, ← laneCoord_outerLane hΦ e']
    rcases outerLane_cases a e with ⟨hl, he⟩ | ⟨c, hl, he⟩ <;>
      rcases outerLane_cases a e' with ⟨hl', he'⟩ | ⟨c', hl', he'⟩ <;>
      simp only [exchangeBraid, hl, hl'] at h ⊢
    · rw [mul_left_cancel₀ (neg_ne_zero.2 (turnUnit_ne_zero _)) (hΦ.injective h)]
    · exact absurd (by simpa [laneCoord] using h)
        (hΦ.ne_point _ c'.1 (he'.symm.trans (hi.symm.trans he)) c'.2)
    · exact absurd (by simpa [laneCoord] using h.symm)
        (hΦ.ne_point _ c.1 (he.symm.trans (hi.trans he')) c.2)
    · simpa [laneCoord] using h

/-- **The sheets next to the outer sphere** are the lanes of the strands. -/
theorem outer_lanes (hΦ : IsPairChart a Φ) {H : Slice → ℝ} (hH : IsTriple H)
    (N : Slice → ℂ × ℂ) :
    (∀ j, ∀ q : Slice, ‖q.1‖ ^ 2 < 21 / 20 →
      ((triplePieces a Φ H N 0 j).fn q = 0 ↔ ∃ e, outerLane a e = (j, q.2))) ∧
    (∀ e, (triplePieces a Φ H N 0 (outerLane a e).1).idx = e.1) ∧
    ∀ e, ∀ w : ℂ, ‖w‖ ^ 2 < 21 / 20 →
      let P := triplePieces a Φ H N 0 (outerLane a e).1
      (∀ v, fderiv ℝ P.fn (w, (outerLane a e).2) (v, 0) = 0) ∧
        0 < e.direction * P.dir * fderiv ℝ P.fn (w, (outerLane a e).2) (0, 1) := by
  have hedge := isEdge_outer (N := fun q => ((0 : ℂ), laneField Φ q.2)) hΦ hH 0 fun _ _ _ => rfl
  have hsame : ∀ j, (triplePieces a Φ H (fun q => ((0 : ℂ), laneField Φ q.2)) 0 j).fn =
      (triplePieces a Φ H N 0 j).fn ∧
      (triplePieces a Φ H (fun q => ((0 : ℂ), laneField Φ q.2)) 0 j).idx =
      (triplePieces a Φ H N 0 j).idx ∧
      (triplePieces a Φ H (fun q => ((0 : ℂ), laneField Φ q.2)) 0 j).dir =
      (triplePieces a Φ H N 0 j).dir := fun j => by cases j <;> exact ⟨rfl, rfl, rfl⟩
  have hconst : ∀ j, ∀ q : Slice, ‖q.1‖ ^ 2 < 21 / 20 →
      ((triplePieces a Φ H N 0 j).fn q = 0 ↔ (triplePieces a Φ H N 0 j).fn (1, q.2) = 0) ∧
      fderiv ℝ (triplePieces a Φ H N 0 j).fn q =
        fderiv ℝ (triplePieces a Φ H N 0 j).fn (1, q.2) := fun j q hq => by
    cases j with
    | none =>
      obtain ⟨h1, h2⟩ := hH.low_zero hq
      obtain ⟨g1, g2⟩ := hH.low_zero (q := ((1 : ℂ), q.2)) (by norm_num)
      exact ⟨h1.trans g1.symm, ContinuousLinearMap.ext fun v => (h2 v).trans (g2 v).symm⟩
    | some c =>
      refine ⟨Iff.rfl, ContinuousLinearMap.ext fun v => ?_⟩
      simp [fn_triplePieces_some, fderiv_snd]
  refine ⟨fun j q hq => ?_, fun e => ?_, fun e w hw => ⟨fun v => ?_, ?_⟩⟩
  · rw [(hconst j q hq).1, ← (hsame j).1]
    exact hedge.mem_iff j (1, q.2) norm_one
  · rw [← (hsame _).2.1]
    exact hedge.idx_eq e
  · rw [(hconst _ _ hw).2, ← (hsame _).1]
    exact hedge.fderiv_eq_zero e 1 norm_one v
  · rw [(hconst _ _ hw).2, ← (hsame _).1, ← (hsame _).2.2]
    exact hedge.fderiv_pos e 1 norm_one

/-- The coordinates of a sheet over a radius are those of the tube. -/
theorem sheetMap_shellArg {i : Fin m} {d : ℝ} (hd : d = 1 ∨ d = -1) {Ψ : ℂ → ℂ} {ρ : ℝ}
    (hρ : ρ < 2) (t : ℝ) (z : ℂ) :
    sheetMap T i d Ψ (shellArg ρ (-d * t), z) = ρ • tubeFun T i (t, Ψ z) := by
  show radialTube T i (spin d (shellArg ρ (-d * t)), Ψ z) = _
  rw [spin_shellArg hd, show -d * (-d * t) = t by rcases hd with h | h <;> simp [h],
    apply_shellArg _ hρ]
  rfl

/-- The differential of the coordinates along the disc. -/
theorem fderiv_sheetMap_shellArg {i : Fin m} {d : ℝ} (hd : d = 1 ∨ d = -1) {Ψ : ℂ → ℂ}
    (hΨ : ContDiff ℝ ∞ Ψ) {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ < 2) (t : ℝ) (z Z : ℂ) :
    fderiv ℝ (sheetMap T i d Ψ) (shellArg ρ (-d * t), z) (0, Z) =
      ρ • fderiv ℝ (tubeFun T i) (t, Ψ z) (0, fderiv ℝ Ψ z Z) := by
  have hz : HasDerivAt (fun s : ℝ => z + s • Z) Z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Z).const_add z
  have h1 := ((contDiffAt_sheetMap (T := T) (i := i) hd hΨ
    (shellArg_mem_radialDomain hρ hρ2 (-d * t) z)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) (shellArg ρ (-d * t))).prodMk hz) (by simp)
  have hline : HasDerivAt (fun s : ℝ => (t, Ψ (z + s • Z))) (0, fderiv ℝ Ψ z Z) 0 :=
    (hasDerivAt_const (0 : ℝ) t).prodMk
      ((hΨ.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hz (by simp))
  have h2 := (((T.contDiff_coe i).differentiable (by simp) (t, Ψ z)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).const_smul ρ
  exact h1.unique (h2.congr_of_eventuallyEq
    (Eventually.of_forall fun s => sheetMap_shellArg hd hρ2 t _))

/-- The half turn turns the vectors of the second coordinate. -/
theorem fderiv_halfTurn_snd {p : ℂ × ℂ} (hp : ‖p.2‖ ≤ 5) (Z : ℂ) :
    fderiv ℝ (halfTurn 1) p (0, Z) = (0, turnUnit (turnShare (‖p.1‖ ^ 2)) * Z) := by
  set c := turnUnit (turnShare (‖p.1‖ ^ 2)) with hc
  have hl : HasDerivAt (fun s : ℝ => (p.1, p.2 + s • Z)) (0, Z) 0 :=
    (hasDerivAt_const (0 : ℝ) p.1).prodMk
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Z).const_add p.2)
  have h1 := ((isSupportedFamily_halfTurn.contDiff 1).differentiable (by simp) p).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 : HasDerivAt (fun s : ℝ => (p.1, c * (p.2 + s • Z))) (0, c * Z) 0 :=
    (hasDerivAt_const (0 : ℝ) p.1).prodMk
      (by simpa using (((hasDerivAt_id (0 : ℝ)).smul_const Z).const_add p.2).const_mul c)
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  have hev : Tendsto (fun s : ℝ => (p.1, p.2 + s • Z)) (𝓝 0) (𝓝 p) := by
    simpa using hl.continuousAt.tendsto
  exact hev.eventually (halfTurn_one_eventuallyEq hp)

end Lasagna.TwistModel

end
