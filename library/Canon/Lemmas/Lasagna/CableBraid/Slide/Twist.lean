/-
Full twists of two neighbouring strands of a cable of a model tube.
-/
import Canon.Lemmas.Lasagna.CableBraid.Slide.Double
import Canon.Lemmas.Lasagna.CableBraid.Slide.Shell

/-!
# Full twists of neighbours in a model tube

Two neighbouring strands of one component of a cable of a model tube give an exchange of the
parallels of the cable.  An exchange followed by the exchange back, with equal or opposite signs,
moves the two points in the disc once round each other or there and back.  The diagrams of these
braids are the shells of the cobordisms swept by the parallels.

## Main definitions

* `Lasagna.CableBraid.Winding.Neighbours`: two strands next to each other, the first on the left.
* `Lasagna.CableBraid.Winding.cableExchange`: their exchange.
* `Lasagna.CableBraid.Exchange.step`: the exchange with one half width and one turn at a time.
* `Lasagna.CableBraid.Winding.twistPath`: the paths in the disc.

## Main results

* `Lasagna.CableBraid.Winding.isBraidPath_twistPath`: they are braid paths.
* `Lasagna.CableBraid.Winding.IsModelTube.exists_isShellOf_twist`: their diagrams are shells.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Lasagna.CableBraid

variable {m n : ℕ} {W : Winding m} {k : (Fin m → ℕ) × (Fin m → ℕ)} {η σ γ ε : ℝ}

theorem point_eq_re (b : Strand k) : b.point = (b.point.re : ℂ) := by
  obtain ⟨i, x | x⟩ := b <;> simp [Strand.point]

theorem abs_re_point_lt (b : Strand k) : |b.point.re| < 1 := by
  have h : ∀ j : ℕ, |copyRadius j| < 1 := fun j => by
    rw [abs_of_pos (Strand.copyRadius_pos j), copyRadius, div_lt_one (by positivity)]
    linarith
  obtain ⟨i, x | x⟩ := b <;> simp [Strand.point, h]

theorem abs_arctan_re_point_lt (b : Strand k) : |Real.arctan b.point.re| < Real.pi / 4 := by
  have h := abs_lt.1 (abs_re_point_lt b)
  rw [abs_lt, ← Real.arctan_one]
  exact ⟨by rw [← Real.arctan_neg]; exact Real.arctan_strictMono h.1, Real.arctan_strictMono h.2⟩

/-- A time profile that rests near both ends: `-1` up to `1/3` and `1` from `2/3`. -/
def flatTurn (t : ℝ) : ℝ := 2 * Real.smoothTransition (3 * t - 1) - 1

theorem flatTurn_of_le {t : ℝ} (h : t ≤ 1 / 3) : flatTurn t = -1 := by
  rw [flatTurn, Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem flatTurn_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : flatTurn t = 1 := by
  rw [flatTurn, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem abs_flatTurn_le (t : ℝ) : |flatTurn t| ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg (3 * t - 1)
  have h2 := Real.smoothTransition.le_one (3 * t - 1)
  rw [flatTurn, abs_le]
  constructor <;> linarith

theorem contDiff_flatTurn : ContDiff ℝ ∞ flatTurn :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const

namespace Exchange

/-- The exchange with the full half width and one turn at a time along the whole component. -/
def step (X : Exchange W n) (t : ℝ) : X.State where
  width _ := X.half
  turn _ := flatTurn t
  width_pos _ := X.half_pos
  width_le _ := le_rfl
  abs_turn_le _ := abs_flatTurn_le t
  contDiff_width := contDiff_const
  contDiff_turn := contDiff_const
  periodic_width _ := rfl
  periodic_turn _ := rfl

theorem step_eq_zero {X : Exchange W n} {t : ℝ} (h : t ≤ 1 / 3) : X.step t = X.step 0 := by
  simp only [step, flatTurn_of_le h, flatTurn_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)]

theorem step_eq_one {X : Exchange W n} {t : ℝ} (h : 2 / 3 ≤ t) : X.step t = X.step 1 := by
  simp only [step, flatTurn_of_ge h, flatTurn_of_ge (show (2 / 3 : ℝ) ≤ 1 by norm_num)]

theorem contDiff_step (X : Exchange W n) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => (X.step p.1).width p.2) ∧
      ContDiff ℝ ∞ fun p : ℝ × ℝ => (X.step p.1).turn p.2 :=
  ⟨contDiff_const, contDiff_flatTurn.comp contDiff_fst⟩

/-- An exchange and the exchange back, as one path of offsets. -/
def twistOffset (X : Exchange W n) (l : ℤˣ) (t : ℝ) (a : Fin n) : ℂ :=
  pathJoin (fun u => (X.step u).offset a 0) (fun u => ((X.back l).step u).offset a 0) t

/-- An exchange and the exchange back, as moving parallels. -/
def twistParallels (X : Exchange W n) (l : ℤˣ) (t : ℝ) : Parallels W n :=
  pathJoin (fun u => (X.step u).parallels) (fun u => ((X.back l).step u).parallels) t

theorem offset_twistParallels (X : Exchange W n) (l : ℤˣ) (t : ℝ) (a : Fin n) (τ : ℝ) :
    (X.twistParallels l t).offset a τ = X.twistOffset l t a := by
  simp only [twistParallels, twistOffset, pathJoin]
  split_ifs <;> rfl

theorem comp_twistParallels (X : Exchange W n) (l : ℤˣ) (t : ℝ) :
    (X.twistParallels l t).comp = X.comp ∧ (X.twistParallels l t).dir = X.dir := by
  simp only [twistParallels, pathJoin]
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- The two exchanges fit. -/
theorem offset_step_one (X : Exchange W n) (l : ℤˣ) :
    (X.step 1).offset = ((X.back l).step 0).offset :=
  offset_back (fun _ => rfl) (fun _ => flatTurn_of_ge (by norm_num)) (fun _ => rfl)
    fun _ => flatTurn_of_le (by norm_num)

theorem contDiff_twistOffset (X : Exchange W n) (l : ℤˣ) (a : Fin n) :
    ContDiff ℝ ∞ fun t => X.twistOffset l t a := by
  have h : ∀ Y : Exchange W n, ContDiff ℝ ∞ fun p : ℝ × ℝ => (Y.step p.2).offset a 0 := fun Y =>
    ContDiff.comp (g := fun q : ℝ × ℝ => (Y.step q.1).offset a q.2)
      (f := fun p : ℝ × ℝ => (p.2, (0 : ℝ)))
      (State.contDiff_offset_family Y.step Y.contDiff_step.1 Y.contDiff_step.2 a)
      (contDiff_snd.prodMk contDiff_const)
  have H : ContDiff ℝ ∞ fun p : ℝ × ℝ => pathJoin (fun u => (X.step u).offset a 0)
      (fun u => ((X.back l).step u).offset a 0) p.2 :=
    contDiff_pathJoin (f := fun _ : ℝ => fun u => (X.step u).offset a 0)
      (g := fun _ : ℝ => fun u => ((X.back l).step u).offset a 0) (h X) (h (X.back l))
      (ε := 1 / 3) (by norm_num) fun _ s hs t ht => by
        rw [step_eq_one (show 2 / 3 ≤ s by linarith), step_eq_zero ht.le, offset_step_one X l]
  exact ContDiff.comp (g := fun p : ℝ × ℝ => pathJoin (fun u => (X.step u).offset a 0)
      (fun u => ((X.back l).step u).offset a 0) p.2) (f := fun t : ℝ => ((0 : ℝ), t))
    H (contDiff_const.prodMk contDiff_id)

/-- Both ends of a twist are at the levels. -/
theorem twistOffset_end (X : Exchange W n) (l : ℤˣ) {t : ℝ} (ht : t ≤ 1 / 6 ∨ 5 / 6 ≤ t)
    (a : Fin n) : X.twistOffset l t a = (X.level a : ℂ) := by
  rcases ht with ht | ht
  · rw [twistOffset, pathJoin_of_le (by linarith)]
    exact State.offset_of_turn_eq_neg_one _ (fun _ => rfl)
      (fun _ => flatTurn_of_le (by linarith)) a 0
  · rw [twistOffset, pathJoin_of_lt (by linarith)]
    refine (State.offset_of_turn_eq_one _ (fun _ => rfl)
      (fun _ => flatTurn_of_ge (by linarith)) a 0).trans ?_
    show ((X.level (Equiv.swap X.fst X.snd (Equiv.swap X.snd X.fst a)) : ℝ) : ℂ) = _
    rw [Equiv.swap_comm X.snd X.fst, Equiv.swap_apply_self]

theorem twistOffset_ne (X : Exchange W n) (l : ℤˣ) (t : ℝ) {a b : Fin n}
    (hc : X.comp a = X.comp b) (hne : a ≠ b) : X.twistOffset l t a ≠ X.twistOffset l t b := by
  simp only [twistOffset, pathJoin]
  split_ifs
  exacts [State.offset_ne _ hc hne, State.offset_ne (X := X.back l) _ hc hne]

/-- The offsets of a state keep to the strip of the levels. -/
theorem State.offset_mem {X : Exchange W n} (Y : X.State) (a : Fin n) (τ : ℝ) :
    (∃ b c, X.level b ≤ (Y.offset a τ).re ∧ (Y.offset a τ).re ≤ X.level c) ∧
      |(Y.offset a τ).im| ≤ X.half := by
  have hb := abs_le.1 (Y.abs_width_mul_turn_le τ)
  have him : |(Y.width τ • X.turnPoint (Y.turn τ)).im| ≤ X.half := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (Y.width_pos τ).le]
    exact (mul_le_of_le_one_right (Y.width_pos τ).le
      (norm_turnPoint_le (Y.abs_turn_le τ))).trans (Y.width_le τ)
  by_cases h1 : a = X.fst
  · subst h1
    refine ⟨⟨X.fst, X.snd, ?_, ?_⟩, ?_⟩
    · rw [re_offset_fst, X.level_fst]; linarith [hb.1]
    · rw [re_offset_fst, X.level_snd]; linarith [hb.2]
    · rw [offset_fst, Complex.add_im, Complex.ofReal_im, zero_add]; exact him
  by_cases h2 : a = X.snd
  · subst h2
    refine ⟨⟨X.fst, X.snd, ?_, ?_⟩, ?_⟩
    · rw [re_offset_snd, X.level_fst]; linarith [hb.2]
    · rw [re_offset_snd, X.level_snd]; linarith [hb.1]
    · rw [offset_snd, Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg]; exact him
  rw [Y.offset_of_ne h1 h2]
  exact ⟨⟨a, a, le_rfl, le_rfl⟩, by simpa using X.half_pos.le⟩

/-- A twist keeps to the strip of the levels. -/
theorem twistOffset_mem (X : Exchange W n) (l : ℤˣ) (t : ℝ) (a : Fin n) :
    (∃ b c, X.level b ≤ (X.twistOffset l t a).re ∧ (X.twistOffset l t a).re ≤ X.level c) ∧
      |(X.twistOffset l t a).im| ≤ X.half := by
  simp only [twistOffset, pathJoin]
  split_ifs
  · exact State.offset_mem _ a 0
  · obtain ⟨⟨b, c, h1, h2⟩, h3⟩ :=
      State.offset_mem (X := X.back l) ((X.back l).step (2 * t - 1)) a 0
    exact ⟨⟨_, _, h1, h2⟩, h3⟩

theorem isClose_twistParallels (X : Exchange W n) (l : ℤˣ) (t : ℝ)
    (hX : ∀ a, |X.level a| < γ / 2 ∧ |X.level a| < σ / 2) :
    (X.twistParallels l t).IsClose σ γ := by
  simp only [twistParallels, pathJoin]
  split_ifs
  exacts [State.isClose _ hX, State.isClose (X := X.back l) _ fun a => hX _]

end Exchange

namespace Winding

variable (W)

/-- Two strands of one component next to each other, the first on the left. -/
structure Neighbours (b₁ b₂ : Strand k) : Prop where
  /-- They are of one component. -/
  comp_eq : b₂.1 = b₁.1
  /-- The first is on the left. -/
  lt : b₁.point.re < b₂.point.re
  /-- No strand of the component is between. -/
  outside : ∀ b : Strand k, b.1 = b₁.1 → b ≠ b₁ → b ≠ b₂ →
    b.point.re < b₁.point.re ∨ b₂.point.re < b.point.re

/-- **The exchange of two neighbours** among the parallels of a cable of a model tube. -/
def cableExchange (hε : 0 < ε) (hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ)
    {b₁ b₂ : Strand k} (hb : Neighbours b₁ b₂) (l : ℤˣ) :
    Exchange W (Fintype.card (Strand k)) where
  comp := (W.cableParallels k hpos).comp
  dir := (W.cableParallels k hpos).dir
  level a := ε * Real.arctan ((Fintype.equivFin (Strand k)).symm a).point.re
  fst := Fintype.equivFin _ b₁
  snd := Fintype.equivFin _ b₂
  centre := ε * (Real.arctan b₁.point.re + Real.arctan b₂.point.re) / 2
  half := ε * (Real.arctan b₂.point.re - Real.arctan b₁.point.re) / 2
  lift := l
  fst_ne_snd h := hb.lt.ne (by rw [(Fintype.equivFin _).injective h])
  comp_snd := by simp [cableParallels, hb.comp_eq]
  half_pos := by
    have := Real.arctan_strictMono hb.lt
    exact div_pos (mul_pos hε (by linarith)) two_pos
  level_fst := by rw [Equiv.symm_apply_apply]; ring
  level_snd := by rw [Equiv.symm_apply_apply]; ring
  level_injective a b hc h := by
    refine (Fintype.equivFin (Strand k)).symm.injective (Strand.point_injective hc ?_)
    rw [point_eq_re ((Fintype.equivFin (Strand k)).symm a),
      point_eq_re ((Fintype.equivFin (Strand k)).symm b),
      Real.arctan_injective (mul_left_cancel₀ hε.ne' h)]
  outside a hc h1 h2 := by
    obtain ⟨b, rfl⟩ := (Fintype.equivFin (Strand k)).surjective a
    simp only [cableParallels, Equiv.symm_apply_apply] at hc
    simp only [Equiv.symm_apply_apply]
    rw [show ε * Real.arctan b.point.re -
        ε * (Real.arctan b₁.point.re + Real.arctan b₂.point.re) / 2 =
      ε * (Real.arctan b.point.re -
        (Real.arctan b₁.point.re + Real.arctan b₂.point.re) / 2) by ring, abs_mul, abs_of_pos hε,
      mul_div_assoc]
    refine mul_lt_mul_of_pos_left ?_ hε
    rcases hb.outside b hc (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e])) with h | h <;>
      [have := Real.arctan_strictMono h; have := Real.arctan_strictMono h] <;>
      rw [lt_abs] <;> [right; left] <;> linarith [Real.arctan_strictMono hb.lt]
  radius_pos a τ := by
    have h := (W.cableParallels k hpos).radius_pos a τ
    simpa [cableParallels, tubeOffset] using h

variable {W}

/-- The levels of the exchange of a cable are the real offsets of its strands. -/
theorem level_cableExchange (hε : 0 < ε) (hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ)
    {b₁ b₂ : Strand k} (hb : Neighbours b₁ b₂) (l : ℤˣ) (a : Fin (Fintype.card (Strand k))) :
    (((W.cableExchange hε hpos hb l).level a : ℝ) : ℂ) =
      tubeOffset ε ((Fintype.equivFin (Strand k)).symm a).point := by
  rw [point_eq_re]
  exact Complex.ext (by simp [tubeOffset, cableExchange, -Complex.ofReal_arctan, -Complex.ofReal_mul])
    (by simp [tubeOffset, cableExchange, -Complex.ofReal_arctan, -Complex.ofReal_mul])

theorem level_cableExchange_apply (hε : 0 < ε) (hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ)
    {b₁ b₂ : Strand k} (hb : Neighbours b₁ b₂) (l : ℤˣ) (a : Fin (Fintype.card (Strand k))) :
    (W.cableExchange hε hpos hb l).level a =
      ε * Real.arctan ((Fintype.equivFin (Strand k)).symm a).point.re := rfl

theorem half_cableExchange (hε : 0 < ε) (hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ)
    {b₁ b₂ : Strand k} (hb : Neighbours b₁ b₂) (l : ℤˣ) :
    (W.cableExchange hε hpos hb l).half =
      ε * (Real.arctan b₂.point.re - Real.arctan b₁.point.re) / 2 := rfl

variable (W) in
/-- **The paths of a twist in the disc**: the coordinates of the offsets of an exchange and the
exchange back, over the radii from `1/2` to `1`. -/
def twistPath (hε : 0 < ε) (hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ)
    {b₁ b₂ : Strand k} (hb : Neighbours b₁ b₂) (l l' : ℤˣ) (b : Strand k) (r : ℝ) : ℂ :=
  tubeCoord ε ((W.cableExchange hε hpos hb l).twistOffset l' (2 * r - 1) (Fintype.equivFin _ b))

variable {hε : 0 < ε} {hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ} {b₁ b₂ : Strand k}
  {hb : Neighbours b₁ b₂} {l l' : ℤˣ}

theorem tubeOffset_tubeCoord_of_mem {w : ℂ}
    (hw : (∃ b c, (W.cableExchange hε hpos hb l).level b ≤ w.re ∧
      w.re ≤ (W.cableExchange hε hpos hb l).level c) ∧
      |w.im| ≤ (W.cableExchange hε hpos hb l).half) :
    |w.re| < ε * (Real.pi / 4) ∧ |w.im| < ε * (Real.pi / 4) ∧
      tubeOffset ε (tubeCoord ε w) = w := by
  obtain ⟨⟨b, c, hle, hge⟩, him⟩ := hw
  simp only [level_cableExchange_apply, half_cableExchange] at hle hge him
  have h1 : |w.re| < ε * (Real.pi / 4) := abs_lt.2
    ⟨by nlinarith [(abs_lt.1 (abs_arctan_re_point_lt ((Fintype.equivFin (Strand k)).symm b))).1],
      by nlinarith [(abs_lt.1 (abs_arctan_re_point_lt ((Fintype.equivFin (Strand k)).symm c))).2]⟩
  have h2 : |w.im| < ε * (Real.pi / 4) := him.trans_lt (by
    nlinarith [(abs_lt.1 (abs_arctan_re_point_lt b₂)).2,
      (abs_lt.1 (abs_arctan_re_point_lt b₁)).1])
  exact ⟨h1, h2, tubeOffset_tubeCoord hε (h1.trans_le (by nlinarith [Real.pi_pos]))
    (h2.trans_le (by nlinarith [Real.pi_pos]))⟩

/-- The strip of the levels is in the disc. -/
theorem norm_tubeCoord_lt_one (hsmall : ∀ b : Strand k, b.point.re ^ 2 + ε ^ 2 < 1) {w : ℂ}
    (hw : (∃ b c, (W.cableExchange hε hpos hb l).level b ≤ w.re ∧
      w.re ≤ (W.cableExchange hε hpos hb l).level c) ∧
      |w.im| ≤ (W.cableExchange hε hpos hb l).half) :
    ‖tubeCoord ε w‖ < 1 := by
  obtain ⟨hre, him, -⟩ := tubeOffset_tubeCoord_of_mem hw
  obtain ⟨⟨c, d, hle, hge⟩, -⟩ := hw
  simp only [level_cableExchange_apply] at hle hge
  set xc := ((Fintype.equivFin (Strand k)).symm c).point.re
  set xd := ((Fintype.equivFin (Strand k)).symm d).point.re
  set x := Real.tan (w.re / ε)
  have hx : Real.arctan x = w.re / ε := by
    have := abs_lt.1 hre
    refine Real.arctan_tan ?_ ?_
    · rw [lt_div_iff₀ hε]; nlinarith [this.1, Real.pi_pos]
    · rw [div_lt_iff₀ hε]; nlinarith [this.2, Real.pi_pos]
  have hxc : xc ≤ x := Real.arctan_strictMono.le_iff_le.1 (by
    rw [hx, le_div_iff₀ hε]; linarith)
  have hxd : x ≤ xd := Real.arctan_strictMono.le_iff_le.1 (by
    rw [hx, div_le_iff₀ hε]; linarith)
  have hy : |Real.tan (w.im / ε)| ≤ 1 := by
    obtain ⟨hy1, hy2⟩ := abs_lt.1 him
    rw [abs_le, ← Real.tan_pi_div_four, ← Real.tan_neg]
    have hlo : -(Real.pi / 4) < w.im / ε := by rw [lt_div_iff₀ hε]; linarith
    have hhi : w.im / ε < Real.pi / 4 := by rw [div_lt_iff₀ hε]; linarith
    exact ⟨(Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hlo).le,
      (Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hhi).le⟩
  rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  show x * x + ε * Real.tan (w.im / ε) * (ε * Real.tan (w.im / ε)) < 1
  have h1 := hsmall ((Fintype.equivFin (Strand k)).symm c)
  have h2 := hsmall ((Fintype.equivFin (Strand k)).symm d)
  have h3 : (ε * Real.tan (w.im / ε)) ^ 2 ≤ ε ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 hy)
  have h4 : x * x ≤ max (xc ^ 2) (xd ^ 2) := by
    rcases le_total 0 x with h0 | h0
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  rcases max_choice (xc ^ 2) (xd ^ 2) with e | e <;> rw [e] at h4 <;> nlinarith

theorem tubeOffset_twistPath (b : Strand k) (r : ℝ) :
    tubeOffset ε (W.twistPath hε hpos hb l l' b r) =
      (W.cableExchange hε hpos hb l).twistOffset l' (2 * r - 1) (Fintype.equivFin _ b) :=
  (tubeOffset_tubeCoord_of_mem (Exchange.twistOffset_mem _ _ _ _)).2.2

/-- The paths of a twist are at the places of the strands near both ends. -/
theorem twistPath_end {r : ℝ} (h : 2 * r - 1 ≤ 1 / 6 ∨ 5 / 6 ≤ 2 * r - 1) (b : Strand k) :
    W.twistPath hε hpos hb l l' b r = b.point := by
  rw [twistPath, (W.cableExchange hε hpos hb l).twistOffset_end l' h, level_cableExchange,
    Equiv.symm_apply_apply, point_eq_re b]
  exact tubeCoord_tubeOffset_ofReal hε _

/-- **The paths of a twist make a braid.** -/
theorem isBraidPath_twistPath (hsmall : ∀ b : Strand k, b.point.re ^ 2 + ε ^ 2 < 1) :
    IsBraidPath (1 : CablePerm k) (W.twistPath hε hpos hb l l') := by
  refine ⟨fun b => ?_, fun b => ⟨twistPath_end (Or.inl (by norm_num)) b, ?_⟩,
    fun b r _ => norm_tubeCoord_lt_one hsmall (Exchange.twistOffset_mem _ _ _ _),
    fun b c r _ hc h => ?_⟩
  · refine contDiff_tubeCoord_comp ((Exchange.contDiff_twistOffset _ _ _).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)) hε fun r => ?_
    obtain ⟨h1, h2, -⟩ := tubeOffset_tubeCoord_of_mem
      ((W.cableExchange hε hpos hb l).twistOffset_mem l' (2 * r - 1) (Fintype.equivFin _ b))
    exact ⟨h1.trans_le (by nlinarith [Real.pi_pos]), h2.trans_le (by nlinarith [Real.pi_pos])⟩
  · rw [twistPath_end (Or.inr (by norm_num)) b]
    obtain ⟨i, j | j⟩ := b <;> rfl
  · have he := congrArg (tubeOffset ε) h
    rw [tubeOffset_twistPath, tubeOffset_twistPath] at he
    by_contra hne
    exact (W.cableExchange hε hpos hb l).twistOffset_ne l' _
      (by simp [cableExchange, cableParallels, hc])
      (fun e => hne ((Fintype.equivFin _).injective e)) he

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **The diagram of a twist is the shell** of a cobordism from the mirror image of the cable to
itself swept by the mirror images of the moving parallels. -/
theorem IsModelTube.exists_isShellOf_twist {T : Knot.Tube L} (hT : W.IsModelTube ε T)
    (hW : W.IsWindows η σ γ)
    (hsmall : ∀ b : Strand k, |ε * Real.arctan b.point.re| < γ / 2 ∧
      |ε * Real.arctan b.point.re| < σ / 2)
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hE : IsBraidDiagram T (W.twistPath hε hpos hb l l') E) {n₀ : ℕ}
    {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
    (e : Fin (Fintype.card (Strand k)) ≃ Fin n₀)
    (hM : ∀ a θ, Knot.mirrorMap ((W.cableParallels k hpos).winding.curve a θ) = M (e a) θ) :
    ∃ S : Knot.LinkCobordism M M, (∀ x t, (x, t) ∈ S.carrier ↔
      ∃ a θ, Knot.mirrorMap
        (((W.cableExchange hε hpos hb l).twistParallels l' t).winding.curve a θ) = x) ∧
      E.IsShellOf S := by
  set X := W.cableExchange hε hpos hb l
  set P := X.twistParallels l'
  have hX : ∀ a, |X.level a| < γ / 2 ∧ |X.level a| < σ / 2 := fun a => hsmall _
  have hemb : ∀ t, (P t).winding.IsEmbedded := fun t =>
    Parallels.isEmbedded (X.isClose_twistParallels l' t hX) hW fun a b τ hc hne => by
      rw [X.offset_twistParallels, X.offset_twistParallels]
      exact X.twistOffset_ne l' t (by rwa [(X.comp_twistParallels l' t).1] at hc) hne
  have hcurve : ∀ t, t ≤ 1 / 6 ∨ 5 / 6 ≤ t →
      (P t).winding.curve = (W.cableParallels k hpos).winding.curve := fun t ht =>
    Parallels.curve_congr (X.comp_twistParallels l' t).1 (X.comp_twistParallels l' t).2
      (funext fun a => funext fun τ => by
        rw [X.offset_twistParallels, X.twistOffset_end l' ht, level_cableExchange]
        rfl)
  let Φ := fun t => (P t).mirrorLink (hemb t)
  have hΦ : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 a p.2 :=
    Parallels.contDiff_mirror_curve P (fun t => (X.comp_twistParallels l' t).1)
      (fun t => (X.comp_twistParallels l' t).2) fun a => by
      simp only [P, X.offset_twistParallels]
      exact (X.contDiff_twistOffset l' a).comp contDiff_fst
  have hends : ∀ t, t ≤ 1 / 6 ∨ 5 / 6 ≤ t → ∀ a θ, Φ t a θ = M (e a) θ := fun t ht a θ => by
    rw [← hM, Parallels.mirrorLink_apply, hcurve t ht]
  let S := Knot.LinkCobordism.ofFamilyBetween Φ hΦ (ε := 1 / 6) (by norm_num)
    (fun t ht => Knot.Link.ext fun a θ => by
      rw [hends t (.inl ht.le), hends 0 (.inl (by norm_num))])
    (fun t ht => Knot.Link.ext fun a θ => by
      rw [hends t (.inr (by linarith)), hends 1 (.inr (by norm_num))]) e e
    (hends 0 (.inl (by norm_num))) (hends 1 (.inr (by norm_num)))
  have hS : ∀ x t, (x, t) ∈ S.carrier ↔ ∃ a θ, Knot.mirrorMap ((P t).winding.curve a θ) = x :=
    fun x t => (Knot.LinkCobordism.mem_ofFamilyBetween_iff ..).trans
      (Parallels.mem_carrier_mirrorLink_iff _ (hemb t))
  refine ⟨S, hS, hT.isShellOf_of_isBraidDiagram hE (Fintype.equivFin _).symm P ?_ S
    fun t _ x => hS x t⟩
  intro t _ a
  refine ⟨congrFun (X.comp_twistParallels l' t).1 a, ?_, fun τ => ?_⟩
  · show (((P t).dir a : ℤ) : ℝ) = _
    rw [(X.comp_twistParallels l' t).2]
    exact W.sign_cableParallels k hpos a
  · rw [tubeOffset_twistPath, X.offset_twistParallels, Equiv.apply_symm_apply,
      show 2 * ((1 + t) / 2) - 1 = t by ring]

end Winding

end Lasagna.CableBraid

end
