/-
Lemmas only: maps that are linear off the untwisted closure are straight sheets.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.PairExterior
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.PairSheets

/-!
# Straight sheets from linear maps

A map to the circle off the untwisted closure with its axis that is linear about the strands and
at the wall is straight once the tubes of the strands are turned to take up its turns along the
cycles.

## Main results

* `FloerLinks.GrigsbyNi.straight_of_linear`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Canon.Sutured Manifold3.DoubleSum
  Braid.ClosedBraid
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

variable {n : ℕ} {E : StrandFamily n} {ρ : ℝ} {τ : Fin (numCycles E.next) → ℝ × ℂ → ℂ × ℝ}

/-- The angle of a map that is linear at the wall, in the tube of the axis. -/
theorem exists_wall_angle {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s) {φ : SphereThree → ℂ} {k l : ℤ}
    (hφ : ∀ (z : ℂ) (t : ℝ), √(1 + 4 * s) < 2 * A * ‖z‖ → φ (torusProj 0 (z, t)) =
      (Circle.exp (2 * π * (k * t)) : ℂ) * (z / (‖z‖ : ℂ)) ^ l) (θ : ℝ) :
    ∃ C : ℂ, ∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ < 3 / 2 →
      φ (axisTube A s hA hs 0 (θ, w)) = C * (w / (‖w‖ : ℂ)) ^ k := by
  refine ⟨(Circle.exp θ : ℂ) ^ l, fun w h1 h2 => ?_⟩
  have hw : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have hwn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
  set t := w.arg / (2 * π)
  have ht : (Circle.exp (2 * π * t) : ℂ) = w / (‖w‖ : ℂ) := by
    rw [show 2 * π * t = w.arg by simp only [t]; field_simp, Circle.coe_exp, eq_div_iff hwn,
      mul_comm, Complex.norm_mul_exp_arg_mul_I]
  set r := (A * ‖radialShrink s w‖)⁻¹
  have hq : 0 < √(1 + s * ‖w‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hr : r = √(1 + s * ‖w‖ ^ 2) / (A * ‖w‖) := by
    simp only [r]
    rw [norm_radialShrink_eq hs, ← mul_div_assoc, inv_div]
  have hr0 : 0 < r := by
    rw [hr]
    exact div_pos hq (mul_pos hA (norm_pos_iff.2 hw))
  have hn : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
  have hb : √(1 + 4 * s) < 2 * A * ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ := by
    rw [hn, hr, mul_div_assoc', show 2 * A * √(1 + s * ‖w‖ ^ 2) / (A * ‖w‖) =
      2 * √(1 + s * ‖w‖ ^ 2) / ‖w‖ by field_simp, lt_div_iff₀ (norm_pos_iff.2 hw)]
    have h := Real.sq_sqrt (show 0 ≤ 1 + 4 * s by linarith)
    have h' := Real.sq_sqrt (show 0 ≤ 1 + s * ‖w‖ ^ 2 by positivity)
    have h4 : ‖w‖ ^ 2 < 4 := by nlinarith
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, mul_pow, h, h']
    nlinarith
  rw [axisTube_eq_torusProj A s hA hs θ hw (t := t) ht, hφ _ _ hb, hn,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr0.ne'), mul_left_comm (2 * π),
    Circle.exp_intCast_mul, Circle.coe_zpow, ht, ← Circle.coe_exp]
  ring

/-- An angle along the lifted strands is straight on the turned tubes of the single strands. -/
theorem exists_strand_straight {L : Link (𝓡 3) SphereThree (numCycles E.next + 1)}
    (X : LiftedExterior L.complement n) (hτ : IsLiftedTube E ρ τ)
    {d : Fin (numCycles E.next) → ℤ} (htube : IsStrandTube E τ d X.tube)
    (hproj : ∀ p, (∀ i t, X.tube i (t, 0) ≠ p) → (X.proj p : SphereThree) = torusProj 0 p)
    {φ : SphereThree → ℂ} {c : Fin (numCycles E.next) → ℤ} {ε : ℤ} {k : ℕ}
    (hφ : ∀ j θ, ∀ w : ℂ, w ≠ 0 → ‖w‖ < 2 → φ (torusProj 0 (τ j (θ, w))) =
      (Circle.exp (c j * θ) : ℂ) * (w / (‖w‖ : ℂ)) ^ ε)
    (hc : ∀ j, c j + ε * d j = k * Function.minimalPeriod E.next (cycleMin E.next j))
    (i : Fin n) :
    ∃ α : ℝ, ∀ s : ℝ, ∀ w : ℂ, |‖w‖ - 1| < 1 / 2 → φ (X.proj (X.tube i (s, w)) : SphereThree) =
      (Circle.exp (2 * π * (k * s + α)) : ℂ) * (w / (‖w‖ : ℂ)) ^ ε := by
  obtain ⟨j, e, -, ht⟩ := htube.exists_eq i
  refine ⟨k * e, fun s w hw => ?_⟩
  have hwb := abs_lt.1 hw
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith [hwb.1])
  have hcore : ∀ i' t, X.tube i' (t, 0) ≠ X.tube i (s, w) := fun i' t h =>
    hw0 (congrArg Prod.snd (htube.injective hτ i' i _ _ h).2).symm
  rw [hproj _ hcore, ht, sub_eq_add_neg, ← Int.cast_neg, torusProj_add_int]
  set P : ℝ := (Function.minimalPeriod E.next (cycleMin E.next j) : ℝ) with hP
  have hP0 : P ≠ 0 := Nat.cast_ne_zero.2 (minimalPeriod_pos E.next _).ne'
  set θ := 2 * π / P * (s + e)
  set u : Circle := Circle.exp (d j * θ)
  rw [hφ j θ _ (mul_ne_zero (Circle.coe_ne_zero u) hw0)
    (by rw [norm_mul, Circle.norm_coe, one_mul]; linarith [hwb.2]), norm_mul, Circle.norm_coe,
    one_mul, mul_div_assoc, mul_zpow, ← mul_assoc, ← Circle.coe_zpow, ← Circle.coe_mul,
    ← Circle.exp_intCast_mul, ← Circle.exp_add]
  congr 3
  have h : (c j : ℝ) + ε * d j = k * P := by rw [hP]; exact_mod_cast hc j
  have hθ : (k : ℝ) * P * θ = 2 * π * (k * (s + e)) := by
    simp only [θ]
    field_simp
  linear_combination θ * h + hθ

/-- Common tubes of the untwisted closure with its axis inside the unit solid torus, with a piece
for their exterior. -/
theorem exists_baseTubes (E : StrandFamily n) :
    ∃ (ρ : ℝ) (τ : Fin (numCycles E.next) → ℝ × ℂ → ℂ × ℝ) (A s : ℝ) (hA : 0 < A) (hs : 0 ≤ s)
      (L₀ : Link (𝓡 3) SphereThree (numCycles E.next + 1)) (T₀ : Tube L₀) (P : Piece SphereThree),
      IsLiftedTube E ρ τ ∧ A * ρ ≤ √s ∧ 1 + s < A ^ 2 ∧ IsTwistedClosure E 0 false L₀ ∧
      (∀ θ w, T₀ 0 (θ, w) = axisTube A s hA hs 0 (θ, w)) ∧
      (∀ j p, T₀ j.succ p = torusProj 0 (τ j p)) ∧
      P.side = (⋃ i, T₀.circleTube i '' (univ ×ˢ ball 0 1))ᶜ ∧
      (∀ i z, ∀ w : ℂ, ‖w‖ < 2 → P.height (T₀.circleTube i (z, w)) = ‖w‖ ^ 2 - 1) ∧
      ∀ x, (∀ i, x ∉ T₀.circleTube i '' (univ ×ˢ ball 0 2)) → 1 ≤ P.height x := by
  obtain ⟨ρ, hρ0, hρ1, τ, hτ⟩ := exists_isLiftedTube E
  set A := 1 / (1 - ρ) + 1
  have h1ρ : 0 < 1 - ρ := by linarith
  have hA : 0 < A := by positivity
  set s := ρ ^ 2 * A ^ 2
  have hs : 0 ≤ s := by positivity
  have hAρ : A * ρ ≤ √s := (Real.le_sqrt (by positivity) hs).2 (by simp only [s]; ring_nf; rfl)
  have hR : 1 + s < A ^ 2 := by
    have h2 : 1 < A * (1 - ρ) := by
      have : 1 / (1 - ρ) * (1 - ρ) = 1 := div_mul_cancel₀ _ h1ρ.ne'
      nlinarith
    nlinarith [mul_pos hA hρ0, mul_lt_mul_of_pos_left h2 (zero_lt_one.trans h2)]
  obtain ⟨L₀, T₀, hL₀, -, hT₀, hT₀s⟩ := exists_twistedTube hτ A s hA hs hAρ 0 false
  simp only [cond_false] at hT₀
  obtain ⟨P, hPside, hPh, hPfar, -, -⟩ := Detection.exists_exteriorPiece T₀
  exact ⟨ρ, τ, A, s, hA, hs, L₀, T₀, P, hτ, hAρ, hR, hL₀, hT₀, hT₀s, hPside, hPh, hPfar⟩

/-- **A linear map off the untwisted closure is straight** on tubes of the strands whose turns
take up its own: it is a sheet of the lifted exterior, with the Euler bound of its value one. -/
theorem straight_of_linear (hτ : IsLiftedTube E ρ τ) {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s)
    (hρ : A * ρ ≤ √s) {L₀ : Link (𝓡 3) SphereThree (numCycles E.next + 1)}
    (T₀ : Tube L₀) (hT₀ : ∀ θ w, T₀ 0 (θ, w) = axisTube A s hA hs 0 (θ, w))
    (hT₀s : ∀ j p, T₀ j.succ p = torusProj 0 (τ j p)) {P : Piece SphereThree}
    (hPside : P.side = (⋃ i, T₀.circleTube i '' (univ ×ˢ ball 0 1))ᶜ)
    (hPh : ∀ i z, ∀ w : ℂ, ‖w‖ < 2 → P.height (T₀.circleTube i (z, w)) = ‖w‖ ^ 2 - 1)
    (hPfar : ∀ x, (∀ i, x ∉ T₀.circleTube i '' (univ ×ˢ ball 0 2)) → 1 ≤ P.height x)
    (X : LiftedExterior L₀.complement n) {d : Fin (numCycles E.next) → ℤ}
    (htube : IsStrandTube E τ d X.tube) (hXR : X.radius = √(1 + s) / A)
    (hXs : ∀ x, X.side x = P.height (x : SphereThree))
    (hXp : ∀ p, (∀ i t, X.tube i (t, 0) ≠ p) → (X.proj p : SphereThree) = torusProj 0 p)
    {f : SphereThree → ℂ} (hfs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ f (L₀.complement : Set SphereThree))
    (hfn : ∀ x ∈ (L₀.complement : Set SphereThree), ‖f x‖ = 1)
    {c : Fin (numCycles E.next) → ℤ} {ε : ℤ} {k : ℕ} (hε : ε ≠ 0) (hk : k ≠ 0)
    (hfj : ∀ j θ, ∀ w : ℂ, w ≠ 0 → ‖w‖ < 2 → f (torusProj 0 (τ j (θ, w))) =
      (Circle.exp (c j * θ) : ℂ) * (w / (‖w‖ : ℂ)) ^ ε)
    (hfw : ∀ (z : ℂ) (t : ℝ), √(1 + 4 * s) < 2 * A * ‖z‖ → f (torusProj 0 (z, t)) =
      (Circle.exp (2 * π * (((k : ℤ) : ℝ) * t)) : ℂ) * (z / (‖z‖ : ℂ)) ^ (ε * n))
    (hd : ∀ j, c j + ε * d j = k * Function.minimalPeriod E.next (cycleMin E.next j))
    (hfr : ∀ x ∈ (⋃ i, T₀.circleTube i '' (univ ×ˢ ball 0 1))ᶜ, f x = 1 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (f y).im) x ≠ 0) {m : ℕ}
    (hm : EulerBound {x | x ∈ (⋃ i, T₀.circleTube i '' (univ ×ˢ ball 0 1))ᶜ ∧ f x = 1} m) :
    X.IsStraight (fun x => f (x : SphereThree)) k ε ∧
      IsSideSheet X.side (fun x => f (x : SphereThree)) ∧
      EulerBound (sheet X.side fun x => f (x : SphereThree)) m := by
  have hsideX : X.side = fun x : L₀.complement => P.height (x : SphereThree) := funext hXs
  have hsheet : IsSideSheet X.side fun x => f (x : SphereThree) := by
    have hedge : ∀ x, P.height x = 0 → ∃ i θ, ∃ w : ℂ, ‖w‖ = 1 ∧ T₀ i (θ, w) = x := fun x h => by
      obtain ⟨i, θ, w, hw, he⟩ := (mem_iUnion_circleTube_image_iff T₀).1
        ((height_eq_zero_iff T₀ hPh hPfar x).1 h)
      exact ⟨i, θ, w, hw, he⟩
    rw [hsideX]
    refine isSideSheet_of_angle T₀ hPside hPh hedge (hsideX ▸ X.isCompactSide) hfs hfn hfr
      (Fin.cases ⟨(k : ℤ), Int.natCast_ne_zero.2 hk, fun θ => ?_⟩
        fun j => ⟨ε, hε, fun θ => ⟨_, fun w h1 h2 => by
          rw [hT₀s]
          exact hfj j θ w (norm_pos_iff.1 (by linarith)) (by linarith)⟩⟩)
    obtain ⟨C, hC⟩ := exists_wall_angle hA hs hfw θ
    exact ⟨C, fun w h1 h2 => by rw [hT₀]; exact hC w h1 h2⟩
  refine ⟨⟨⟨1 / 2, one_half_pos, exists_strand_straight X hτ htube hXp hfj hd⟩,
    ⟨√(1 + s) / A - √(1 + 4 * s) / (2 * A), ?_, 0, fun z t hz => ?_⟩⟩, hsheet, ?_⟩
  · have h : √(1 + 4 * s) < 2 * √(1 + s) := by
      rw [show 2 * √(1 + s) = √(2 ^ 2 * (1 + s)) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    refine sub_pos.2 ?_
    rw [div_lt_div_iff₀ (by positivity) hA]
    nlinarith
  · have hlow : √(1 + 4 * s) / (2 * A) < ‖z‖ := by
      have := (abs_lt.1 hz).1
      rw [hXR] at this
      linarith
    have hb : √(1 + 4 * s) < 2 * A * ‖z‖ := by
      have := (div_lt_iff₀ (show (0 : ℝ) < 2 * A by linarith)).1 hlow
      linarith
    have hρz : ρ < ‖z‖ := by
      have h1 : 2 * √s ≤ √(1 + 4 * s) :=
        (Real.le_sqrt (by positivity) (by positivity)).2 (by rw [mul_pow, Real.sq_sqrt hs]; linarith)
      exact lt_of_mul_lt_mul_left (show A * ρ < A * ‖z‖ by linarith) hA.le
    rw [hXp (z, t) fun i r h => lt_irrefl ρ (hρz.trans (by
      simpa [h] using htube.norm_lt hτ i (r, 0))), hfw z t hb]
    simp
  · refine eulerBound_of_val hsheet.isCompact_sheet ?_
    convert hm using 1
    rw [hsideX, ← hPside]
    ext x
    refine ⟨fun ⟨y, hy, he⟩ => he ▸ hy, fun hx => ⟨⟨x, ?_⟩, hx, rfl⟩⟩
    refine (Link.mem_complement _ x).2 fun i θ h => ?_
    have hx1 := hx.1
    rw [hPside] at hx1
    exact hx1 ((mem_iUnion_circleTube_image_iff T₀).2
      ⟨i, θ, 0, mem_ball_self one_pos, (T₀.core i θ).trans h⟩)

end FloerLinks.GrigsbyNi

end
