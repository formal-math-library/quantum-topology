/-
The loop of a closed braid, at rest and lifted near the angle zero.
-/
import Canon.Lemmas.Braid.ClosedBraid.Reads
import Canon.Lemmas.Braid.ConfLoop.Jump
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A closed braid at rest near the angle zero

The loop of the closed braid of a word is deformed near the full turns so that there every strand
rests in its slot at height `0`.  The slots outside the distance `a` are then lifted to the height
`m + 2`, through a shear of the half-plane that only acts where the strands rest.

## Main definitions and results

* `FloerLinks.GrigsbyNi.plateau`, `slotLevel`, `liftLevel`: the profiles.
* `FloerLinks.GrigsbyNi.IsRestingLoop`: a loop at rest in its slots near the full turns.
* `FloerLinks.GrigsbyNi.exists_isRestingLoop`: the deformed loop of a closed braid.
* `FloerLinks.GrigsbyNi.liftHeight`: the lifted heights.
-/

noncomputable section

open Braid Braid.ClosedBraid Real
open scoped ContDiff

namespace FloerLinks.GrigsbyNi

/-! ### Profiles -/

/-- The periodic bump that vanishes where the cosine is at most `c` and is `1` where it is at
least `c'`. -/
def plateau (c c' θ : ℝ) : ℝ := smoothTransition ((cos θ - c) / (c' - c))

/-- The distance of the slot next to `r`, for `r` near one of the slots `1, …, m`. -/
def slotLevel (m : ℕ) (r : ℝ) : ℝ :=
  1 + ∑ j ∈ Finset.range (m - 1), smoothTransition (2 * (r - (j + 1)) - 1 / 2)

/-- The share of the lift at the distance `r`: none inside `a`, all outside. -/
def liftLevel (a r : ℝ) : ℝ := smoothTransition (2 * (r - a) + 1 / 2)

/-- The bump is smooth. -/
theorem contDiff_plateau (c c' : ℝ) : ContDiff ℝ ∞ (plateau c c') :=
  smoothTransition.contDiff.comp ((contDiff_cos.sub contDiff_const).div_const _)

/-- The bump is periodic. -/
theorem plateau_add_two_pi (c c' θ : ℝ) : plateau c c' (θ + 2 * π) = plateau c c' θ := by
  simp only [plateau, cos_add_two_pi]

/-- The bump has values in the unit interval. -/
theorem plateau_mem (c c' θ : ℝ) : plateau c c' θ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The bump vanishes where the cosine is at most `c`. -/
theorem plateau_of_le {c c' θ : ℝ} (h : c ≤ c') (hθ : cos θ ≤ c) : plateau c c' θ = 0 :=
  smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The bump is `1` where the cosine is at least `c'`. -/
theorem plateau_of_ge {c c' θ : ℝ} (h : c < c') (hθ : c' ≤ cos θ) : plateau c c' θ = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The slot distance is smooth. -/
theorem contDiff_slotLevel (m : ℕ) : ContDiff ℝ ∞ (slotLevel m) :=
  contDiff_const.add (ContDiff.sum fun _ _ => smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const))

/-- Near a slot the slot distance is that of the slot. -/
theorem slotLevel_of_near {m : ℕ} {k : Fin m} {r : ℝ}
    (h : |r - ((m : ℝ) - (k : ℕ))| ≤ 1 / 4) : slotLevel m r = (m : ℝ) - (k : ℕ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hk := k.isLt
  have hterm : ∀ j ∈ Finset.range (m - 1), smoothTransition (2 * (r - (j + 1)) - 1 / 2) =
      if j + 1 + (k : ℕ) < m then (1 : ℝ) else 0 := by
    intro j _
    split_ifs with hj
    · have : ((j : ℝ) + 1 + (k : ℕ)) + 1 ≤ m := by exact_mod_cast hj
      exact smoothTransition.one_of_one_le (by linarith)
    · have : (m : ℝ) ≤ (j : ℝ) + 1 + (k : ℕ) := by exact_mod_cast not_lt.1 hj
      exact smoothTransition.zero_of_nonpos (by linarith)
  rw [slotLevel, Finset.sum_congr rfl hterm, Finset.sum_boole,
    show (Finset.range (m - 1)).filter (fun j => j + 1 + (k : ℕ) < m) =
      Finset.range (m - 1 - k) from by ext j; simp; omega, Finset.card_range]
  push_cast [Nat.cast_sub (show (k : ℕ) ≤ m - 1 by omega), Nat.cast_sub (show 1 ≤ m by omega)]
  ring

/-- The share of the lift is smooth. -/
theorem contDiff_liftLevel (a : ℝ) : ContDiff ℝ ∞ (liftLevel a) :=
  smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add
    contDiff_const)

/-- Outside `a` the lift is whole. -/
theorem liftLevel_of_ge {a r : ℝ} (h : a + 1 / 4 ≤ r) : liftLevel a r = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- Inside `a` there is no lift. -/
theorem liftLevel_of_le {a r : ℝ} (h : r ≤ a - 1 / 4) : liftLevel a r = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-! ### Angles near a full turn -/

/-- An angle whose cosine is at least that of `δ` is closer than `δ` to a full turn. -/
theorem exists_int_mul_add_of_cos_le {δ θ : ℝ} (hδ : 0 ≤ δ) (h : cos δ ≤ cos θ) :
    ∃ (q : ℤ) (φ : ℝ), θ = φ + q * (2 * π) ∧ |φ| ≤ δ := by
  obtain ⟨q, φ, ⟨h0, h2⟩, rfl⟩ := exists_int_mul_add_mem_Ico θ
  rw [cos_add_int_mul_two_pi] at h
  rcases le_or_gt φ π with hφ | hφ
  · refine ⟨q, φ, rfl, ?_⟩
    rw [abs_of_nonneg h0]
    by_contra hlt
    exact absurd h (not_le.2 (cos_lt_cos_of_nonneg_of_le_pi hδ hφ (not_le.1 hlt)))
  · refine ⟨q + 1, φ - 2 * π, by push_cast; ring, ?_⟩
    rw [abs_of_neg (by linarith)]
    by_contra hlt
    rw [← cos_two_pi_sub φ] at h
    exact absurd h (not_le.2 (cos_lt_cos_of_nonneg_of_le_pi hδ (by linarith)
      (by linarith [not_le.1 hlt])))

/-- Near the angle zero the cosine is at least that of the bound. -/
theorem cos_le_cos_of_abs_le {δ φ : ℝ} (hδ : δ ≤ π) (h : |φ| ≤ δ) : cos δ ≤ cos φ := by
  rw [← cos_abs φ]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hδ h

/-- A word read over an interval is read over every slightly smaller interval. -/
theorem exists_readsOn_shrink {A : Type*} {N : ℕ} {r z : A → ℝ → ℝ} :
    ∀ {w : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N} {α β : ℝ}, ReadsOn r z w e α β →
      ∃ η > 0, ∀ α' ∈ Set.Icc α (α + η), ∀ β' ∈ Set.Icc (β - η) β, ReadsOn r z w e α' β'
  | [], _, α, β, h => by
    refine ⟨(β - α) / 3, by linarith [h.1], fun α' hα β' hβ => ⟨?_, h.2.mono hα.1 hβ.2⟩⟩
    linarith [hα.2, hβ.1, h.1]
  | _ :: _, _, α, β, ⟨t, s, h1, h2, h3, h4, h5, h6⟩ => by
    obtain ⟨η, hη, h⟩ := exists_readsOn_shrink h6
    refine ⟨min η (min ((t - α) / 2) ((β - s) / 2)),
      lt_min hη (lt_min (by linarith) (by linarith)), fun α' hα β' hβ => ?_⟩
    have e1 := min_le_left η (min ((t - α) / 2) ((β - s) / 2))
    have e2 : min η (min ((t - α) / 2) ((β - s) / 2)) ≤ (t - α) / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have e3 : min η (min ((t - α) / 2) ((β - s) / 2)) ≤ (β - s) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨t, s, by linarith [hα.2], h2, by linarith [hβ.1], h4.mono hα.1 le_rfl, h5,
      h s ⟨le_rfl, by linarith⟩ β' ⟨by linarith [hβ.1], hβ.2⟩⟩

/-! ### The resting loop -/

variable {m : ℕ}

/-- A loop of configurations on `m` strands that stays at the distances and heights of a closed
braid and rests in the slots at height `0` where the cosine of the angle is at least `cos θ₀`. -/
structure IsRestingLoop (σ : Equiv.Perm (Fin m)) (θ₀ : ℝ) (r z : Fin m → ℝ → ℝ) : Prop where
  /-- It is a loop of configurations. -/
  conf : IsConfLoop σ r z
  /-- The angle is small. -/
  angle : θ₀ ∈ Set.Ioc (0 : ℝ) 1
  /-- The strands stay out of the disc of radius `1`. -/
  one_le : ∀ k θ, 1 ≤ r k θ
  /-- The strands stay in the disc of radius `m`. -/
  le_nat : ∀ k θ, r k θ ≤ m
  /-- The strands stay in the slab of thickness `1`. -/
  abs_le : ∀ k θ, |z k θ| ≤ 1 / 2
  /-- Near the angle `0` each strand rests in its slot. -/
  rest : ∀ k φ, |φ| ≤ θ₀ → r k φ = (m : ℝ) - (k : ℕ) ∧ z k φ = 0

/-- At an angle near a full turn a strand rests in a slot. -/
theorem IsRestingLoop.exists_slot {σ : Equiv.Perm (Fin m)} {θ₀ : ℝ} {r z : Fin m → ℝ → ℝ}
    (h : IsRestingLoop σ θ₀ r z) (k : Fin m) {θ : ℝ} (hθ : cos θ₀ ≤ cos θ) :
    ∃ j : Fin m, r k θ = (m : ℝ) - (j : ℕ) ∧ z k θ = 0 := by
  obtain ⟨q, φ, rfl, hφ⟩ := exists_int_mul_add_of_cos_le h.angle.1.le hθ
  exact ⟨(σ ^ q) k, by rw [h.conf.shift_r_int, h.conf.shift_z_int]; exact h.rest _ _ hφ⟩

/-- The deformed radii. -/
def restRadius (w : List (Fin (m - 1) × Bool)) (c c' : ℝ) (k : Fin m) (θ : ℝ) : ℝ :=
  (strandPos w k θ).1 +
    plateau c c' θ * (slotLevel m (strandPos w k θ).1 - (strandPos w k θ).1)

/-- The deformed heights. -/
def restHeight (w : List (Fin (m - 1) × Bool)) (c c' : ℝ) (k : Fin m) (θ : ℝ) : ℝ :=
  (1 - plateau c c' θ) * (strandPos w k θ).2

/-- **The resting loop.**  The loop of a closed braid is homotopic to a resting loop that reads
the word between the rests, by a homotopy in which at the full turns the strands keep their
slots. -/
theorem exists_isRestingLoop (w : List (Fin (m - 1) × Bool)) :
    ∃ (θ₀ : ℝ) (r z : Fin m → ℝ → ℝ), IsRestingLoop (strandPerm w) θ₀ r z ∧
      (∀ k θ, cos θ = 1 → r k θ = (strandPos w k θ).1) ∧
      (∀ θ a b, a ≠ b →
        0 < ((strandPos w a θ).1 - (strandPos w b θ).1) * (r a θ - r b θ) ∨
          0 < ((strandPos w a θ).2 - (strandPos w b θ).2) * (z a θ - z b θ)) ∧
      ReadsOn r z w (Equiv.refl (Fin m)) θ₀ (2 * π - θ₀) := by
  have hc := isConfLoop_strandPos w
  obtain ⟨η₁, hη₁, hmod⟩ := hc.exists_modulus (ε := 1 / 4) (by norm_num)
  obtain ⟨η₂, hη₂, hshrink⟩ := exists_readsOn_shrink (readsOn_strandPos w)
  set δ := min (min η₁ η₂) 1 with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hη₁ hη₂) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδη₁ : δ ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδη₂ : δ ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hπ := Real.pi_gt_three
  set c := cos δ
  set c' := cos (δ / 2)
  have hcc : c < c' := cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hnear : ∀ k θ, c ≤ cos θ → ∃ (q : ℤ) (φ : ℝ), θ = φ + q * (2 * π) ∧ |φ| ≤ δ ∧
      |(strandPos w k θ).1 - ((m : ℝ) - (((strandPerm w ^ q) k : Fin m) : ℕ))| < 1 / 4 := by
    intro k θ hθ
    obtain ⟨q, φ, rfl, hφ⟩ := exists_int_mul_add_of_cos_le hδ0.le hθ
    refine ⟨q, φ, rfl, hφ, ?_⟩
    have h := (hmod ((strandPerm w ^ q) k) φ 0 (by simpa using hφ.trans hδη₁)).1
    rw [hc.shift_r_int q k φ]
    simpa [strandPos_zero] using h
  have hslot : ∀ k θ, c ≤ cos θ → ∃ j : Fin m,
      |(strandPos w k θ).1 - ((m : ℝ) - (j : ℕ))| < 1 / 4 ∧
        slotLevel m (strandPos w k θ).1 = (m : ℝ) - (j : ℕ) := fun k θ hθ => by
    obtain ⟨q, φ, -, -, h⟩ := hnear k θ hθ
    exact ⟨_, h, slotLevel_of_near h.le⟩
  have hmem : ∀ k θ, 1 ≤ restRadius w c c' k θ ∧ restRadius w c c' k θ ≤ m := fun k θ => by
    have h1 : 1 ≤ (strandPos w k θ).1 := one_le_strandPos_fst w k θ
    have h2 : (strandPos w k θ).1 ≤ m := by
      have := (strand_re_mem w ((strandPerm w ^ ⌊θ / (2 * π)⌋) k)
        (w.length * Int.fract (θ / (2 * π)))).1
      simp only [strandPos, pagePos]
      linarith
    rcases le_or_gt (cos θ) c with hθ | hθ
    · simp [restRadius, plateau_of_le hcc.le hθ, h1, h2]
    · obtain ⟨j, -, hj⟩ := hslot k θ hθ.le
      have hj1 : ((j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
      have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      obtain ⟨hP0, hP1⟩ := plateau_mem c c' θ
      rw [restRadius, hj]
      constructor <;> nlinarith
  have hrest : ∀ k φ, |φ| ≤ δ / 2 →
      restRadius w c c' k φ = (m : ℝ) - (k : ℕ) ∧ restHeight w c c' k φ = 0 := fun k φ hφ => by
    have h1 : c' ≤ cos φ := cos_le_cos_of_abs_le (by linarith) hφ
    have h2 := (hmod k φ 0 (by rw [sub_zero]; linarith)).1
    simp only [strandPos_zero] at h2
    simp [restRadius, restHeight, plateau_of_ge hcc h1, slotLevel_of_near h2.le]
  have hsr : ∀ k θ, restRadius w c c' k (θ + 2 * π) = restRadius w c c' (strandPerm w k) θ :=
    fun k θ => by simp only [restRadius, plateau_add_two_pi, strandPos_add_two_pi]
  have hsz : ∀ k θ, restHeight w c c' k (θ + 2 * π) = restHeight w c c' (strandPerm w k) θ :=
    fun k θ => by simp only [restHeight, plateau_add_two_pi, strandPos_add_two_pi]
  have hpat : ∀ θ a b, a ≠ b →
      0 < ((strandPos w a θ).1 - (strandPos w b θ).1) *
          (restRadius w c c' a θ - restRadius w c c' b θ) ∨
        0 < ((strandPos w a θ).2 - (strandPos w b θ).2) *
          (restHeight w c c' a θ - restHeight w c c' b θ) := by
    intro θ a b hab
    rcases le_or_gt (cos θ) c with hθ | hθ
    · simp only [restRadius, restHeight, plateau_of_le hcc.le hθ, zero_mul, add_zero, sub_zero,
        one_mul]
      rcases hc.ne_or_ne θ hab with h | h
      · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 h))
      · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h))
    · refine Or.inl ?_
      obtain ⟨q, φ, hq, hφ, ha⟩ := hnear a θ hθ.le
      have hb := (hmod ((strandPerm w ^ q) b) φ 0 (by simpa using hφ.trans hδη₁)).1
      simp only [strandPos_zero] at hb
      have hb' := hc.shift_r_int q b φ
      simp only [← hq] at hb'
      rw [← hb'] at hb
      have hne : ((strandPerm w ^ q) a : ℕ) ≠ ((strandPerm w ^ q) b : ℕ) := fun h =>
        hab ((strandPerm w ^ q).injective (Fin.ext h))
      rw [restRadius, restRadius, slotLevel_of_near ha.le, slotLevel_of_near hb.le]
      obtain ⟨a1, a2⟩ := abs_lt.1 ha
      obtain ⟨b1, b2⟩ := abs_lt.1 hb
      obtain ⟨hP0, hP1⟩ := plateau_mem c c' θ
      rcases hne.lt_or_gt with h | h
      · have : (((strandPerm w ^ q) a : ℕ) : ℝ) + 1 ≤ ((strandPerm w ^ q) b : ℕ) := by
          exact_mod_cast h
        exact mul_pos (by linarith) (by nlinarith)
      · have : (((strandPerm w ^ q) b : ℕ) : ℝ) + 1 ≤ ((strandPerm w ^ q) a : ℕ) := by
          exact_mod_cast h
        exact mul_pos_of_neg_of_neg (by linarith) (by nlinarith)
  have hconf : IsConfLoop (strandPerm w) (restRadius w c c') (restHeight w c c') :=
    hc.of_pattern
      (fun k => (hc.contDiff_r k).add ((contDiff_plateau c c').mul
        (((contDiff_slotLevel m).comp (hc.contDiff_r k)).sub (hc.contDiff_r k))))
      (fun k => (contDiff_const.sub (contDiff_plateau c c')).mul (hc.contDiff_z k))
      (fun k θ => lt_of_lt_of_le one_pos (hmem k θ).1) hsr hsz hpat
  have habs : ∀ k θ, |restHeight w c c' k θ| ≤ 1 / 2 := fun k θ => by
    obtain ⟨hP0, hP1⟩ := plateau_mem c c' θ
    have h1 : |(strandPos w k θ).2| ≤ 1 / 2 := by
      simp only [strandPos, pagePos, abs_neg]
      exact strand_abs_im_le _ _ _
    rw [restHeight, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - plateau c c' θ)]
    nlinarith [abs_nonneg (strandPos w k θ).2]
  refine ⟨δ / 2, restRadius w c c', restHeight w c c',
    ⟨hconf, ⟨by linarith, by linarith⟩, fun k θ => (hmem k θ).1, fun k θ => (hmem k θ).2, habs,
      hrest⟩, fun k θ hθ => ?_, hpat, ?_⟩
  · obtain ⟨q, φ, rfl, hφ⟩ := exists_int_mul_add_of_cos_le (θ := θ) (le_refl (0 : ℝ))
      (by rw [cos_zero, hθ])
    have hφ0 : φ = 0 := abs_nonpos_iff.1 hφ
    subst hφ0
    rw [hconf.shift_r_int, (hrest _ 0 (by simpa using by linarith)).1,
      hc.shift_r_int q k 0, strandPos_zero]
  -- the reading between the rests
  · have hidle : IdleOn (restRadius w c c') (Equiv.refl (Fin m)) (δ / 2) δ := by
      intro θ hθ a b hab
      have h1 : c ≤ cos θ := cos_le_cos_of_abs_le (by linarith)
        (by rw [abs_of_nonneg (by linarith [hθ.1])]; exact hθ.2)
      have ha := (hmod a θ 0 (by rw [sub_zero, abs_of_nonneg (by linarith [hθ.1])]
                                 linarith [hθ.2])).1
      have hb := (hmod b θ 0 (by rw [sub_zero, abs_of_nonneg (by linarith [hθ.1])]
                                 linarith [hθ.2])).1
      simp only [strandPos_zero] at ha hb
      simp only [restRadius, slotLevel_of_near ha.le, slotLevel_of_near hb.le]
      obtain ⟨a1, a2⟩ := abs_lt.1 ha
      obtain ⟨b1, b2⟩ := abs_lt.1 hb
      obtain ⟨hP0, hP1⟩ := plateau_mem c c' θ
      have : ((a : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by exact_mod_cast hab
      nlinarith
    have hmid : ReadsOn (restRadius w c c') (restHeight w c c') w (Equiv.refl (Fin m)) δ
        (2 * π - δ) := by
      have h := hshrink δ ⟨hδ0.le, by linarith⟩ (2 * π - δ) ⟨by linarith, by linarith⟩
      have hcos : ∀ θ ∈ Set.Icc δ (2 * π - δ), plateau c c' θ = 0 := fun θ hθ => by
        refine plateau_of_le hcc.le ?_
        rcases le_total θ π with hle | hle
        · exact cos_le_cos_of_nonneg_of_le_pi hδ0.le hle hθ.1
        · rw [← cos_two_pi_sub θ]
          exact cos_le_cos_of_nonneg_of_le_pi hδ0.le (by linarith) (by linarith [hθ.2])
      refine h.congr (fun θ hθ k => ?_) fun θ hθ k => ?_
      · simp [restRadius, hcos θ hθ]
      · simp [restHeight, hcos θ hθ]
    refine (hmid.extend_left (by linarith) hidle).extend_right (by linarith) ?_
    intro θ hθ a b hab
    have hperm : ∀ k, slotsAfter w (Equiv.refl (Fin m)) k = strandPerm w k := fun k =>
      ((readsOn_strandPos w).monodromy_eq hc k).symm
    have key : ∀ k, |(strandPos w k θ).1 - ((m : ℝ) - (strandPerm w k : ℕ))| < 1 / 4 := fun k => by
      have h := (hmod (strandPerm w k) (θ - 2 * π) 0 (by
        rw [sub_zero, abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.1])).1
      have e := strandPos_add_two_pi w k (θ - 2 * π)
      rw [sub_add_cancel] at e
      simpa [← e, strandPos_zero] using h
    obtain ⟨a1, a2⟩ := abs_lt.1 (key a)
    obtain ⟨b1, b2⟩ := abs_lt.1 (key b)
    simp only [restRadius, slotLevel_of_near (key a).le, slotLevel_of_near (key b).le]
    obtain ⟨hP0, hP1⟩ := plateau_mem c c' θ
    have : ((strandPerm w a : ℕ) : ℝ) + 1 ≤ (strandPerm w b : ℕ) := by
      rw [hperm, hperm] at hab
      exact_mod_cast hab
    nlinarith

/-- The heights with the slots outside the distance `a` lifted to `D` near the full turns. -/
def liftHeight (a D θ₀ : ℝ) (r z : Fin m → ℝ → ℝ) (k : Fin m) (θ : ℝ) : ℝ :=
  z k θ + D * (plateau (cos θ₀) (cos (θ₀ / 2)) θ * liftLevel a (r k θ))

end FloerLinks.GrigsbyNi
