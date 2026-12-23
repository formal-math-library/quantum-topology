/-
A kink in a strand that rests next to the axis, with the change of angle onto the longer strand.
-/
import Canon.Lemmas.Braid.ConfLoop.Destabilise
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Section
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A kinked loop

Let a strand of a loop of configurations rest at the radius `3/2` between the angles `2` and `4`,
the others being farther from the axis there.  It is brought down to the radius `1/2` along an arc
on which its height is strictly monotone.  Turning this arc once more about the axis gives the
loop with a new strand.  The change of angle from the first loop onto the second is explicit, so
that the two can be joined by segments.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_kinkedLoop`: the two loops and the change of angle.
-/

open Set Function
open Braid FieldTheoryResults.Orbifold
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {n : ℕ}

/-- The radius of a strand going in to `1/2` before the angle `14/5`, and that of one leaving the
axis after `16/5`, with their bounds. -/
theorem kinkRadius_spec (θ : ℝ) :
    let ain := 3 / 2 - step (11 / 5) (14 / 5) θ
    let aout := 1 / 2 + step (16 / 5) (19 / 5) θ
    ((θ ≤ 11 / 5 → ain = 3 / 2) ∧ (14 / 5 ≤ θ → ain = 1 / 2) ∧ (θ < 14 / 5 → 1 / 2 < ain) ∧
        1 / 2 ≤ ain ∧ ain ≤ 3 / 2) ∧
      (θ ≤ 16 / 5 → aout = 1 / 2) ∧ (19 / 5 ≤ θ → aout = 3 / 2) ∧ (16 / 5 < θ → 1 / 2 < aout) ∧
        1 / 2 ≤ aout ∧ aout ≤ 3 / 2 := by
  have a0 := step_nonneg (11 / 5) (14 / 5) θ
  have a1 := step_le_one (11 / 5) (14 / 5) θ
  have b0 := step_nonneg (16 / 5) (19 / 5) θ
  have b1 := step_le_one (16 / 5) (19 / 5) θ
  refine ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_, by linarith, by linarith⟩,
    fun h => ?_, fun h => ?_, fun h => ?_, by linarith, by linarith⟩
  · rw [step_of_le (by norm_num) h]; norm_num
  · rw [step_of_ge (by norm_num) h]; norm_num
  · have : step (11 / 5) (14 / 5) θ < 1 := Real.smoothTransition.lt_one_of_lt_one (by
      rw [div_lt_one (by norm_num)]; linarith)
    linarith
  · rw [step_of_le (by norm_num) h]; norm_num
  · rw [step_of_ge (by norm_num) h]; norm_num
  · have : 0 < step (16 / 5) (19 / 5) θ := Real.smoothTransition.pos_of_pos
      (div_pos (by linarith) (by norm_num))
    linarith

/-- **The kinked loop.**  `r₁`, `z₁` is the loop with the arc, `r'`, `z'` the one with the kink
and the new strand `none`, and `Ψ` takes the angle on the first to that on the second. -/
theorem exists_kinkedLoop {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} (hc : IsConfLoop π r z)
    (k : Fin n) (b : Bool) (hlow : ∀ j θ, 3 / 2 ≤ r j θ)
    (hwin : ∀ θ ∈ Icc (2 : ℝ) 4, r k θ = 3 / 2 ∧ z k θ = 1 ∧ ∀ j, j ≠ k → 2 ≤ r j θ) :
    ∃ (π' : Equiv.Perm (Option (Fin n))) (r₁ z₁ : Fin n → ℝ → ℝ)
      (r' z' : Option (Fin n) → ℝ → ℝ) (Ψ : Fin n → ℝ → ℝ),
      π' (some k) = none ∧ Equiv.removeNone π' = π ∧ IsConfLoop π' r' z' ∧
      (∀ S : Set (ℝ × ℝ), (∀ j, (r j 0, z j 0) ∉ S) → RestHomotopic S π r z r₁ z₁) ∧
      (∀ θ, |θ| ≤ 2 → r' none θ = 1 / 2 ∧ ∀ j, r₁ j θ = r j θ ∧ z₁ j θ = z j θ ∧
        r' (some j) θ = r j θ ∧ z' (some j) θ = z j θ) ∧
      (∀ θ ∈ Icc (4 : ℝ) (2 * Real.pi), r' (some k) θ = 1 / 2 ∧
        r' none θ = r k θ ∧ z' none θ = z k θ ∧
        ∀ j, j ≠ k → r' (some j) θ = r j θ ∧ z' (some j) θ = z j θ) ∧
      (∀ θ ∈ Icc (2 : ℝ) 4,
        (∀ j, j ≠ k → r' (some j) θ = r j θ) ∧ r' (some k) θ ≤ 3 / 2 ∧ r' none θ ≤ 3 / 2 ∧
        (θ ≤ 11 / 4 → r' none θ < r' (some k) θ) ∧ (13 / 4 ≤ θ → r' (some k) θ < r' none θ) ∧
        (θ ∈ Icc (11 / 4 : ℝ) (13 / 4) →
          if b then z' (some k) θ < z' none θ else z' none θ < z' (some k) θ)) ∧
      (∀ j, ContDiff ℝ ∞ (Ψ j) ∧ ∀ θ, 0 < deriv (Ψ j) θ) ∧
      (∀ j θ, Ψ j (θ + 2 * Real.pi) =
        Ψ (π j) θ + 2 * Real.pi * (1 + if j = k then 1 else 0)) ∧
      (∀ j θ, r' (some j) (Ψ j θ) = r₁ j θ ∧ z' (some j) (Ψ j θ) = z₁ j θ) ∧
      (∀ θ, -2 < θ → θ < 2 * Real.pi →
        Ψ k θ = θ + 2 * Real.pi * step (29 / 10) (31 / 10) θ) ∧
      (∀ j θ, 1 / 2 < r₁ j θ → ∃ m : ℤ, Ψ j θ = θ + m * (2 * Real.pi)) ∧
      (∀ j θ, r₁ j θ ≤ 1 / 2 →
        ∃ i : ℤ, (π ^ i) j = k ∧ θ - i * (2 * Real.pi) ∈ Icc (14 / 5 : ℝ) (16 / 5)) ∧
      ∀ θ ∈ Icc (14 / 5 : ℝ) (16 / 5), 0 < (if b then 1 else -1 : ℝ) * deriv (z₁ k) θ := by
  classical
  have hpi := Real.pi_gt_three
  have hpi2 : (2 : ℝ) ≤ 2 * Real.pi := by linarith
  set ε : ℝ := if b then 1 else -1 with hεdef
  have hε : ε = 1 ∨ ε = -1 := by cases b <;> simp [hεdef]
  -- the profiles
  let ain : ℝ → ℝ := fun θ => 3 / 2 - step (11 / 5) (14 / 5) θ
  let aout : ℝ → ℝ := fun θ => 1 / 2 + step (16 / 5) (19 / 5) θ
  let a₁ : ℝ → ℝ := fun θ => ain θ + aout θ - 1 / 2
  let S : ℝ → ℝ := step (29 / 10) (31 / 10)
  let up : ℝ → ℝ := step (11 / 5) (27 / 10)
  let down : ℝ → ℝ := fun θ => 1 - step (33 / 10) (19 / 5) θ
  let bin : ℝ → ℝ := fun θ => 1 + ε * (θ * up θ)
  let bout : ℝ → ℝ := fun θ => 1 + ε * ((θ + 2 * Real.pi) * down θ)
  let b₁ : ℝ → ℝ := fun θ => 1 + ε * ((θ + 2 * Real.pi * S θ) * up θ * down θ)
  let M : ℝ → ℝ := step 2 4
  have hA : ∀ θ, ((θ ≤ 11 / 5 → ain θ = 3 / 2) ∧ (14 / 5 ≤ θ → ain θ = 1 / 2) ∧
      (θ < 14 / 5 → 1 / 2 < ain θ) ∧ 1 / 2 ≤ ain θ ∧ ain θ ≤ 3 / 2) ∧
      (θ ≤ 16 / 5 → aout θ = 1 / 2) ∧ (19 / 5 ≤ θ → aout θ = 3 / 2) ∧
      (16 / 5 < θ → 1 / 2 < aout θ) ∧ 1 / 2 ≤ aout θ ∧ aout θ ≤ 3 / 2 := fun θ => kinkRadius_spec θ
  have hup : ∀ θ, (θ ≤ 11 / 5 → up θ = 0) ∧ (27 / 10 ≤ θ → up θ = 1) := fun θ =>
    ⟨fun h => step_of_le (by norm_num) h, fun h => step_of_ge (by norm_num) h⟩
  have hdown : ∀ θ, (θ ≤ 33 / 10 → down θ = 1) ∧ (19 / 5 ≤ θ → down θ = 0) := fun θ =>
    ⟨fun h => by simp only [down]; rw [step_of_le (by norm_num) h, sub_zero],
      fun h => by simp only [down]; rw [step_of_ge (by norm_num) h, sub_self]⟩
  have hS : ∀ θ, (θ ≤ 29 / 10 → S θ = 0) ∧ (31 / 10 ≤ θ → S θ = 1) := fun θ =>
    ⟨fun h => step_of_le (by norm_num) h, fun h => step_of_ge (by norm_num) h⟩
  have hM : ∀ θ, (θ ≤ 2 → M θ = 0) ∧ (4 ≤ θ → M θ = 1) := fun θ =>
    ⟨fun h => step_of_le (by norm_num) h, fun h => step_of_ge (by norm_num) h⟩
  have hout : ∀ θ, θ ≤ 2 ∨ 4 ≤ θ → a₁ θ = 3 / 2 ∧ b₁ θ = 1 := fun θ h => by
    simp only [a₁, b₁]
    rcases h with h | h
    · rw [(hA θ).1.1 (by linarith), (hA θ).2.1 (by linarith), (hup θ).1 (by linarith)]
      exact ⟨by ring, by ring⟩
    · rw [(hA θ).1.2.1 (by linarith), (hA θ).2.2.1 (by linarith), (hdown θ).2 (by linarith)]
      exact ⟨by ring, by ring⟩
  -- the families on one turn
  let g₁ : (Fin n → ℝ → ℝ) → (ℝ → ℝ) → ℝ → Fin n → ℝ → ℝ := fun x a c j θ =>
    x j θ + if j = k then a θ - c else 0
  let g : (Fin n → ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → Option (Fin n) → ℝ → ℝ :=
    fun x ai ao c o θ => o.elim (ao θ + M θ * (x k θ - c))
      fun j => if j = k then ai θ + (1 - M θ) * (x k θ - c) else x j θ
  set π' : Equiv.Perm (Option (Fin n)) :=
    (Equiv.swap none (some k)).trans (Equiv.optionCongr π) with hπ'
  have hπk : π' (some k) = none := by simp [hπ']
  have hπn : π' none = some (π k) := by simp [hπ']
  have hπo : ∀ j, j ≠ k → π' (some j) = some (π j) := fun j hj => by
    simp [hπ', Equiv.swap_apply_of_ne_of_ne, hj]
  have hrem : Equiv.removeNone π' = π := by
    ext j
    congr 1
    refine Option.some_injective _ ?_
    by_cases hj : j = k
    · subst hj; rw [← hπn, Equiv.removeNone_none π' hπk]
    · rw [← hπo j hj, Equiv.removeNone_some π' ⟨π j, hπo j hj⟩]
  have hains : ContDiff ℝ ∞ ain := contDiff_const.sub (contDiff_step _ _)
  have haouts : ContDiff ℝ ∞ aout := contDiff_const.add (contDiff_step _ _)
  have ha₁s : ContDiff ℝ ∞ a₁ := (hains.add haouts).sub contDiff_const
  have hups : ContDiff ℝ ∞ up := contDiff_step _ _
  have hdowns : ContDiff ℝ ∞ down := contDiff_const.sub (contDiff_step _ _)
  have hbins : ContDiff ℝ ∞ bin :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.mul hups))
  have hbouts : ContDiff ℝ ∞ bout :=
    contDiff_const.add (contDiff_const.mul ((contDiff_id.add contDiff_const).mul hdowns))
  have hb₁s : ContDiff ℝ ∞ b₁ := contDiff_const.add (contDiff_const.mul
    (((contDiff_id.add (contDiff_const.mul (contDiff_step _ _))).mul hups).mul hdowns))
  have hg₁s : ∀ x a c, (∀ j, ContDiff ℝ ∞ (x j)) → ContDiff ℝ ∞ a → ∀ j,
      ContDiff ℝ ∞ (g₁ x a c j) := fun x a c hx ha j => by
    refine (hx j).add ?_
    split_ifs
    · exact ha.sub contDiff_const
    · exact contDiff_const
  have hgs : ∀ x ai ao c, (∀ j, ContDiff ℝ ∞ (x j)) → ContDiff ℝ ∞ ai → ContDiff ℝ ∞ ao →
      ∀ o, ContDiff ℝ ∞ (g x ai ao c o) := fun x ai ao c hx hai hao o => by
    cases o with
    | none => exact hao.add ((contDiff_step _ _).mul ((hx k).sub contDiff_const))
    | some j =>
      by_cases hj : j = k
      · simp only [g, Option.elim_some, hj, if_true]
        exact hai.add ((contDiff_const.sub (contDiff_step _ _)).mul ((hx k).sub contDiff_const))
      · simp only [g, Option.elim_some, hj, if_false]
        exact hx j
  have hfit₁ : ∀ (x : Fin n → ℝ → ℝ) (a : ℝ → ℝ) (c : ℝ),
      (∀ j θ, x j (θ + 2 * Real.pi) = x (π j) θ) → (∀ θ, θ ≤ 2 ∨ 4 ≤ θ → a θ = c) →
      ∀ j θ, -2 < θ → θ < 0 → g₁ x a c j (θ + 2 * Real.pi) = g₁ x a c (π j) θ :=
    fun x a c hx ha j θ h1 h2 => by
      simp [g₁, hx, ha θ (Or.inl (by linarith)), ha (θ + 2 * Real.pi) (Or.inr (by linarith))]
  have hfit : ∀ (x : Fin n → ℝ → ℝ) (ai ao : ℝ → ℝ) (c : ℝ),
      (∀ j θ, x j (θ + 2 * Real.pi) = x (π j) θ) →
      (∀ θ, -2 < θ → θ < 0 → ai (θ + 2 * Real.pi) = ao θ) →
      (∀ θ, θ ≤ 2 → ai θ = c) → (∀ θ, 4 ≤ θ → ao θ = c) →
      ∀ o θ, -2 < θ → θ < 0 → g x ai ao c o (θ + 2 * Real.pi) = g x ai ao c (π' o) θ := by
    intro x ai ao c hx hio hi ho o θ h1 h2
    have e1 := (hM θ).1 (by linarith)
    have e3 := (hM (θ + 2 * Real.pi)).2 (by linarith)
    have e4 : g x ai ao c (some (π k)) θ = x (π k) θ := by
      by_cases h : π k = k
      · simp [g, h, e1, hi θ (by linarith)]
      · simp [g, h]
    cases o with
    | none => rw [hπn, e4]; simp [g, e3, ho (θ + 2 * Real.pi) (by linarith), hx]
    | some j =>
      by_cases hj : j = k
      · subst hj
        simp [g, hπk, e1, e3, hio θ h1 h2]
      · rw [hπo j hj]
        by_cases h : π j = k
        · simp [g, hj, hx, h, e1, hi θ (by linarith)]
        · simp [g, hj, hx, h]
  have hioR : ∀ θ, -2 < θ → θ < 0 → ain (θ + 2 * Real.pi) = aout θ := fun θ h1 h2 =>
    ((hA _).1.2.1 (by linarith)).trans ((hA θ).2.1 (by linarith)).symm
  have hioZ : ∀ θ, -2 < θ → θ < 0 → bin (θ + 2 * Real.pi) = bout θ := fun θ h1 h2 => by
    simp only [bin, bout, (hup (θ + 2 * Real.pi)).2 (by linarith), (hdown θ).1 (by linarith)]
  have hfr₁ := hfit₁ r a₁ (3 / 2) hc.shift_r fun θ h => (hout θ h).1
  have hfz₁ := hfit₁ z b₁ 1 hc.shift_z fun θ h => (hout θ h).2
  have hfr := hfit r ain aout (3 / 2) hc.shift_r hioR (fun θ h => (hA θ).1.1 (by linarith))
    fun θ h => (hA θ).2.2.1 (by linarith)
  have hfz := hfit z bin bout 1 hc.shift_z hioZ
    (fun θ h => by simp only [bin, (hup θ).1 (by linarith), mul_zero, add_zero])
    fun θ h => by simp only [bout, (hdown θ).2 (by linarith), mul_zero, add_zero]
  set r₁ := monodromyExtend π (g₁ r a₁ (3 / 2)) with hr₁
  set z₁ := monodromyExtend π (g₁ z b₁ 1) with hz₁
  set r' := monodromyExtend π' (g r ain aout (3 / 2)) with hr'
  set z' := monodromyExtend π' (g z bin bout 1) with hz'
  have hat : ∀ {A : Type} {σ : Equiv.Perm A} {f : A → ℝ → ℝ},
      (∀ a θ, -2 < θ → θ < 0 → f a (θ + 2 * Real.pi) = f (σ a) θ) →
      ∀ a θ, -2 < θ → θ < 2 * Real.pi → monodromyExtend σ f a θ = f a θ :=
    fun {A σ f} h a θ h1 h2 => by
      simpa using monodromyExtend_eq_of_compat hpi2 h a 0 (θ := θ) (by simpa using h1)
        (by simpa using h2)
  have hv₁ : ∀ j θ, -2 < θ → θ < 2 * Real.pi →
      r₁ j θ = g₁ r a₁ (3 / 2) j θ ∧ z₁ j θ = g₁ z b₁ 1 j θ := fun j θ h h' =>
    ⟨hat hfr₁ j θ h h', hat hfz₁ j θ h h'⟩
  have hv : ∀ o θ, -2 < θ → θ < 2 * Real.pi →
      r' o θ = g r ain aout (3 / 2) o θ ∧ z' o θ = g z bin bout 1 o θ := fun o θ h h' =>
    ⟨hat hfr o θ h h', hat hfz o θ h h'⟩
  -- the new strands on the pieces
  have hin_win : ∀ θ ∈ Icc (2 : ℝ) 4,
      g r ain aout (3 / 2) (some k) θ = ain θ ∧ g z bin bout 1 (some k) θ = bin θ ∧
        g r ain aout (3 / 2) none θ = aout θ ∧ g z bin bout 1 none θ = bout θ ∧
        g₁ r a₁ (3 / 2) k θ = a₁ θ ∧ g₁ z b₁ 1 k θ = b₁ θ := fun θ h => by
    simp [g, g₁, (hwin θ h).1, (hwin θ h).2.1]
  have hbefore : ∀ θ ≤ 2, g r ain aout (3 / 2) (some k) θ = r k θ ∧
      g z bin bout 1 (some k) θ = z k θ ∧ g r ain aout (3 / 2) none θ = 1 / 2 ∧
      g z bin bout 1 none θ = 1 + ε * (θ + 2 * Real.pi) := fun θ h => by
    simp only [g, Option.elim_some, Option.elim_none, if_true, (hM θ).1 h, bin, bout, ain,
      aout, (hup θ).1 (by linarith), (hdown θ).1 (by linarith)]
    rw [step_of_le (by norm_num) (show θ ≤ 11 / 5 by linarith),
      step_of_le (by norm_num) (show θ ≤ 16 / 5 by linarith)]
    exact ⟨by ring, by ring, by ring, by ring⟩
  have hafter : ∀ θ, 4 ≤ θ → g r ain aout (3 / 2) (some k) θ = 1 / 2 ∧
      g z bin bout 1 (some k) θ = 1 + ε * θ ∧ g r ain aout (3 / 2) none θ = r k θ ∧
      g z bin bout 1 none θ = z k θ := fun θ h => by
    simp only [g, Option.elim_some, Option.elim_none, if_true, (hM θ).2 h, bin, bout, ain,
      aout, (hup θ).2 (by linarith), (hdown θ).2 (by linarith)]
    rw [step_of_ge (by norm_num) (show (14 / 5 : ℝ) ≤ θ by linarith),
      step_of_ge (by norm_num) (show (19 / 5 : ℝ) ≤ θ by linarith)]
    exact ⟨by ring, by ring, by ring, by ring⟩
  have hlin : ∀ x ∈ Icc (14 / 5 : ℝ) (2 * Real.pi + 16 / 5),
      r' (some k) x = 1 / 2 ∧ z' (some k) x = 1 + ε * x := fun x hx => by
    rcases lt_or_ge x (2 * Real.pi) with h | h
    · rw [(hv _ x (by linarith [hx.1]) h).1, (hv _ x (by linarith [hx.1]) h).2]
      rcases le_or_gt x 4 with h4 | h4
      · rw [(hin_win x ⟨by linarith [hx.1], h4⟩).1, (hin_win x ⟨by linarith [hx.1], h4⟩).2.1]
        simp only [bin, (hup x).2 (by linarith [hx.1]), mul_one]
        exact ⟨(hA x).1.2.1 hx.1, trivial⟩
      · exact ⟨(hafter x h4.le).1, (hafter x h4.le).2.1⟩
    · obtain ⟨y, rfl⟩ : ∃ y, x = y + 2 * Real.pi := ⟨x - 2 * Real.pi, by ring⟩
      have hy : 0 ≤ y ∧ y ≤ 16 / 5 := ⟨by linarith, by linarith [hx.2]⟩
      rw [hr', hz', monodromyExtend_add_two_pi, monodromyExtend_add_two_pi, hπk, ← hr', ← hz',
        (hv _ y (by linarith) (by linarith)).1, (hv _ y (by linarith) (by linarith)).2]
      rcases le_or_gt y 2 with h2 | h2
      · exact ⟨(hbefore y h2).2.2.1, (hbefore y h2).2.2.2⟩
      · rw [(hin_win y ⟨h2.le, by linarith⟩).2.2.1, (hin_win y ⟨h2.le, by linarith⟩).2.2.2.1]
        simp only [bout, (hdown y).1 (by linarith), mul_one]
        exact ⟨(hA y).2.1 hy.2, trivial⟩
  have hg₁k : ∀ θ, g₁ r a₁ (3 / 2) k θ = r k θ + (a₁ θ - 3 / 2) ∧
      g₁ z b₁ 1 k θ = z k θ + (b₁ θ - 1) := fun θ => by simp [g₁]
  have hg₁o : ∀ j, j ≠ k → ∀ θ, g₁ r a₁ (3 / 2) j θ = r j θ ∧ g₁ z b₁ 1 j θ = z j θ :=
    fun j hj θ => by simp [g₁, hj]
  have hgo : ∀ j, j ≠ k → ∀ θ, g r ain aout (3 / 2) (some j) θ = r j θ ∧
      g z bin bout 1 (some j) θ = z j θ := fun j hj θ => by simp [g, hj]
  have ha₁b : ∀ θ, 1 / 2 ≤ a₁ θ ∧ a₁ θ ≤ 3 / 2 ∧
      (θ ∉ Icc (14 / 5 : ℝ) (16 / 5) → 1 / 2 < a₁ θ) := fun θ => by
    obtain ⟨⟨-, i2, i3, i4, i5⟩, o1, -, o3, o4, o5⟩ := hA θ
    simp only [a₁]
    refine ⟨by linarith, ?_, fun h => ?_⟩
    · rcases le_or_gt θ (16 / 5) with h | h
      · linarith [o1 h]
      · linarith [i2 (by linarith)]
    · rw [mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · linarith [i3 h]
      · linarith [o3 h]
  have hg₁low : ∀ θ j, 1 / 2 ≤ g₁ r a₁ (3 / 2) j θ ∧
      (g₁ r a₁ (3 / 2) j θ ≤ 1 / 2 → j = k ∧ θ ∈ Icc (14 / 5 : ℝ) (16 / 5)) := fun θ j => by
    by_cases hj : j = k
    · subst hj
      rw [(hg₁k θ).1]
      by_cases h : θ ∈ Icc (2 : ℝ) 4
      · rw [(hwin θ h).1, add_sub_cancel]
        exact ⟨(ha₁b θ).1, fun h' => ⟨rfl, by_contra fun hn => not_lt.2 h' ((ha₁b θ).2.2 hn)⟩⟩
      · rw [mem_Icc, not_and_or, not_le, not_le] at h
        rw [(hout θ (h.imp le_of_lt le_of_lt)).1, sub_self, add_zero]
        exact ⟨by linarith [hlow j θ], fun h' => absurd h' (by linarith [hlow j θ])⟩
    · rw [(hg₁o j hj θ).1]
      exact ⟨by linarith [hlow j θ], fun h' => absurd h' (by linarith [hlow j θ])⟩
  -- the loop with the arc
  have hpat : ∀ θ a c, a ≠ c → 0 < (r a θ - r c θ) * (r₁ a θ - r₁ c θ) ∨
      0 < (z a θ - z c θ) * (z₁ a θ - z₁ c θ) := fun θ a c hac => by
    refine forall_of_forall_Ico (π := π) (P := fun a c θ =>
      0 < (r a θ - r c θ) * (r₁ a θ - r₁ c θ) ∨ 0 < (z a θ - z c θ) * (z₁ a θ - z₁ c θ))
      (fun a c θ => by simp only [hr₁, hz₁, monodromyExtend_add_two_pi, hc.shift_r, hc.shift_z])
      (fun θ hθ a c hac => ?_) θ a c hac
    simp only [(hv₁ _ θ (by linarith [hθ.1]) hθ.2).1, (hv₁ _ θ (by linarith [hθ.1]) hθ.2).2]
    by_cases hm : (a = k ∨ c = k) ∧ θ ∈ Icc (2 : ℝ) 4
    · obtain ⟨hk, -, hj⟩ := hwin θ hm.2
      have hb := (ha₁b θ).2.1
      rcases hm.1 with rfl | rfl
      · rw [(hin_win θ hm.2).2.2.2.2.1, (hg₁o c (Ne.symm hac) θ).1, hk]
        exact Or.inl (mul_pos_of_neg_of_neg (by linarith [hj c (Ne.symm hac)])
          (by linarith [hj c (Ne.symm hac)]))
      · rw [(hin_win θ hm.2).2.2.2.2.1, (hg₁o a hac θ).1, hk]
        exact Or.inl (mul_pos (by linarith [hj a hac]) (by linarith [hj a hac]))
    · have e : ∀ j, (j = a ∨ j = c) →
          g₁ r a₁ (3 / 2) j θ = r j θ ∧ g₁ z b₁ 1 j θ = z j θ := fun j hj => by
        by_cases hjk : j = k
        · have hθ' : θ ≤ 2 ∨ 4 ≤ θ := by
            have h : ¬θ ∈ Icc (2 : ℝ) 4 := fun h =>
              hm ⟨by rcases hj with rfl | rfl <;> simp [hjk], h⟩
            rw [mem_Icc, not_and_or, not_le, not_le] at h
            exact h.imp le_of_lt le_of_lt
          simp [g₁, (hout θ hθ').1, (hout θ hθ').2]
        · exact hg₁o j hjk θ
      rw [(e a (Or.inl rfl)).1, (e a (Or.inl rfl)).2, (e c (Or.inr rfl)).1, (e c (Or.inr rfl)).2]
      rcases hc.ne_or_ne θ hac with h | h
      · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 h))
      · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h))
  have hc₁ : IsConfLoop π r₁ z₁ := IsConfLoop.of_pattern hc
    (contDiff_monodromyExtend_of_compat (hg₁s r _ _ hc.contDiff_r ha₁s) two_pos hpi2 hfr₁)
    (contDiff_monodromyExtend_of_compat (hg₁s z _ _ hc.contDiff_z hb₁s) two_pos hpi2 hfz₁)
    (fun j θ => by
      have := (hg₁low (θ - turns θ * (2 * Real.pi)) ((π ^ turns θ) j)).1
      simp only [hr₁, monodromyExtend]
      linarith)
    (monodromyExtend_add_two_pi π _) (monodromyExtend_add_two_pi π _) hpat
  have hnear : ∀ θ, |θ| ≤ 2 → r' none θ = 1 / 2 ∧ ∀ j, r₁ j θ = r j θ ∧ z₁ j θ = z j θ ∧
      r' (some j) θ = r j θ ∧ z' (some j) θ = z j θ := fun θ hθ => by
    obtain ⟨hl, hr⟩ := abs_le.1 hθ
    rcases hl.lt_or_eq with hl | hl
    · refine ⟨by rw [(hv none θ hl (by linarith)).1]; exact (hbefore θ hr).2.2.1, fun j => ?_⟩
      rw [(hv₁ j θ hl (by linarith)).1, (hv₁ j θ hl (by linarith)).2,
        (hv _ θ hl (by linarith)).1, (hv _ θ hl (by linarith)).2]
      by_cases hj : j = k
      · subst hj
        simp [hg₁k, hout θ (Or.inl hr), hbefore θ hr]
      · simp [hg₁o j hj θ, hgo j hj θ]
    · subst hl
      -- one turn later
      have e₀ : (-2 : ℝ) = (-2 + 2 * Real.pi) + ((-1 : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      have h4 : (4 : ℝ) ≤ -2 + 2 * Real.pi := by linarith
      have h2π : -2 + 2 * Real.pi < 2 * Real.pi := by linarith
      have hshift : ∀ {A : Type} {σ : Equiv.Perm A} {f : A → ℝ → ℝ} (a : A) (θ : ℝ),
          monodromyExtend σ f a (θ + ((-1 : ℤ) : ℝ) * (2 * Real.pi)) =
            monodromyExtend σ f (σ⁻¹ a) θ := fun {A σ f} a θ => by
        have h := monodromyExtend_add_two_pi σ f (σ⁻¹ a) (θ + ((-1 : ℤ) : ℝ) * (2 * Real.pi))
        rw [show θ + ((-1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi = θ by push_cast; ring,
          Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
        exact h.symm
      have hn : π'⁻¹ none = some k := by rw [Equiv.Perm.inv_eq_iff_eq, hπk]
      rw [e₀]
      refine ⟨by rw [hr', hshift, hn, ← hr', (hv _ _ (by linarith) h2π).1]
                 exact (hafter _ h4).1, fun j => ?_⟩
      have hbr : ∀ x : Fin n → ℝ → ℝ, (∀ i θ, x i (θ + 2 * Real.pi) = x (π i) θ) →
          x j (-2 + 2 * Real.pi + ((-1 : ℤ) : ℝ) * (2 * Real.pi)) =
            x (π⁻¹ j) (-2 + 2 * Real.pi) := fun x hx => by
        have h := hx (π⁻¹ j) (-2 + 2 * Real.pi + ((-1 : ℤ) : ℝ) * (2 * Real.pi))
        rw [show (-2 + 2 * Real.pi + ((-1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          -2 + 2 * Real.pi by push_cast; ring, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
        exact h.symm
      rw [hr₁, hz₁, hr', hz', hshift, hshift, hshift, hshift, ← hr₁, ← hz₁, ← hr', ← hz',
        hbr r hc.shift_r, hbr z hc.shift_z, (hv₁ _ _ (by linarith) h2π).1,
        (hv₁ _ _ (by linarith) h2π).2, (hv _ _ (by linarith) h2π).1,
        (hv _ _ (by linarith) h2π).2]
      by_cases hi : π⁻¹ j = k
      · have hj' : π'⁻¹ (some j) = none := by
          rw [Equiv.Perm.inv_eq_iff_eq, hπn, ← hi, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        simp [hj', hi, hg₁k, hout _ (Or.inr h4), hafter _ h4]
      · have hj' : π'⁻¹ (some j) = some (π⁻¹ j) := by
          rw [Equiv.Perm.inv_eq_iff_eq, hπo _ hi, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        rw [hj']
        exact ⟨(hg₁o _ hi _).1, (hg₁o _ hi _).2, (hgo _ hi _).1, (hgo _ hi _).2⟩
  have hhom : ∀ S : Set (ℝ × ℝ), (∀ j, (r j 0, z j 0) ∉ S) →
      RestHomotopic S π r z r₁ z₁ := fun S hS₀ =>
    RestHomotopic.of_pattern hc hc₁ hpat fun j v _ => by
      obtain ⟨e1, e2, -⟩ := (hnear 0 (by norm_num)).2 j
      rw [e1, e2]
      convert hS₀ j using 3 <;> ring
  -- the loop with the kink
  have hposg : ∀ o, ∀ θ ∈ Ico 0 (2 * Real.pi), 1 / 2 ≤ g r ain aout (3 / 2) o θ := fun o θ hθ => by
    rcases o with - | j
    · rcases le_or_gt θ 2 with h | h
      · rw [(hbefore θ h).2.2.1]
      · rcases le_or_gt θ 4 with h' | h'
        · rw [(hin_win θ ⟨h.le, h'⟩).2.2.1]; exact (hA θ).2.2.2.2.1
        · rw [(hafter θ h'.le).2.2.1]; linarith [hlow k θ]
    · by_cases hj : j = k
      · subst hj
        rcases le_or_gt θ 2 with h | h
        · rw [(hbefore θ h).1]; linarith [hlow j θ]
        · rcases le_or_gt θ 4 with h' | h'
          · rw [(hin_win θ ⟨h.le, h'⟩).1]; exact (hA θ).1.2.2.2.1
          · rw [(hafter θ h'.le).1]
      · rw [(hgo j hj θ).1]; linarith [hlow j θ]
  have hinjg : ∀ θ ∈ Ico 0 (2 * Real.pi), ∀ o o', g r ain aout (3 / 2) o θ =
      g r ain aout (3 / 2) o' θ → g z bin bout 1 o θ = g z bin bout 1 o' θ → o = o' := by
    intro θ hθ
    have key : ∀ j, j ≠ k → g r ain aout (3 / 2) (some j) θ = g r ain aout (3 / 2) none θ →
        g z bin bout 1 (some j) θ = g z bin bout 1 none θ → False := fun j hj e1 e2 => by
      rw [(hgo j hj θ).1] at e1
      rcases le_or_gt θ 2 with h | h
      · rw [(hbefore θ h).2.2.1] at e1; linarith [hlow j θ]
      · rcases le_or_gt θ 4 with h' | h'
        · rw [(hin_win θ ⟨h.le, h'⟩).2.2.1] at e1
          linarith [(hwin θ ⟨h.le, h'⟩).2.2 j hj, (hA θ).2.2.2.2.2]
        · rw [(hafter θ h'.le).2.2.1] at e1
          rw [(hgo j hj θ).2, (hafter θ h'.le).2.2.2] at e2
          exact hj (hc.inj θ j k e1 e2)
    have key' : ∀ j, j ≠ k → g r ain aout (3 / 2) (some j) θ = g r ain aout (3 / 2) (some k) θ →
        g z bin bout 1 (some j) θ = g z bin bout 1 (some k) θ → False := fun j hj e1 e2 => by
      rw [(hgo j hj θ).1] at e1
      rcases le_or_gt θ 2 with h | h
      · rw [(hbefore θ h).1] at e1
        rw [(hgo j hj θ).2, (hbefore θ h).2.1] at e2
        exact hj (hc.inj θ j k e1 e2)
      · rcases le_or_gt θ 4 with h' | h'
        · rw [(hin_win θ ⟨h.le, h'⟩).1] at e1
          linarith [(hwin θ ⟨h.le, h'⟩).2.2 j hj, (hA θ).1.2.2.2.2]
        · rw [(hafter θ h'.le).1] at e1; linarith [hlow j θ]
    have key'' : g r ain aout (3 / 2) (some k) θ = g r ain aout (3 / 2) none θ →
        g z bin bout 1 (some k) θ = g z bin bout 1 none θ → False := fun e1 e2 => by
      rcases le_or_gt θ 2 with h | h
      · rw [(hbefore θ h).1, (hbefore θ h).2.2.1] at e1; linarith [hlow k θ]
      · rcases le_or_gt θ 4 with h' | h'
        · rw [(hin_win θ ⟨h.le, h'⟩).1, (hin_win θ ⟨h.le, h'⟩).2.2.1] at e1
          rcases lt_or_ge θ (14 / 5) with ha | ha
          · rw [(hA θ).2.1 (by linarith)] at e1
            exact absurd e1 ((hA θ).1.2.2.1 ha).ne'
          · rcases lt_or_ge (16 / 5 : ℝ) θ with hb | hb
            · rw [(hA θ).1.2.1 ha] at e1
              exact absurd e1 ((hA θ).2.2.2.1 hb).ne
            · rw [(hin_win θ ⟨h.le, h'⟩).2.1, (hin_win θ ⟨h.le, h'⟩).2.2.2.1] at e2
              simp only [bin, bout, (hup θ).2 (by linarith), (hdown θ).1 (by linarith)] at e2
              rcases hε with e | e <;> rw [e] at e2 <;> linarith
        · rw [(hafter θ h'.le).1, (hafter θ h'.le).2.2.1] at e1; linarith [hlow k θ]
    rintro (_ | i) (_ | j) e1 e2
    · rfl
    · by_cases hj : j = k
      · subst hj; exact (key'' e1.symm e2.symm).elim
      · exact (key j hj e1.symm e2.symm).elim
    · by_cases hi : i = k
      · subst hi; exact (key'' e1 e2).elim
      · exact (key i hi e1 e2).elim
    · by_cases hi : i = k <;> by_cases hj : j = k
      · rw [hi, hj]
      · subst hi; exact (key' j hj e1.symm e2.symm).elim
      · subst hj; exact (key' i hi e1 e2).elim
      · rw [(hgo i hi θ).1, (hgo j hj θ).1] at e1
        rw [(hgo i hi θ).2, (hgo j hj θ).2] at e2
        rw [hc.inj θ i j e1 e2]
  have hc' : IsConfLoop π' r' z' :=
    isConfLoop_monodromyExtend (hgs r _ _ _ hc.contDiff_r hains haouts)
      (hgs z _ _ _ hc.contDiff_z hbins hbouts) two_pos hpi2 hfr hfz
      (fun o θ hθ => by linarith [hposg o θ hθ]) hinjg
  -- the change of angle, with the number of turns as a second coordinate
  let δ : Fin n → ℤ := fun j => 1 + if j = k then 1 else 0
  let σ : Equiv.Perm (Fin n × ℤ) :=
    { toFun := fun p => (π p.1, p.2 + δ p.1)
      invFun := fun p => (π.symm p.1, p.2 - δ (π.symm p.1))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let G : Fin n × ℤ → ℝ → ℝ := fun p θ =>
    θ + p.2 * (2 * Real.pi) + if p.1 = k then 2 * Real.pi * S θ else 0
  have hGs : ∀ p, ContDiff ℝ ∞ (G p) := fun p => by
    refine (contDiff_id.add contDiff_const).add ?_
    split_ifs
    · exact contDiff_const.mul (contDiff_step _ _)
    · exact contDiff_const
  have hfG : ∀ p θ, -2 < θ → θ < 0 → G p (θ + 2 * Real.pi) = G (σ p) θ := fun p θ h1 h2 => by
    simp only [G, σ, δ, Equiv.coe_fn_mk, (hS θ).1 (by linarith),
      (hS (θ + 2 * Real.pi)).2 (by linarith)]
    split_ifs <;> push_cast <;> ring
  let F := monodromyExtend σ G
  have hF : ∀ j m θ, F (j, m) (θ + 2 * Real.pi) = F (π j, m + δ j) θ := fun j m θ =>
    monodromyExtend_add_two_pi σ G (j, m) θ
  have hFt : ∀ θ j m, F (j, m) θ = F (j, 0) θ + m * (2 * Real.pi) := fun θ j => by
    refine forall_of_forall_Ico_single (π := π)
      (P := fun j θ => ∀ m, F (j, m) θ = F (j, 0) θ + m * (2 * Real.pi))
      (fun j θ => ⟨fun h m => ?_, fun h m => ?_⟩) (fun θ hθ j m => ?_) θ j
    · have h1 := h (m - δ j)
      have h2 := h (-δ j)
      rw [hF, hF, sub_add_cancel] at h1
      rw [hF, hF, neg_add_cancel] at h2
      rw [h1, h2]
      push_cast
      ring
    · rw [hF, hF, h (m + δ j), h (0 + δ j)]
      push_cast
      ring
    · simp only [F, hat hfG _ θ (by linarith [hθ.1]) hθ.2, G, Int.cast_zero, zero_mul, add_zero]
      ring
  let Ψ : Fin n → ℝ → ℝ := fun j => F (j, 0)
  have hΨp : ∀ j θ, Ψ j (θ + 2 * Real.pi) = Ψ (π j) θ + (δ j : ℝ) * (2 * Real.pi) := fun j θ => by
    simp only [Ψ]
    rw [hF, zero_add, hFt]
  have hΨv : ∀ j θ, -2 < θ → θ < 2 * Real.pi →
      Ψ j θ = θ + if j = k then 2 * Real.pi * S θ else 0 := fun j θ h1 h2 => by
    simp only [Ψ, F, hat hfG _ θ h1 h2, G, Int.cast_zero, zero_mul, add_zero]
  have hΨs : ∀ j, ContDiff ℝ ∞ (Ψ j) := fun j =>
    contDiff_monodromyExtend_of_compat hGs two_pos hpi2 hfG _
  have hΨd : ∀ j θ, 0 < deriv (Ψ j) θ := fun j θ => by
    refine forall_of_forall_Ico_single (π := π) (P := fun j θ => 0 < deriv (Ψ j) θ)
      (fun j θ => ?_) (fun θ hθ j => ?_) θ j
    · rw [← deriv_comp_add_const (f := Ψ j), show (fun x => Ψ j (x + 2 * Real.pi)) =
        fun x => Ψ (π j) x + (δ j : ℝ) * (2 * Real.pi) from funext (hΨp j), deriv_add_const]
    · have e : Ψ j =ᶠ[nhds θ] fun x => x + if j = k then 2 * Real.pi * S x else 0 := by
        filter_upwards [Ioo_mem_nhds (show (-2 : ℝ) < θ by linarith [hθ.1]) hθ.2] with x hx
        exact hΨv j x hx.1 hx.2
      rw [e.deriv_eq]
      by_cases hj : j = k
      · simp only [hj, if_true]
        have hd : DifferentiableAt ℝ S θ := (contDiff_step _ _).differentiable (by simp) θ
        rw [((hasDerivAt_id' θ).fun_add (hd.hasDerivAt.const_mul (2 * Real.pi))).deriv]
        have hnn : 0 ≤ deriv S θ := (monotone_step (by norm_num)).deriv_nonneg
        have := mul_nonneg (mul_nonneg two_pos.le Real.pi_pos.le) hnn
        linarith
      · simp [hj]
  have hmid : ∀ θ ∈ Icc (29 / 10 : ℝ) (31 / 10), g₁ r a₁ (3 / 2) k θ = 1 / 2 ∧
      g₁ z b₁ 1 k θ = 1 + ε * (θ + 2 * Real.pi * S θ) := fun θ h => by
    have hw : θ ∈ Icc (2 : ℝ) 4 := ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [(hin_win θ hw).2.2.2.2.1, (hin_win θ hw).2.2.2.2.2]
    simp only [a₁, b₁, (hup θ).2 (by linarith [h.1]), (hdown θ).1 (by linarith [h.2])]
    rw [show ain θ = 1 / 2 from (hA θ).1.2.1 (by linarith [h.1]),
      show aout θ = 1 / 2 from (hA θ).2.1 (by linarith [h.2])]
    exact ⟨by ring, by ring⟩
  have hlink : ∀ j θ, r' (some j) (Ψ j θ) = r₁ j θ ∧ z' (some j) (Ψ j θ) = z₁ j θ := fun j θ => by
    refine forall_of_forall_Ico_single (π := π)
      (P := fun j θ => r' (some j) (Ψ j θ) = r₁ j θ ∧ z' (some j) (Ψ j θ) = z₁ j θ)
      (fun j θ => ?_) (fun θ hθ j => ?_) θ j
    · rw [hΨp, hr₁, hz₁, monodromyExtend_add_two_pi, monodromyExtend_add_two_pi, ← hr₁, ← hz₁,
        hc'.shift_r_int (δ j), hc'.shift_z_int (δ j)]
      have e : (π' ^ δ j) (some j) = some (π j) := by
        by_cases hj : j = k
        · simp [δ, hj, hπk, hπn, sq]
        · simp [δ, hj, hπo j hj]
      rw [e]
    · have hl : -2 < θ := by linarith [hθ.1]
      rw [hΨv j θ hl hθ.2, (hv₁ j θ hl hθ.2).1, (hv₁ j θ hl hθ.2).2]
      by_cases hj : j = k
      swap
      · rw [if_neg hj, add_zero, (hv _ θ hl hθ.2).1, (hv _ θ hl hθ.2).2]
        simp [hgo j hj θ, hg₁o j hj θ]
      subst hj
      rw [if_pos rfl]
      rcases le_or_gt θ (29 / 10) with h | h
      · rw [(hS θ).1 h, mul_zero, add_zero, (hv _ θ hl hθ.2).1, (hv _ θ hl hθ.2).2]
        rcases le_or_gt θ 2 with h' | h'
        · simp [hbefore θ h', hg₁k, hout θ (Or.inl h')]
        · have hw : θ ∈ Icc (2 : ℝ) 4 := ⟨h'.le, by linarith⟩
          rw [(hin_win θ hw).1, (hin_win θ hw).2.1, (hin_win θ hw).2.2.2.2.1,
            (hin_win θ hw).2.2.2.2.2]
          simp only [a₁, b₁, bin, (hS θ).1 h, (hdown θ).1 (by linarith)]
          rw [show aout θ = 1 / 2 from (hA θ).2.1 (by linarith)]
          exact ⟨by ring, by ring⟩
      rcases le_or_gt θ (31 / 10) with h' | h'
      · rw [(hmid θ ⟨h.le, h'⟩).1, (hmid θ ⟨h.le, h'⟩).2]
        refine hlin _ ⟨?_, ?_⟩ <;>
        · have h0 : 0 ≤ S θ := step_nonneg _ _ _
          have h1 : S θ ≤ 1 := step_le_one _ _ _
          nlinarith [Real.pi_pos]
      · rw [(hS θ).2 h'.le, mul_one, hr', hz', monodromyExtend_add_two_pi,
          monodromyExtend_add_two_pi, hπk, ← hr', ← hz', (hv _ θ hl hθ.2).1,
          (hv _ θ hl hθ.2).2]
        rcases le_or_gt θ 4 with h'' | h''
        · have hw : θ ∈ Icc (2 : ℝ) 4 := ⟨by linarith, h''⟩
          rw [(hin_win θ hw).2.2.1, (hin_win θ hw).2.2.2.1, (hin_win θ hw).2.2.2.2.1,
            (hin_win θ hw).2.2.2.2.2]
          simp only [a₁, b₁, bout, (hS θ).2 h'.le, (hup θ).2 (by linarith)]
          rw [show ain θ = 1 / 2 from (hA θ).1.2.1 (by linarith)]
          exact ⟨by ring, by ring⟩
        · simp [hafter θ h''.le, hg₁k, hout θ (Or.inr h''.le)]
  have hint : ∀ j θ, 1 / 2 < r₁ j θ → ∃ m : ℤ, Ψ j θ = θ + m * (2 * Real.pi) := fun j θ => by
    refine forall_of_forall_Ico_single (π := π)
      (P := fun j θ => 1 / 2 < r₁ j θ → ∃ m : ℤ, Ψ j θ = θ + m * (2 * Real.pi))
      (fun j θ => ?_) (fun θ hθ j hr => ?_) θ j
    · simp only [hr₁, monodromyExtend_add_two_pi, hΨp]
      refine imp_congr_right fun _ => ⟨fun ⟨m, hm⟩ => ⟨m + 1 - δ j, ?_⟩,
        fun ⟨m, hm⟩ => ⟨m - 1 + δ j, ?_⟩⟩ <;>
      · push_cast
        linarith
    · have hl : -2 < θ := by linarith [hθ.1]
      rw [hΨv j θ hl hθ.2]
      by_cases hj : j = k
      swap
      · exact ⟨0, by simp [hj]⟩
      subst hj
      rcases le_or_gt θ (29 / 10) with h | h
      · exact ⟨0, by simp [(hS θ).1 h]⟩
      rcases le_or_gt θ (31 / 10) with h' | h'
      · rw [(hv₁ j θ hl hθ.2).1, (hmid θ ⟨h.le, h'⟩).1] at hr
        exact absurd hr (lt_irrefl _)
      · exact ⟨1, by simp [(hS θ).2 h'.le]⟩
  refine ⟨π', r₁, z₁, r', z', Ψ, hπk, hrem, hc', hhom, hnear, fun θ hθ => ?_, fun θ hθ => ?_,
    fun j => ⟨hΨs j, hΨd j⟩, fun j θ => ?_, hlink,
    fun θ h1 h2 => (hΨv k θ h1 h2).trans (by simp [S]), hint, fun j θ hr => ?_, fun θ hθ => ?_⟩
  · rcases hθ.2.lt_or_eq with hlt | rfl
    · have hl : -2 < θ := by linarith [hθ.1]
      refine ⟨by rw [(hv _ θ hl hlt).1]; exact (hafter θ hθ.1).1,
        by rw [(hv _ θ hl hlt).1]; exact (hafter θ hθ.1).2.2.1,
        by rw [(hv _ θ hl hlt).2]; exact (hafter θ hθ.1).2.2.2, fun j hj => ?_⟩
      rw [(hv _ θ hl hlt).1, (hv _ θ hl hlt).2]
      exact hgo j hj θ
    · have h0 := hnear 0 (by norm_num)
      have hr := fun o => hc'.shift_r o 0
      have hz := fun o => hc'.shift_z o 0
      simp only [zero_add] at hr hz
      have e : ∀ j, r j (2 * Real.pi) = r' (some (π j)) 0 ∧
          z j (2 * Real.pi) = z' (some (π j)) 0 := fun j => by
        have h1 := hc.shift_r j 0
        have h2 := hc.shift_z j 0
        rw [zero_add] at h1 h2
        rw [h1, h2, (h0.2 (π j)).2.2.1, (h0.2 (π j)).2.2.2]
        exact ⟨rfl, rfl⟩
      refine ⟨by rw [hr, hπk]; exact h0.1, by rw [hr, hπn, (e k).1],
        by rw [hz, hπn, (e k).2], fun j hj => ?_⟩
      rw [hr, hz, hπo j hj, (e j).1, (e j).2]
      exact ⟨rfl, rfl⟩
  · have hl : -2 < θ := by linarith [hθ.1]
    have hlt : θ < 2 * Real.pi := by linarith [hθ.2]
    obtain ⟨e1, e2, e3, e4, -⟩ := hin_win θ hθ
    simp only [(hv _ θ hl hlt).1, (hv _ θ hl hlt).2, e1, e2, e3, e4]
    refine ⟨fun j hj => (hgo j hj θ).1, (hA θ).1.2.2.2.2, (hA θ).2.2.2.2.2, fun h => ?_,
      fun h => ?_, fun h => ?_⟩
    · rw [show aout θ = 1 / 2 from (hA θ).2.1 (by linarith)]
      exact (hA θ).1.2.2.1 (by linarith)
    · rw [show ain θ = 1 / 2 from (hA θ).1.2.1 (by linarith)]
      exact (hA θ).2.2.2.1 (by linarith)
    · simp only [bin, bout, (hup θ).2 (by linarith [h.1]), (hdown θ).1 (by linarith [h.2])]
      cases b <;> simp [hεdef] <;> linarith
  · rw [hΨp]
    simp only [δ]
    push_cast
    ring
  · obtain ⟨i, θ₀, hθ₀, rfl⟩ := exists_int_mul_add_mem_Ico θ
    rw [hc₁.shift_r_int, (hv₁ _ θ₀ (by linarith [hθ₀.1]) hθ₀.2).1] at hr
    obtain ⟨h1, h2⟩ := (hg₁low θ₀ _).2 hr
    exact ⟨i, h1, by rwa [add_sub_cancel_right]⟩
  · have e : z₁ k =ᶠ[nhds θ] fun x => 1 + ε * (x + 2 * Real.pi * S x) := by
      filter_upwards [Ioo_mem_nhds (show (27 / 10 : ℝ) < θ by linarith [hθ.1])
        (show θ < 33 / 10 by linarith [hθ.2])] with x hx
      rw [(hv₁ k x (by linarith [hx.1]) (by linarith [hx.2])).2,
        (hin_win x ⟨by linarith [hx.1], by linarith [hx.2]⟩).2.2.2.2.2]
      simp [b₁, (hup x).2 hx.1.le, (hdown x).1 hx.2.le]
    have hd : DifferentiableAt ℝ S θ := (contDiff_step _ _).differentiable (by simp) θ
    rw [e.deriv_eq, ((((hasDerivAt_id' θ).fun_add
      (hd.hasDerivAt.const_mul (2 * Real.pi)))).const_mul ε).const_add 1 |>.deriv, ← mul_assoc]
    have hnn : 0 ≤ deriv S θ := (monotone_step (by norm_num)).deriv_nonneg
    rcases hε with h | h <;> rw [h] <;> nlinarith [mul_nonneg Real.pi_pos.le hnn]

end FieldTheoryResults.SurgeryHQFT

end
