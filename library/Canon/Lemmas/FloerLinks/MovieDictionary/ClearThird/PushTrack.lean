/-
Tracks of isotopies during a push.
-/
import Canon.Lemmas.FloerLinks.MovieDictionary.ClearThird.Finger
import Canon.Lemmas.Knot.Cobordism.Isotopy

/-!
# Tracks of isotopies during a push

Instead of moving a link one may push it, move the pushed link and undo the push at the end: the
two tracks are isotopic.

## Main definitions

* `FloerLinks.ClearThird.unitStep`: a smooth step with values in the unit interval.

## Main results

* `FloerLinks.ClearThird.exists_isotopicB_push`: the two tracks are isotopic.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Real
open Knot

namespace FloerLinks.ClearThird

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin 3) → ℝ} {W : EuclideanSpace ℝ (Fin 3)}

/-- A smooth step from `0` to `1` with values in the unit interval. -/
def unitStep (w : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨smoothStep (1 / 3) (2 / 3) w, smoothStep_nonneg _ _ w, smoothStep_le_one _ _ w⟩

/-- The step starts late. -/
theorem unitStep_of_le {w : ℝ} (hw : w ≤ 1 / 3) : unitStep w = 0 :=
  Subtype.ext (smoothStep_of_le (by norm_num) hw)

/-- The step ends early. -/
theorem unitStep_of_ge {w : ℝ} (hw : 2 / 3 ≤ w) : unitStep w = 1 :=
  Subtype.ext (smoothStep_of_ge (by norm_num) hw)

/-- The step is smooth. -/
theorem contDiff_unitStep : ContDiff ℝ ∞ fun w => (unitStep w : ℝ) :=
  contDiff_smoothStep _ _

/-- Pushing by nothing. -/
theorem fingerLink_zero (h : IsSlow g W)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    fingerLink h 0 L = L :=
  Link.ext fun i t => by rw [fingerLink_apply, Icc.coe_zero, finger_zero]

/-- A moving link stays smooth when it is pushed by moving amounts. -/
theorem contDiff_fingerLink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : IsSlow g W)
    {G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) {a : E → Icc (0 : ℝ) 1} {σ : E → ℝ}
    (ha : ContDiff ℝ ∞ fun q => (a q : ℝ)) (hσ : ContDiff ℝ ∞ σ) (i : Fin n) :
    ContDiff ℝ ∞ fun p : E × ℝ => fingerLink h (a p.1) (G (σ p.1)) i p.2 :=
  h.contDiff_finger.comp ((ha.comp contDiff_fst).prodMk
    ((hG i).comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)))

/-- **There and back.**  The track of a moving link is isotopic to that of pushing it, moving the
pushed link, and undoing the push. -/
theorem exists_isotopicB_push (h : IsSlow g W)
    {G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) {s t : ℝ}
    (hp : IsIsotopyPath (G s) (G t) fun w => G (s + (t - s) * smoothStep (1 / 3) (2 / 3) w)) :
    ∃ (h₁ : IsIsotopyPath (G s) (fingerLink h 1 (G s)) fun w => fingerLink h (unitStep w) (G s))
      (h₂ : IsIsotopyPath (fingerLink h 1 (G s)) (fingerLink h 1 (G t)) fun w =>
        fingerLink h 1 (G (s + (t - s) * smoothStep (1 / 3) (2 / 3) w)))
      (h₃ : IsIsotopyPath (fingerLink h 1 (G t)) (G t) fun w =>
        fingerLink h (unitStep (1 - w)) (G t)),
      (LinkCobordism.track _ hp).IsotopicB (((LinkCobordism.track _ h₁).stack
        (LinkCobordism.track _ h₂)).stack (LinkCobordism.track _ h₃)) := by
  have hu : ∀ w, smoothStep (1 / 3) (2 / 3) w = unitStep w := fun w => rfl
  simp only [hu] at hp ⊢
  have h₁ : IsIsotopyPath (G s) (fingerLink h 1 (G s)) fun w => fingerLink h (unitStep w) (G s) :=
    ⟨contDiff_fingerLink h hG (σ := fun _ => s) contDiff_unitStep contDiff_const, 1 / 3,
      by norm_num, fun w hw => by simp only [unitStep_of_le hw.le, fingerLink_zero],
      fun w hw => by simp only [unitStep_of_ge (show 2 / 3 ≤ w by linarith)]⟩
  have h₂ : IsIsotopyPath (fingerLink h 1 (G s)) (fingerLink h 1 (G t)) fun w =>
      fingerLink h 1 (G (s + (t - s) * unitStep w)) :=
    ⟨contDiff_fingerLink h hG (a := fun _ => 1) (σ := fun w => s + (t - s) * unitStep w)
        contDiff_const (contDiff_const.add (contDiff_const.mul contDiff_unitStep)), 1 / 3,
      by norm_num, fun w hw => by
        simp only [unitStep_of_le hw.le, Icc.coe_zero, mul_zero, add_zero],
      fun w hw => by
        simp only [unitStep_of_ge (show 2 / 3 ≤ w by linarith), Icc.coe_one, mul_one,
          add_sub_cancel]⟩
  have h₃ : IsIsotopyPath (fingerLink h 1 (G t)) (G t) fun w =>
      fingerLink h (unitStep (1 - w)) (G t) :=
    ⟨contDiff_fingerLink h hG (a := fun w => unitStep (1 - w)) (σ := fun _ => t)
        (contDiff_unitStep.comp (contDiff_const.sub contDiff_id)) contDiff_const, 1 / 3,
      by norm_num, fun w hw => by
        simp only [unitStep_of_ge (show 2 / 3 ≤ 1 - w by linarith)],
      fun w hw => by
        simp only [unitStep_of_le (show 1 - w ≤ 1 / 3 by linarith), fingerLink_zero]⟩
  refine ⟨h₁, h₂, h₃, ?_⟩
  -- the homotopy
  let T : ℝ → Icc (0 : ℝ) 1 := fun r =>
    ⟨smoothTransition r, smoothTransition.nonneg r, smoothTransition.le_one r⟩
  have hT : ContDiff ℝ ∞ fun q : ℝ × ℝ => (T q.1 : ℝ) := smoothTransition.contDiff.comp contDiff_fst
  have hT0 : T 0 = 0 := Subtype.ext smoothTransition.zero
  have hT1 : T 1 = 1 := Subtype.ext smoothTransition.one
  let a : ℝ × ℝ → Icc (0 : ℝ) 1 := fun q =>
    T q.1 * (unitStep (4 * q.2) * unitStep (2 - 2 * q.2))
  let σ : ℝ × ℝ → ℝ := fun q =>
    s + (t - s) * ((1 - T q.1) * unitStep q.2 + T q.1 * unitStep (4 * q.2 - 1))
  have ha : ContDiff ℝ ∞ fun q => (a q : ℝ) :=
    hT.mul ((contDiff_unitStep.comp (contDiff_const.mul contDiff_snd)).mul
      (contDiff_unitStep.comp (contDiff_const.sub (contDiff_const.mul contDiff_snd))))
  have hσ : ContDiff ℝ ∞ σ := contDiff_const.add (contDiff_const.mul
    (((contDiff_const.sub hT).mul (contDiff_unitStep.comp contDiff_snd)).add
      (hT.mul (contDiff_unitStep.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)))))
  let H : ℝ → ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n := fun r w =>
    fingerLink h (a (r, w)) (G (σ (r, w)))
  have hH : ∀ i, ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => H q.1.1 q.1.2 i q.2 :=
    contDiff_fingerLink h hG ha hσ
  have hlo : ∀ r w, w < 1 / 12 → H r w = G s := fun r w hw => by
    simp only [H, a, σ, unitStep_of_le (show w ≤ 1 / 3 by linarith),
      unitStep_of_le (show 4 * w ≤ 1 / 3 by linarith),
      unitStep_of_le (show 4 * w - 1 ≤ 1 / 3 by linarith), zero_mul, mul_zero, Icc.coe_zero,
      add_zero, fingerLink_zero]
  have hhi : ∀ r w, 1 - 1 / 12 < w → H r w = G t := fun r w hw => by
    simp only [H, a, σ, unitStep_of_ge (show 2 / 3 ≤ w by linarith),
      unitStep_of_le (show 2 - 2 * w ≤ 1 / 3 by linarith),
      unitStep_of_ge (show 2 / 3 ≤ 4 * w - 1 by linarith), mul_zero, Icc.coe_one, mul_one,
      sub_add_cancel, add_sub_cancel, fingerLink_zero]
  have hpath : ∀ r, IsIsotopyPath (G s) (G t) (H r) := fun r =>
    ⟨fun i => (hH i).comp (f := fun p : ℝ × ℝ => ((r, p.1), p.2))
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd), 1 / 12, by norm_num, hlo r,
      hhi r⟩
  have e₀ : H 0 = fun w => G (s + (t - s) * unitStep w) := funext fun w => by
    simp only [H, a, σ, hT0, zero_mul, fingerLink_zero, Icc.coe_zero, sub_zero, one_mul, add_zero]
  have e₁ : H 1 = IsotopyPath.comp (IsotopyPath.comp (fun w => fingerLink h (unitStep w) (G s))
      fun w => fingerLink h 1 (G (s + (t - s) * unitStep w)))
        fun w => fingerLink h (unitStep (1 - w)) (G t) := funext fun w => by
    simp only [IsotopyPath.comp, H, a, σ, hT1, one_mul, Icc.coe_one, sub_self, zero_mul, zero_add]
    split_ifs with h₁ h₂
    · rw [unitStep_of_ge (show 2 / 3 ≤ 2 - 2 * w by linarith),
        unitStep_of_le (show 4 * w - 1 ≤ 1 / 3 by linarith), mul_one, Icc.coe_zero, mul_zero,
        add_zero]
      ring_nf
    · rw [unitStep_of_ge (show 2 / 3 ≤ 2 - 2 * w by linarith),
        unitStep_of_ge (show 2 / 3 ≤ 4 * w by linarith), mul_one]
      ring_nf
    · rw [unitStep_of_ge (show 2 / 3 ≤ 4 * w by linarith),
        unitStep_of_ge (show 2 / 3 ≤ 4 * w - 1 by linarith), one_mul, Icc.coe_one, mul_one,
        add_sub_cancel]
      ring_nf
  have key := LinkCobordism.isotopic_track_of_homotopic hH (by norm_num : (0 : ℝ) < 1 / 12)
    (fun r r' w hw => by
      rcases hw with hw | hw
      · rw [hlo r w hw, hlo r' w hw]
      · rw [hhi r w hw, hhi r' w hw]) 0 1 (hpath 0) (hpath 1)
  simp only [e₀, e₁] at key
  rw [LinkCobordism.stack_track, LinkCobordism.stack_track]
  exact key

end FloerLinks.ClearThird

end
