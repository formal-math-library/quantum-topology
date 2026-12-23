/-
The segment from the base node of the loops to the parallel of the twisted line.
-/
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Models

/-!
# The connecting segment

The loops start at a node just before the crossing, after two turns.  From there a segment at
those turns reaches every angle below that of the crossing without meeting the braid.

## Main results

* `FloerLinks.Greene.Sporadic.Scale.avoids_low_open`: the criterion on an open interval.
* `connect_IX`, `connect_X`: the segments.
-/

open Set Manifold3 Manifold3.TunnelOne

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid

namespace Scale

variable (S : Scale)

/-- No translate of the interval around `u` meets the open interval from `p` to `q`. -/
def IsClear (p q u : ℤ) (r : ℕ) : Prop :=
  let k := (p - u - r) / (S.size : ℤ)
  u + r + k * S.size ≤ p ∧ q ≤ u - r + (k + 1) * S.size

instance (p q u : ℤ) (r : ℕ) : Decidable (S.IsClear p q u r) := by
  unfold IsClear; infer_instance

/-- **In the first third of a turn** an open interval clear of the starts is enough. -/
theorem avoids_low_open {L : List Strand} {p q : ℤ}
    (h : ∀ s ∈ L, S.IsClear p q s.bottom s.width) {a x : ℝ} {i : ℤ} (h0 : (i : ℝ) ≤ x)
    (h1 : x ≤ i + 1 / 3) (ha : a ∈ Ioo (S.angle p) (S.angle q)) : S.Avoids L a x := by
  intro s hs b hb m
  rw [Over, blendAt_low h0 h1] at hb
  simp only [sub_zero, one_mul, zero_mul, add_zero] at hb
  obtain ⟨h2, h3⟩ := h s hs
  set k := (p - s.bottom - s.width) / (S.size : ℤ)
  have e1 := S.strictMono_angle.monotone h2
  have e2 := S.strictMono_angle.monotone h3
  rw [angle_add] at e1 e2
  push_cast at e2
  exact ne_of_between (k := k) (by linarith [ha.1, hb.2]) (by linarith [ha.2, hb.1]) m

end Scale

/-- **The segment of type IX.** -/
theorem connect_IX {a : ℝ}
    (ha : a ∈ Ico (modelIX.toScale.angle 13200) (modelIX.toScale.angle 13800)) :
    0 < holeFn a (2 : ℤ) ∧ chartMap (a, ((2 : ℤ) : ℝ)) ∉ modelIX.braid.carrier := by
  have hpos := modelIX.holeFn_pos_of_inBand (p := 13200) (q := 13800) (by decide)
    ⟨ha.1, ha.2.le⟩ ((2 : ℤ) : ℝ)
  refine ⟨hpos, modelIX.toScale.notMem_braidKnot modelIX.turns_pos modelIX.period_pos
    modelIX.slope_eq modelIX.end_eq (List.Subset.refl _) hpos ?_⟩
  exact modelIX.toScale.avoids_low_open (p := 13199) (q := 13800) (by decide) le_rfl
    (le_add_of_nonneg_right (by norm_num))
    ⟨(modelIX.toScale.strictMono_angle (by norm_num)).trans_le ha.1, ha.2⟩

/-- **The segment of type X.** -/
theorem connect_X {a : ℝ}
    (ha : a ∈ Ico (modelX.toScale.angle 1290) (modelX.toScale.angle 1380)) :
    0 < holeFn a (2 : ℤ) ∧ chartMap (a, ((2 : ℤ) : ℝ)) ∉ modelX.braid.carrier := by
  have hpos := modelX.holeFn_pos_of_inBand (p := 1290) (q := 1380) (by decide)
    ⟨ha.1, ha.2.le⟩ ((2 : ℤ) : ℝ)
  refine ⟨hpos, modelX.toScale.notMem_braidKnot modelX.turns_pos modelX.period_pos
    modelX.slope_eq modelX.end_eq (List.Subset.refl _) hpos ?_⟩
  exact modelX.toScale.avoids_low_open (p := 1289) (q := 1380) (by decide) le_rfl
    (le_add_of_nonneg_right (by norm_num))
    ⟨(modelX.toScale.strictMono_angle (by norm_num)).trans_le ha.1, ha.2⟩

end FloerLinks.Greene.Sporadic

end
