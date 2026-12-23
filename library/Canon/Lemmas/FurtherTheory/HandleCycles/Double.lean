import Canon.Lemmas.FurtherTheory.HandleCycles.Crossing
import Canon.Lemmas.FurtherTheory.HandleCycles.HoleRow
import Canon.Lemmas.Surface.RoundDouble
import Canon.Surface.HandleCycles

/-!
# The cycles of the handles of a double

On the double of a disc with a row of holes, wherever the holes are, the circles of the holes, the
closed curves over the lines through their centres and the closed curves over the gaps between them
are cycles of the handles.

## Main results

* `FurtherTheory.HandleCycles.IsHoleRow.exists_isHandleCycles`
-/

open Set Metric Surface Surface.StandardModel Surface.StandardCut

noncomputable section

namespace FurtherTheory.HandleCycles

variable {g : ℕ} {R ρ : ℝ} {a : Fin g → ℝ}

/-- The holes of the standard surface lie in a row. -/
theorem isHoleRow_standard (hg : 0 < g) : IsHoleRow 1 (holeRadius g) (holeCentre g) where
  radius_pos := holeRadius_pos (⟨0, hg⟩ : Fin g)
  outer_pos := one_pos
  lt i j hij := by linarith [six_radius_le hij, holeRadius_pos i]
  inner i := by
    have := holeRadius_pos i
    constructor <;> linarith [neg_one_lt_centre_sub_two_radius i, centre_add_two_radius_lt_one i]

/-- **The cycles of the handles of a double.**  On the double of the disc with a row of holes. -/
theorem IsHoleRow.exists_isHandleCycles (h : IsHoleRow R ρ a) (hg : 0 < g)
    {Φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hΦ : Continuous Φ) (h0 : {w | 0 ≤ Φ w} = holedDisc R ρ a)
    (hz : ∀ w ∈ holedDisc R ρ a, Φ w = 0 ↔
      w 0 ^ 2 + w 1 ^ 2 = R ^ 2 ∨ ∃ i, (w 0 - a i) ^ 2 + w 1 ^ 2 = ρ ^ 2) :
    ∃ U : Set (doubleSet Φ), IsHandleCycles U
      (fun k => if (k : ℕ) = 0 then {p | p.1 0 = a k ∧ 0 < p.1 1} else
        {p | p.1 1 = 0 ∧ (∀ i < k, a i < p.1 0) ∧ p.1 0 < a k})
      (fun k => {p | (p.1 0 - a k) ^ 2 + p.1 1 ^ 2 = ρ ^ 2})
      (fun k => {p | p.1 0 = a k ∧ 0 < p.1 1})
      fun k => if (k : ℕ) = 0 then {p | p.1 0 = a k ∧ 0 < p.1 1} else
        {p | p.1 0 = a k ∧ p.1 1 < 0} := by
  let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => profile g (w 0) (w 1)
  have hΨ : Continuous Ψ := by unfold Ψ profile; fun_prop
  have hΨ0 : {w | 0 ≤ Ψ w} = holedDisc 1 (holeRadius g) (holeCentre g) := by
    ext w
    refine profile_nonneg_iff.trans (and_congr ⟨fun h => by linarith, fun h => by linarith⟩
      (forall_congr' fun i => ?_))
    rw [hole_eq, sub_nonneg]
  have hΨz (w) : Ψ w = 0 ↔
      w 0 ^ 2 + w 1 ^ 2 = 1 ^ 2 ∨ ∃ i, (w 0 - holeCentre g i) ^ 2 + w 1 ^ 2 = holeRadius g ^ 2 := by
    rw [show Ψ w = _ from profile_eq g _ _, mul_eq_zero, Finset.prod_eq_zero_iff, sub_sub,
      sub_eq_zero, one_pow, eq_comm]
    simp [hole_eq, sub_eq_zero]
  have key := h.exists_homeomorph (isHoleRow_standard hg)
  rw [← h0, ← hΨ0] at key
  obtain ⟨X, e, hX, he⟩ := key
  let F : doubleSet Φ ≃ₜ standard g := doubleHomeomorph hΦ hΨ e fun w => by
    rw [hz _ (h0 ▸ w.2), hΨz, (he w).2.2.1]
    simp only [(he w).2.2.2]
  have hF0 (p) : (F p).1 0 = X (p.1 0) := (he (doubleBase p)).1
  have hF1 (p) : SignType.sign ((F p).1 1) = SignType.sign (p.1 1) := (he (doubleBase p)).2.1
  have hF2 (p) (k : Fin g) : ((F p).1 0 - holeCentre g k) ^ 2 + (F p).1 1 ^ 2 = holeRadius g ^ 2 ↔
      (p.1 0 - a k) ^ 2 + p.1 1 ^ 2 = ρ ^ 2 := (he (doubleBase p)).2.2.2 k
  have hc (p) (k : Fin g) : p.1 0 = a k ↔ (F p).1 0 = holeCentre g k := by
    rw [hF0, ← hX, X.injective.eq_iff]
  have hlt (p) (k : Fin g) : a k < p.1 0 ↔ holeCentre g k < (F p).1 0 := by
    rw [hF0, ← hX, X.lt_iff_lt]
  have hlt' (p) (k : Fin g) : p.1 0 < a k ↔ (F p).1 0 < holeCentre g k := by
    rw [hF0, ← hX, X.lt_iff_lt]
  have hpos (p) : 0 < p.1 1 ↔ 0 < (F p).1 1 := by
    rw [← sign_eq_one_iff, ← hF1, sign_eq_one_iff]
  have hneg (p) : p.1 1 < 0 ↔ (F p).1 1 < 0 := by
    rw [← sign_eq_neg_one_iff, ← hF1, sign_eq_neg_one_iff]
  have hzero (p) : p.1 1 = 0 ↔ (F p).1 1 = 0 := by
    rw [← sign_eq_zero_iff, ← hF1, sign_eq_zero_iff]
  obtain ⟨D, hD, -, hcl, -⟩ := exists_isOpenEmbedding_cap g
  refine ⟨_, F, F.symm ∘ D, F.symm.isOpenEmbedding.comp hD, rfl, ?_, fun k => ⟨?_, ?_, fun hk => ?_,
    fun hk => ?_⟩⟩
  · rintro _ ⟨v, hv, rfl⟩ k
    change _ < (F (F.symm (D v)) : EuclideanSpace ℝ (Fin 3)) 0
    rw [F.apply_symm_apply]
    exact (holeCentre_add_holeRadius_lt_level k).trans_le (hcl.le ⟨v, hv, rfl⟩)
  · ext p
    refine ((hF2 p k).symm.trans ⟨fun hp => ⟨?_, hp⟩, fun hp => hp.2⟩)
    exact (pow_eq_zero_iff two_ne_zero).1
      ((F p).2.trans ((hΨz !₂[(F p).1 0, (F p).1 1]).2 (.inr ⟨k, hp⟩)))
  · ext p
    exact and_congr (hc p k) (hpos p)
  · exact ⟨if_pos hk, if_pos hk⟩
  · refine ⟨(if_neg hk).trans ?_, (if_neg hk).trans ?_⟩
    · ext p
      exact and_congr (hc p k) (hneg p)
    · obtain ⟨l, hl⟩ : ∃ l : Fin g, (l : ℕ) + 1 = k := ⟨⟨k - 1, by omega⟩, by simp; omega⟩
      ext p
      refine and_congr (hzero p) (and_congr ?_ (hlt' p k))
      change _ ↔ holeCentre g k - 2 / g < (F p).1 0
      rw [← holeCentre_pred hl]
      refine ⟨fun h => (hlt p l).1 (h l (Fin.lt_def.2 (by omega))), fun h i hi => (hlt p i).2
        ((holeCentre_le_of_le (Fin.le_def.2 ?_)).trans_lt h)⟩
      have := Fin.lt_def.1 hi
      omega

end FurtherTheory.HandleCycles

end
