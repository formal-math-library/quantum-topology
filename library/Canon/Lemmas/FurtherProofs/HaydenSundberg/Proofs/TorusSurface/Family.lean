/-
The family of levels of the equation of two discs with bands, and a path across it.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TorusSurface.Transversal

/-!
# The levels of two discs with bands

The zeros of the equation at each level form a family of levels over the real line, and the path from
the empty level `-4` to the level `4` is transversal to it.

## Main definitions

* `FurtherProofs.HaydenSundberg.bandFamily`: the family.
* `FurtherProofs.HaydenSundberg.levelTime`: the path.

## Main results

* `FurtherProofs.HaydenSundberg.isTransversal_levelTime`.
-/

open scoped ContDiff
open Set Filter Topology Lasagna.GlTwo

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ}

/-- The points at which the equation is smooth. -/
def bandDomain : Set (ℝ × E3) := {p | p.1 < 2 ∨ (⟨p.2 0, p.2 1⟩ : ℂ) ≠ 0}

theorem continuous_axisPoint : Continuous fun p : ℝ × E3 => (⟨p.2 0, p.2 1⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun p : ℝ × E3 => (p.2 0, p.2 1)) (by fun_prop)

theorem continuous_pageCoord : Continuous pageCoord :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun p : ℝ × E3 => (p.2 0 ^ 2 + p.2 1 ^ 2 - p.1, -p.2 2)) (by fun_prop)

theorem isOpen_bandDomain : IsOpen bandDomain :=
  (isOpen_Iio.preimage continuous_fst).union
    (isOpen_compl_singleton.preimage continuous_axisPoint)

/-- The zeros form a closed set. -/
theorem isClosed_bandEq (k : ℕ) : IsClosed {p | bandEq k p = 0} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
  by_cases h : p ∈ bandDomain
  · exact (contDiffAt_bandEq k h).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hp)
  · obtain ⟨h2, hx⟩ : 2 ≤ p.1 ∧ (⟨p.2 0, p.2 1⟩ : ℂ) = 0 := by
      simpa [bandDomain, not_or] using h
    obtain ⟨h0, h1⟩ := Complex.mk.inj (hx : (⟨p.2 0, p.2 1⟩ : ℂ) = ⟨0, 0⟩)
    have hn : 1 < ‖pageCoord p‖ := by
      refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
      rw [pageCoord, h0, h1]
      norm_num
      exact lt_abs.2 (.inl (by linarith))
    filter_upwards [continuous_pageCoord.norm.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hn)]
      with q hq h0 using not_lt.2 (norm_pageCoord_le_one h0) hq

/-- The zeros at a level stay in a ball. -/
theorem norm_le_of_bandEq {p : ℝ × E3} (h : bandEq k p = 0) {R : ℝ} (hR : |p.1| ≤ R) :
    ‖p.2‖ ≤ R + 2 := by
  have h1 := norm_pageCoord_le_one h
  have hre := (abs_le.1 ((Complex.abs_re_le_norm _).trans h1)).2
  have him := (Complex.abs_im_le_norm _).trans h1
  have hre' : p.2 0 ^ 2 + p.2 1 ^ 2 - p.1 ≤ 1 := hre
  have him' : p.2 2 ^ 2 ≤ 1 := by
    rw [show (pageCoord p).im = -p.2 2 from rfl, abs_neg] at him
    exact (sq_le_one_iff_abs_le_one _).2 him
  have hn : ‖p.2‖ ^ 2 = p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hp := (abs_le.1 hR).2
  have hR0 := (abs_nonneg _).trans hR
  nlinarith [norm_nonneg p.2]

/-- The two real equations. -/
def bandPair (k : ℕ) (p : ℝ × E3) : ℝ × ℝ := Complex.equivRealProdCLM (bandEq k p)

theorem bandPair_eq_zero_iff {p : ℝ × E3} : bandPair k p = 0 ↔ bandEq k p = 0 :=
  Complex.equivRealProdCLM.map_eq_zero_iff

/-- The differential of the two real equations along a moving level. -/
theorem surjective_fderiv_bandPair (hk : k ≠ 0) {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) {x : E3} {t : ℝ}
    (h0 : bandEq k (γ t, x) = 0) (hd : γ t = 0 ∨ γ t = 5 / 2 → deriv γ t ≠ 0) :
    Function.Surjective (fderiv ℝ (bandPair k ∘ pathPoint γ) (x, t)) := by
  rw [show bandPair k ∘ pathPoint γ =
    Complex.equivRealProdCLM ∘ fun y : E3 × ℝ => bandEq k (γ y.2, y.1) from rfl,
    ContinuousLinearEquiv.comp_fderiv]
  exact Complex.equivRealProdCLM.surjective.comp (surjective_fderiv_bandEq hk hγ h0 hd)

/-- The family of the levels of two discs with `k` bands. -/
def bandFamily (hk : k ≠ 0) : LevelFamily ℝ where
  dom := univ
  isOpen_dom' := isOpen_univ
  carrier := {p | bandEq k p = 0}
  proper' K _ hK := by
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    exact (hK.prod (isCompact_closedBall (0 : E3) (R + 2))).of_isClosed_subset
      ((isClosed_bandEq k).inter (hK.isClosed.prod isClosed_univ)) fun p hp =>
        ⟨hp.2.1, mem_closedBall_zero_iff.2 (norm_le_of_bandEq hp.1 (hR _ hp.2.1))⟩
  IsEquation U g := U = bandDomain ∧ g = bandPair k
  isEquation' := by
    rintro _ _ ⟨rfl, rfl⟩
    refine ⟨isOpen_bandDomain, fun p hp => (Complex.equivRealProdCLM.contDiff.contDiffAt.comp p
      (contDiffAt_bandEq k hp)).contDiffWithinAt, fun p _ => bandPair_eq_zero_iff.symm,
      fun p hp => ?_⟩
    have h := surjective_fderiv_bandPair hk contDiff_id (x := p.2) (t := p.1) hp.2 fun _ => by
      simp
    have hd : DifferentiableAt ℝ (bandPair k) p :=
      (Complex.equivRealProdCLM.contDiff.contDiffAt.comp p
        (contDiffAt_bandEq k hp.1)).differentiableAt (by simp)
    rw [fderiv_comp (p.2, p.1) hd ((LevelFamily.contDiff_pathPoint contDiff_id).differentiable
      (by simp) _), ContinuousLinearMap.coe_comp] at h
    exact h.of_comp
  exists_equation' p hp _ := ⟨bandDomain, bandPair k, ⟨rfl, rfl⟩, by
    by_cases hx : (⟨p.2 0, p.2 1⟩ : ℂ) = 0
    · exact .inl (by linarith [level_eq_zero_of_axis hp hx])
    · exact .inr hx⟩
  compatible' := by
    rintro _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ p - - - a b ha hb
    rw [ha, hb]
    norm_num [pairDet]

/-- The path from the level `-4` to the level `4`. -/
def levelTime (t : ℝ) : ℝ := 8 * restTime t - 4

theorem contDiff_levelTime : ContDiff ℝ ∞ levelTime :=
  (contDiff_const.mul contDiff_restTime).sub contDiff_const

theorem levelTime_zero : levelTime 0 = -4 := by
  rw [levelTime, restTime_of_nonpos le_rfl]
  norm_num

theorem levelTime_one : levelTime 1 = 4 := by
  rw [levelTime, restTime_of_one_le le_rfl]
  norm_num

theorem levelTime_eq {t : ℝ} (h : 1 / 8 < t) (h' : t < 7 / 8) : levelTime t = 8 * t - 4 := by
  rw [levelTime, restTime_eq_self h h']

/-- Between the levels `-3` and `3` the level moves at the speed `8`. -/
theorem mem_of_levelTime_mem {t : ℝ} (h : levelTime t ∈ Ioo (-3 : ℝ) 3) :
    t ∈ Ioo (1 / 8 : ℝ) (7 / 8) := by
  have h1 : -3 < 8 * restTime t - 4 := h.1
  have h2 : 8 * restTime t - 4 < 3 := h.2
  refine ⟨not_le.1 fun ht => ?_, not_le.1 fun ht => ?_⟩
  · linarith [restTime_le ht]
  · linarith [le_restTime ht]

/-- **The path is transversal to the family.** -/
theorem isTransversal_levelTime (hk : k ≠ 0) : (bandFamily hk).IsTransversal levelTime := by
  obtain ⟨ε, hε, h0, h1⟩ := exists_restTime_eq
  refine ⟨contDiff_levelTime, ⟨ε, hε, fun t ht => ?_, fun t ht => ?_⟩, fun _ => trivial, ?_⟩
  · rw [levelTime, levelTime, h0 t ht, h0 0 hε]
  · rw [levelTime, levelTime, h1 t ht, h1 1 (by linarith)]
  · rintro _ _ ⟨rfl, rfl⟩ ⟨x, t⟩ ⟨-, hz⟩
    refine surjective_fderiv_bandPair hk contDiff_levelTime hz fun h => ?_
    have ht : t ∈ Ioo (1 / 8 : ℝ) (7 / 8) := mem_of_levelTime_mem (by
      rcases h with h | h <;> rw [h] <;> norm_num)
    have he : levelTime =ᶠ[𝓝 t] fun t => 8 * t - 4 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with t ht using levelTime_eq ht.1 ht.2
    rw [he.deriv_eq]
    simp

end FurtherProofs.HaydenSundberg

end
