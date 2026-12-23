/-
Bounds for the configurations at which no edge of a join vanishes.
-/
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.JoinSign
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.SeamForm

/-!
# Configurations at which no edge vanishes

If no edge of a join and none of the boundary fields vanishes, then the points lie in a bounded part
of the half space, and the boundary fields are not where the maps of the edges to them are flat.

## Main results

* `FurtherProofs.SeamWheel.norm_le_of_sum_edgeForm_ne_zero`: the bound for the bulk points.
* `FurtherProofs.SeamWheel.AtPlaces.injective`: the places of the boundary fields.
* `FurtherProofs.SeamWheel.exists_sum_edgeForm_eq_zero`: **some edge vanishes** where a map is
  flat.
-/

open BVBFV Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.SeamWheel

theorem norm_le_of_cornerMap_ne_zero {σ : E₄ → ℝ} {c a : Fin (3 + 1) → ℝ} {i j : Fin (3 + 1)}
    {P : ConfigurationVector 3 3 3} {p p' : Fin 3 ⊕ Fin 3} (hσ : ∀ u, 0 ≤ σ u)
    (h : coordinateDet (pairFactor (cornerMap σ c a i j) p p' P) ≠ 0) :
    ‖(configurationPosition p P : E₄)‖ ≤ 800 ∧ ‖(configurationPosition p' P : E₄)‖ ≤ 800 := by
  have h0 : cornerMap σ c a i j (configurationPosition p P, configurationPosition p' P) 0 ≠ 0 :=
    fun h0 => h (coordinateDet_pairFactor_eq_zero (cornerMap_nonneg hσ) h0)
  have h1 : cornerWeight σ 0 (configurationPosition p P, configurationPosition p' P) ≠ 0 :=
    left_ne_zero_of_mul h0
  exact norm_le_of_cornerWeight_ne_zero (z := (configurationPosition p P,
    configurationPosition p' P)) h1

theorem norm_le_of_leafMap_ne_zero {P : ConfigurationVector 3 3 3} {k u j : Fin 3}
    (h : coordinateDet (pairFactor (leafMap k) (Sum.inl u) (Sum.inr j) P) ≠ 0) :
    ‖P.1 u‖ ≤ 800 := by
  have h0 : window 200 (P.1 u) * outerBox k (horizontalLift 3 (P.2 j)) ≠ 0 := fun h0 =>
    h (coordinateDet_pairFactor_eq_zero
      (fun z => mul_nonneg (window_nonneg _) (boxPlateau_nonneg _)) h0)
  exact norm_le_of_boxPlateau_ne_zero (fun _ => by norm_num) (fun _ => by norm_num)
    (left_ne_zero_of_mul h0)

theorem norm_le_of_lastMap_ne_zero {P : ConfigurationVector 3 3 3} {u j : Fin 3}
    (h : coordinateDet (pairFactor lastMap (Sum.inl u) (Sum.inr j) P) ≠ 0) : ‖P.1 u‖ ≤ 800 := by
  have h0 : scaleBox (P.1 u) * slopeBox 2 (horizontalLift 3 (P.2 j)) ≠ 0 := fun h0 =>
    h (coordinateDet_pairFactor_eq_zero lastMap_nonneg h0)
  exact norm_le_of_boxPlateau_ne_zero (fun k => by fin_cases k <;> norm_num)
    (fun k => by fin_cases k <;> norm_num) (left_ne_zero_of_mul h0)

/-- The bulk points from which edges start are near the seam. -/
theorem norm_le_of_sum_edgeForm_ne_zero {P : ConfigurationVector 3 3 3} {u : Fin 3}
    {p : Fin 3 ⊕ Fin 3} (h : ∑ i, edgeForm P u p i ≠ 0) : ‖P.1 u‖ ≤ 800 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rcases p with v | j
  · match i, hi with
    | 0, hi => exact absurd rfl hi
    | 1, hi => exact absurd rfl hi
    | 2, hi => exact (norm_le_of_cornerMap_ne_zero (fun _ => zero_le_one) hi).1
    | 3, hi => exact (norm_le_of_cornerMap_ne_zero (fun _ => zero_le_one) hi).1
    | 4, hi =>
      exact (norm_le_of_cornerMap_ne_zero (fun u => Real.smoothTransition.nonneg (u 1)) hi).2
    | 5, hi => exact absurd rfl hi
  · match i, hi with
    | 0, hi => exact norm_le_of_leafMap_ne_zero hi
    | 1, hi => exact norm_le_of_leafMap_ne_zero hi
    | 2, hi => exact absurd rfl hi
    | 3, hi => exact absurd rfl hi
    | 4, hi => exact absurd rfl hi
    | 5, hi => exact norm_le_of_lastMap_ne_zero hi

/-- The product of the volume forms vanishes unless all boundary fields are at their places. -/
theorem atPlaces_of_ne_zero {P : ConfigurationVector 3 3 3} {T : Fin 3 × Fin 2 → Fin 3 ⊕ Fin 3}
    {r : ℝ} (h : slopeBox 0 (horizontalLift 3 (P.2 0)) * slopeBox 1 (horizontalLift 3 (P.2 1)) *
      (r * wedgeValue (joinForms P T) (configurationBasis 3 3 3)) ≠ 0) :
    AtPlaces P ∧ ∀ s, ∑ i, edgeForm P s.1 (T s) i ≠ 0 := by
  have h1 := right_ne_zero_of_mul (right_ne_zero_of_mul h)
  refine ⟨⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), fun h2 => h1 ?_⟩, fun s hs =>
      h1 (wedgeValue_joinForms_eq_zero hs _)⟩
  exact wedgeValue_eq_zero_of_mem (q := 3)
    (List.mem_cons.2 (Or.inl (by rw [coordinateDet_field_eq_zero h2]))) _

/-- The places of the boundary fields are bounded and differ. -/
theorem AtPlaces.injective {P : ConfigurationVector 3 3 3} (h : AtPlaces P) :
    (∀ j, ‖horizontalLift 3 (P.2 j)‖ < 1000) ∧ Function.Injective P.2 := by
  obtain ⟨h0, h1, h2⟩ := h
  have b0 := slopeBox_bounds h0
  have b1 := slopeBox_bounds h1
  have b2 := outerBox_bounds h2
  have n0 : ‖horizontalLift 3 (P.2 0)‖ ≤ 800 := norm_le_of_boxPlateau_ne_zero
    (fun k => by fin_cases k <;> norm_num) (fun k => by fin_cases k <;> norm_num) h0
  have n1 : ‖horizontalLift 3 (P.2 1)‖ ≤ 800 := norm_le_of_boxPlateau_ne_zero
    (fun k => by fin_cases k <;> norm_num) (fun k => by fin_cases k <;> norm_num) h1
  have n2 : ‖horizontalLift 3 (P.2 2)‖ ≤ 800 := norm_le_of_boxPlateau_ne_zero
    (fun k => by norm_num) (fun k => by fin_cases k <;> norm_num) h2
  norm_num at b0 b1 b2
  constructor
  · intro j
    fin_cases j
    exacts [n0.trans_lt (by norm_num), n1.trans_lt (by norm_num), n2.trans_lt (by norm_num)]
  · intro j j' hj
    have h3 := congrArg (fun p => horizontalLift 3 p 1) hj
    fin_cases j <;> fin_cases j' <;> first | rfl | (exfalso; dsimp at h3; linarith)

theorem slopeBox_eq_zero {j : Fin 3} {u : E₄} (hu : 1000 ≤ ‖u‖) : slopeBox j u = 0 := by
  by_contra h
  refine absurd (hu.trans (norm_le_of_boxPlateau_ne_zero (fun k => ?_) (fun k => ?_) h))
    (by norm_num)
  · fin_cases k <;> norm_num
  · have hj : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.2
    have hj' : (0 : ℝ) ≤ 10 * (j : ℕ) + 2 := by positivity
    fin_cases k <;> simp [abs_of_nonneg hj'] <;> linarith

/-- Bulk points at which edges from bulk points end are in the inner window. -/
theorem abs_lt_of_sum_edgeForm_ne_zero {P : ConfigurationVector 3 3 3} {u v : Fin 3}
    (h : ∑ i, edgeForm P u (Sum.inl v) i ≠ 0) (k : Fin (3 + 1)) : |P.1 v k| < 200 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hc : ∀ {σ : E₄ → ℝ} {c a : Fin (3 + 1) → ℝ} {i j : Fin (3 + 1)} {p p' : Fin 3 ⊕ Fin 3},
      (∀ u, 0 ≤ σ u) → coordinateDet (pairFactor (cornerMap σ c a i j) p p' P) ≠ 0 →
        cornerMap σ c a i j (configurationPosition p P, configurationPosition p' P) 0 ≠ 0 :=
    fun hσ h h0 => h (coordinateDet_pairFactor_eq_zero (cornerMap_nonneg hσ) h0)
  match i, hi with
  | 0, hi => exact absurd rfl hi
  | 1, hi => exact absurd rfl hi
  | 2, hi => exact (of_cornerMap_ne_zero (hc (fun _ => zero_le_one) hi) k).2.1
  | 3, hi => exact (of_cornerMap_ne_zero (hc (fun _ => zero_le_one) hi) k).2.1
  | 4, hi =>
    exact (of_cornerMap_ne_zero (hc (fun u => Real.smoothTransition.nonneg (u 1)) hi) k).1
  | 5, hi => exact absurd rfl hi

/-- **Some edge vanishes** if one of the first two boundary fields is where the map of the edges to
it is flat. -/
theorem exists_sum_edgeForm_eq_zero {P : ConfigurationVector 3 3 3}
    (T : Fin 3 × Fin 2 ≃ Fin 3 ⊕ Fin 3) {j : Fin 3} (hj : j ≠ 2)
    (h : slopeBox j (horizontalLift 3 (P.2 j)) ≠ 0)
    (h' : fderiv ℝ (outerBox j) (horizontalLift 3 (P.2 j)) (EuclideanSpace.single 1 1) = 0) :
    ∃ s, ∑ i, edgeForm P s.1 (T s) i = 0 := by
  by_contra! hne
  set s := T.symm (Sum.inr j) with hs
  have h1 := hne s
  rw [hs, Equiv.apply_symm_apply, ← hs, sum_edgeForm_inr] at h1
  have h2 : ∀ k, |P.1 s.1 k| < 200 := by
    have h3 := hne (T.symm (Sum.inl s.1))
    rw [Equiv.apply_symm_apply] at h3
    exact abs_lt_of_sum_edgeForm_ne_zero h3
  have hflat : coordinateDet (pairFactor (leafMap j) (Sum.inl s.1) (Sum.inr j) P) = 0 := by
    set D := fderiv ℝ (outerBox j) (horizontalLift 3 (P.2 j))
    refine coordinateDet_eq_zero (D (EuclideanSpace.single 2 1)) (D (EuclideanSpace.single 3 1))
      fun e => ?_
    have h3 : pairFactor (leafMap j) (Sum.inl s.1) (Sum.inr j) P e =
        ![D (horizontalLift 3 (e.2 j)), horizontalLift 3 (e.2 j) 2, horizontalLift 3 (e.2 j) 3] :=
      fderiv_leafMap_apply (z := (P.1 s.1, horizontalLift 3 (P.2 j))) h2
        (e.1 s.1, horizontalLift 3 (e.2 j))
    have h4 : horizontalLift 3 (e.2 j) = ∑ k, horizontalLift 3 (e.2 j) k •
        EuclideanSpace.single k (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    rw [h3]
    show D (horizontalLift 3 (e.2 j)) = _ * horizontalLift 3 (e.2 j) 2 +
      _ * horizontalLift 3 (e.2 j) 3
    conv_lhs => rw [h4]
    rw [map_sum, Fin.sum_univ_four, map_smul, map_smul, map_smul, map_smul, h',
      horizontalLift_apply_zero]
    simp only [smul_eq_mul]
    ring
  have b0 := slopeBox_bounds h
  have ho : ∀ {i : Fin 3} {w : E₄}, ¬ (10 * (i : ℕ) - 2 < w 1 ∧ w 1 < 10 * (i : ℕ) + 2) →
      outerBox i w = 0 := fun h => by_contra fun h' => h (outerBox_bounds h')
  have h5 : coordinateDet (pairFactor lastMap (Sum.inl s.1) (Sum.inr j) P) = 0 := by
    refine coordinateDet_lastMap_eq_zero (by_contra fun h6 => ?_)
    have h7 := slopeBox_bounds h6
    have hj1 : ((j : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast Nat.le_of_lt_succ (lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
        fun h => hj (Fin.ext h))
    norm_num at h7
    linarith
  refine h1 ?_
  rcases (by decide : ∀ j : Fin 3, j ≠ 2 → j = 0 ∨ j = 1) j hj with rfl | rfl
  · rw [hflat, h5, coordinateDet_leafMap_eq_zero (i := 1) (ho fun h => by
      norm_num at h b0; linarith), add_zero, add_zero]
  · rw [hflat, h5, coordinateDet_leafMap_eq_zero (i := 0) (ho fun h => by
      norm_num at h b0; linarith), add_zero, add_zero]

end FurtherProofs.SeamWheel

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
