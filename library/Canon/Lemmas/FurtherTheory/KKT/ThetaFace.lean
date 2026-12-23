/-
The screen integral of the theta graph in the framing anomaly.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.AnomalySeries
import Canon.Lemmas.Manifold3.KKT.Anomaly.WindowIntegrable
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The face of total collision of the theta graph

For two vertices joined by three edges the density of the anomaly on screens is the inverse cube of
the distance, up to a constant, and its integral over a window is elementary.

## Main results

* `FurtherTheory.ThetaFace.graphCoefficient_eq`: the coefficient of a named theta graph is the
  sign of its naming divided by `64 π²`.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Manifold3.KKT
open Jacobi Jacobi.Diagram
open Jacobi.PointClusters (slotPair_involutive mem_tailSlots_iff)
open Jacobi.Convergence (tripleDet solidAngleForm_eq)

noncomputable section

namespace FurtherTheory.ThetaFace

/-- A slot of two vertices. -/
abbrev Slot : Type := Fin 2 × Fin 3

/-- The base direction of a slot, for the slot of the fourth direction `c`. -/
def dirOf (c a : Slot) : Fin 4 := if a = c then 0 else a.2.succ

/-- The value of the test curvature on two vectors of a slot frame. -/
def baseEntry (c a b : Slot) : ℤ :=
  if (a.1 = 0 ∨ a = c) ∧ (b.1 = 0 ∨ b = c) then
    (if dirOf c a = 0 ∧ dirOf c b = 1 then 1 else 0) +
      (if dirOf c a = 2 ∧ dirOf c b = 3 then 1 else 0)
  else 0

/-- The sign of the solid angle on two vectors of a slot frame. -/
def screenEntry (c a b : Slot) : ℤ :=
  if a.1 = 1 ∧ a ≠ c ∧ b.1 = 1 ∧ b ≠ c then
    (if b.2 = a.2 + 1 then 1 else if a.2 = b.2 + 1 then -1 else 0) else 0

/-- The antisymmetrised products of these values, sorted by the numbers of factors of each kind. -/
theorem mixed_sums : ∀ j : Fin 3,
    (∑ σ : Equiv.Perm Slot, (Equiv.Perm.sign σ : ℤ) *
      (baseEntry (1, j) (σ (0, 0)) (σ (1, 0)) * baseEntry (1, j) (σ (0, 1)) (σ (1, 1)) *
        baseEntry (1, j) (σ (0, 2)) (σ (1, 2))) = 0) ∧
    (∑ σ : Equiv.Perm Slot, (Equiv.Perm.sign σ : ℤ) *
      (baseEntry (1, j) (σ (0, 0)) (σ (1, 0)) * baseEntry (1, j) (σ (0, 1)) (σ (1, 1)) *
          screenEntry (1, j) (σ (0, 2)) (σ (1, 2)) +
        baseEntry (1, j) (σ (0, 0)) (σ (1, 0)) * screenEntry (1, j) (σ (0, 1)) (σ (1, 1)) *
          baseEntry (1, j) (σ (0, 2)) (σ (1, 2)) +
        screenEntry (1, j) (σ (0, 0)) (σ (1, 0)) * baseEntry (1, j) (σ (0, 1)) (σ (1, 1)) *
          baseEntry (1, j) (σ (0, 2)) (σ (1, 2))) = 12) ∧
    (∑ σ : Equiv.Perm Slot, (Equiv.Perm.sign σ : ℤ) *
      (baseEntry (1, j) (σ (0, 0)) (σ (1, 0)) * screenEntry (1, j) (σ (0, 1)) (σ (1, 1)) *
          screenEntry (1, j) (σ (0, 2)) (σ (1, 2)) +
        screenEntry (1, j) (σ (0, 0)) (σ (1, 0)) * baseEntry (1, j) (σ (0, 1)) (σ (1, 1)) *
          screenEntry (1, j) (σ (0, 2)) (σ (1, 2)) +
        screenEntry (1, j) (σ (0, 0)) (σ (1, 0)) * screenEntry (1, j) (σ (0, 1)) (σ (1, 1)) *
          baseEntry (1, j) (σ (0, 2)) (σ (1, 2))) = 0) ∧
    (∑ σ : Equiv.Perm Slot, (Equiv.Perm.sign σ : ℤ) *
      (screenEntry (1, j) (σ (0, 0)) (σ (1, 0)) * screenEntry (1, j) (σ (0, 1)) (σ (1, 1)) *
        screenEntry (1, j) (σ (0, 2)) (σ (1, 2))) = 0) := by
  decide +kernel

/-- The antisymmetrised cube of a curvature plus a solid angle on a slot frame. -/
theorem sum_cube (j : Fin 3) (κ s : ℝ) :
    ∑ σ : Equiv.Perm Slot, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 3,
      (κ * baseEntry (1, j) (σ (0, i)) (σ (1, i)) + s * screenEntry (1, j) (σ (0, i)) (σ (1, i))) =
    12 * κ ^ 2 * s := by
  obtain ⟨h0, h1, h2, h3⟩ := mixed_sums j
  have e0 := congrArg (fun z : ℤ => κ ^ 3 * (z : ℝ)) h0
  have e1 := congrArg (fun z : ℤ => κ ^ 2 * s * (z : ℝ)) h1
  have e2 := congrArg (fun z : ℤ => κ * s ^ 2 * (z : ℝ)) h2
  have e3 := congrArg (fun z : ℤ => s ^ 3 * (z : ℝ)) h3
  push_cast at e0 e1 e2 e3
  rw [Finset.mul_sum] at e0 e1 e2 e3
  have e := congrArg₂ (· + ·) (congrArg₂ (· + ·) e0 e1) (congrArg₂ (· + ·) e2 e3)
  simp only [← Finset.sum_add_distrib, mul_zero, add_zero, zero_add] at e
  rw [show 12 * κ ^ 2 * s = κ ^ 2 * s * 12 by ring, ← e]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fin.prod_univ_three]
  ring

/-- A vector of a slot frame over the coordinate directions. -/
theorem slotFrame_eq (c a : Slot) :
    slotFrame (0 : Fin 2) (baseVectors standardDirections) (some c) a =
      if a.1 = 0 ∨ a = c then ((standardDirections (dirOf c a), 0) :
        (Fin 4 → ℝ) × (Fin 2 → R3)) else (0, screenVector a) := by
  by_cases h : a = c
  · simp [slotFrame, baseVectors, dirOf, h]
  · by_cases h0 : a.1 = 0
    · simp [slotFrame, baseVectors, dirOf, h, h0]
    · simp [slotFrame, h, h0]

variable {D : Diagram (Fin 2) Empty} {π : Equiv.Perm (Fin 3)}

/-- The partner of a slot of the second vertex. -/
theorem slotPair_one (hD : ∀ i, D.slotPair (0, i) = (1, π i)) (i : Fin 3) :
    D.slotPair (1, i) = (0, π.symm i) := by
  have h := slotPair_involutive D (0, π.symm i)
  rwa [hD, Equiv.apply_symm_apply] at h

/-- The tails are the slots of the first vertex. -/
theorem tailSlots_eq (hD : ∀ i, D.slotPair (0, i) = (1, π i)) :
    D.tailSlots = {(0 : Fin 2)} ×ˢ (Finset.univ : Finset (Fin 3)) := by
  ext ⟨v, i⟩
  simp only [Diagram.tailSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
    Finset.mem_singleton, and_true]
  fin_cases v
  · simp [hD, Prod.Lex.lt_iff]
  · simp [slotPair_one hD, Prod.Lex.lt_iff]

/-- A naming acts on the product of the edge forms by its sign. -/
theorem edgeForm_theta {M : Type*} [AddCommGroup M] [Module ℝ M]
    (hD : ∀ i, D.slotPair (0, i) = (1, π i)) (β : Slot → M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (w : Slot → M) :
    edgeForm (slotPair_involutive D) (mem_tailSlots_iff D) β w =
      ((Equiv.Perm.sign π : ℤ) : ℝ) * ∑ σ : Equiv.Perm Slot, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin 3, β (0, i) (w (σ (0, i))) (w (σ (1, i))) := by
  set τ : Equiv.Perm Slot :=
    Equiv.prodCongrRight (fun v => if v = 0 then (1 : Equiv.Perm (Fin 3)) else π) with hτ
  have hsign : Equiv.Perm.sign τ = Equiv.Perm.sign π := by
    rw [hτ, Equiv.Perm.sign_prodCongrRight, Fin.prod_univ_two]
    simp
  rw [edgeForm_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  have hsq : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  simp only [Equiv.coe_mulRight, map_mul, hsign, Units.val_mul, Int.cast_mul,
    Equiv.Perm.mul_apply]
  rw [tailSlots_eq hD, Finset.prod_product, Finset.prod_singleton]
  simp only [hD, hτ, Equiv.prodCongrRight_apply, if_true, Equiv.Perm.coe_one, id_eq,
    one_ne_zero, if_false]
  linear_combination (-(((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∏ i : Fin 3, β (0, i) (w (σ (0, i))) (w (σ (1, π i))))) * hsq

/-- The form of an edge on two vectors of a slot frame. -/
theorem edgeValue_eq (hD : ∀ i, D.slotPair (0, i) = (1, π i)) (u : Fin 2 → R3) (hu : u 0 = 0)
    (i j l : Fin 3) (a b : Slot) :
    flatEdgeForm anomalyConstant D.slotPair u (curvaturePair i i) (0, l)
        (slotFrame 0 (baseVectors standardDirections) (some (1, j)) a)
        (slotFrame 0 (baseVectors standardDirections) (some (1, j)) b) =
      anomalyConstant * (u 1 i / ‖u 1‖) * baseEntry (1, j) a b +
        u 1 j / (4 * Real.pi * ‖u 1‖ ^ 3) * screenEntry (1, j) a b := by
  have hdiff : ∀ z : Fin 2 → R3, edgeDifference D.slotPair (0, l) z = z 1 - z 0 := fun z => by
    simp [edgeDifference, hD]
  rw [flatEdgeForm_apply, hdiff, hdiff, hdiff, hu, sub_zero, slotFrame_eq, slotFrame_eq,
    solidAngleForm_eq, Finset.sum_eq_single i (fun m _ hm => by simp [curvaturePair, hm])
      (fun h => absurd (Finset.mem_univ i) h)]
  obtain ⟨v, m⟩ := a
  obtain ⟨w, n⟩ := b
  fin_cases v <;> fin_cases w <;> fin_cases m <;> fin_cases n <;> fin_cases j <;>
    simp [baseEntry, screenEntry, dirOf, curvaturePair, coordinatePair, standardDirections,
      screenVector, tripleDet, Prod.ext_iff] <;> ring

/-- The density of the theta graph on the test curvature of one axis. -/
theorem curvatureCoefficient_theta (hD : ∀ i, D.slotPair (0, i) = (1, π i)) (u : Fin 2 → R3)
    (hu : u 0 = 0) (hne : u ≠ 0) (i : Fin 3) :
    curvatureCoefficient 0 (slotPair_involutive D) (mem_tailSlots_iff D) anomalyConstant u i i =
      ((Equiv.Perm.sign π : ℤ) : ℝ) * 3 * anomalyConstant ^ 2 / Real.pi *
        ((u 1 i) ^ 2 / ‖u 1‖ ^ 5) := by
  have h1 : u 1 ≠ 0 := fun h => hne (funext fun v => by fin_cases v <;> simp [hu, h])
  have hn : ‖u 1‖ ≠ 0 := norm_ne_zero_iff.2 h1
  rw [curvatureCoefficient,
    screenValue_eq_sum _ _ (killsRadial_flatEdgeForm _ _ _ _) hu hne,
    show (Finset.univ.filter fun c : Slot => c.1 ≠ 0) = {(1 : Fin 2)} ×ˢ Finset.univ by decide,
    Finset.sum_product, Finset.sum_singleton]
  have hE : ∀ j, edgeForm (slotPair_involutive D) (mem_tailSlots_iff D)
      (flatEdgeForm anomalyConstant D.slotPair u (curvaturePair i i))
      (slotFrame 0 (baseVectors standardDirections) (some (1, j))) =
        ((Equiv.Perm.sign π : ℤ) : ℝ) * (12 * (anomalyConstant * (u 1 i / ‖u 1‖)) ^ 2 *
          (u 1 j / (4 * Real.pi * ‖u 1‖ ^ 3))) := fun j => by
    rw [edgeForm_theta hD]
    simp only [edgeValue_eq hD u hu i j]
    rw [sum_cube]
  have hρ : ∀ j, gaugeSlope u (screenVector (1, j)) = u 1 j / ‖u 1‖ ^ 2 := fun j => by
    rw [gaugeSlope_apply, Fin.sum_univ_two, Fin.sum_univ_two, hu]
    simp [screenVector, EuclideanSpace.inner_single_right, div_eq_inv_mul]
  simp only [hE, hρ]
  have hsq : ∑ j, u 1 j * u 1 j = ‖u 1‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [sq]
  calc ∑ j, u 1 j / ‖u 1‖ ^ 2 * (((Equiv.Perm.sign π : ℤ) : ℝ) *
        (12 * (anomalyConstant * (u 1 i / ‖u 1‖)) ^ 2 * (u 1 j / (4 * Real.pi * ‖u 1‖ ^ 3))))
      = ((Equiv.Perm.sign π : ℤ) : ℝ) * 3 * anomalyConstant ^ 2 / Real.pi *
          ((u 1 i) ^ 2 / ‖u 1‖ ^ 7) * ∑ j, u 1 j * u 1 j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp
        ring
    _ = _ := by
        rw [hsq]
        field_simp

/-- The inverse cube of the length has integral `4 π` over the shell between one and `e`. -/
theorem integral_shell :
    ∫ y : R3 in {y | y ≠ 0 ∧ Real.log ‖y‖ ∈ Set.Ioo 0 1}, (‖y‖ ^ 3)⁻¹ = 4 * Real.pi := by
  have hm : MeasurableSet {y : R3 | y ≠ 0 ∧ Real.log ‖y‖ ∈ Set.Ioo 0 1} :=
    (measurableSet_singleton 0).compl.inter
      ((Real.measurable_log.comp measurable_norm) measurableSet_Ioo)
  set f : ℝ → ℝ := (Set.Ioo 1 (Real.exp 1)).indicator fun r => (r ^ 3)⁻¹ with hf
  have hind : ({y : R3 | y ≠ 0 ∧ Real.log ‖y‖ ∈ Set.Ioo 0 1}.indicator
      fun y => (‖y‖ ^ 3)⁻¹) = fun y => f ‖y‖ := by
    funext y
    have hiff : (y ≠ 0 ∧ Real.log ‖y‖ ∈ Set.Ioo 0 1) ↔ ‖y‖ ∈ Set.Ioo 1 (Real.exp 1) := by
      constructor
      · rintro ⟨hy, h0, h1⟩
        have hp : 0 < ‖y‖ := norm_pos_iff.2 hy
        exact ⟨(Real.log_pos_iff hp.le).1 h0, (Real.log_lt_iff_lt_exp hp).1 h1⟩
      · rintro ⟨h0, h1⟩
        have hp : 0 < ‖y‖ := one_pos.trans h0
        exact ⟨norm_pos_iff.1 hp, Real.log_pos h0, (Real.log_lt_iff_lt_exp hp).2 h1⟩
    by_cases hy : ‖y‖ ∈ Set.Ioo 1 (Real.exp 1)
    · rw [Set.indicator_of_mem (Set.mem_ofPred_eq ▸ hiff.2 hy), hf, Set.indicator_of_mem hy]
    · have hn : y ∉ {y : R3 | y ≠ 0 ∧ Real.log ‖y‖ ∈ Set.Ioo 0 1} := fun h => hy (hiff.1 h)
      rw [Set.indicator_of_notMem hn, hf, Set.indicator_of_notMem hy]
  rw [← integral_indicator hm, hind, integral_fun_norm_addHaar volume f]
  have hball : (volume.real (Metric.ball (0 : R3) 1)) = 4 * Real.pi / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
    have hp : 0 ≤ Real.pi * 4 / 3 := by positivity
    simp [ENNReal.toReal_ofReal hp]
    ring
  have hrad : ∫ r in Set.Ioi (0 : ℝ), r ^ (3 - 1) • f r = 1 := by
    have e : (fun r : ℝ => r ^ (3 - 1) • f r) =
        (Set.Ioo 1 (Real.exp 1)).indicator fun r => r⁻¹ := by
      funext r
      by_cases hr : r ∈ Set.Ioo 1 (Real.exp 1)
      · have : r ≠ 0 := (one_pos.trans hr.1).ne'
        rw [hf, Set.indicator_of_mem hr, Set.indicator_of_mem hr, smul_eq_mul]
        field_simp
      · rw [hf, Set.indicator_of_notMem hr, Set.indicator_of_notMem hr, smul_zero]
    rw [e, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 (fun r hr => Set.mem_Ioi.2 (one_pos.trans hr.1)),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (Real.one_le_exp zero_le_one),
      integral_inv_of_pos one_pos (Real.exp_pos 1), div_one, Real.log_exp]
  rw [finrank_euclideanSpace_fin, hrad, hball, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- The integral over the window of two vertices is one over the shell. -/
theorem integral_window :
    ∫ x in screenWindow (0 : Fin 2), (‖screenOf 0 x 1‖ ^ 3)⁻¹ = 4 * Real.pi := by
  let _ : Unique {v : Fin 2 // v ≠ 0} :=
    ⟨⟨⟨1, by decide⟩⟩, fun ⟨v, hv⟩ => Subtype.ext (Fin.eq_one_of_ne_zero v hv)⟩
  have h1 : ∀ x : {v : Fin 2 // v ≠ 0} → R3, screenOf 0 x 1 = x default := fun x => by
    simp only [screenOf, one_ne_zero, dite_false]
    exact congrArg x (Unique.eq_default _)
  have hwin : screenWindow (0 : Fin 2) = MeasurableEquiv.funUnique {v : Fin 2 // v ≠ 0} R3 ⁻¹'
      {y | y ≠ 0 ∧ Real.log ‖y‖ ∈ Set.Ioo 0 1} := by
    ext x
    have hg : screenGauge (screenOf 0 x) = Real.log ‖screenOf 0 x 1‖ := by
      rw [screenGauge, Fin.sum_univ_two, screenOf_anchor, norm_zero]
      simp
    have hi : Function.Injective (screenOf 0 x) ↔ screenOf 0 x 1 ≠ 0 := by
      constructor
      · intro h e
        exact absurd (h (e.trans (screenOf_anchor 0 x).symm)) (by decide)
      · intro h v w e
        fin_cases v <;> fin_cases w <;> simp_all
    simp only [screenWindow, Set.mem_ofPred_eq, Set.mem_preimage, hg, hi]
    rw [h1]
    rfl
  rw [hwin, ← integral_shell,
    ← (volume_preserving_funUnique {v : Fin 2 // v ≠ 0} R3).setIntegral_preimage_emb
      (MeasurableEquiv.funUnique {v : Fin 2 // v ≠ 0} R3).measurableEmbedding]
  simp only [h1]
  rfl

/-- The coefficient of a named theta graph. -/
theorem graphCoefficient_eq (hD : ∀ i, D.slotPair (0, i) = (1, π i)) :
    graphCoefficient D = ((Equiv.Perm.sign π : ℤ) : ℝ) / (64 * Real.pi ^ 2) := by
  have hloop : ∀ h ∈ D.tailSlots, (D.slotPair h).1 ≠ h.1 := by
    rintro ⟨v, i⟩ hh
    rw [tailSlots_eq hD, Finset.mem_product, Finset.mem_singleton] at hh
    obtain ⟨rfl, -⟩ := hh
    simp [hD]
  have hS := measurableSet_screenWindow (0 : Fin 2)
  have hint := fun i : Fin 3 => integrableOn_curvatureCoefficient (a := (0 : Fin 2))
    (slotPair_involutive D) (mem_tailSlots_iff D) hloop anomalyConstant i i
  have h6 : 6 * anomalyCoefficient 0 (slotPair_involutive D) (mem_tailSlots_iff D) anomalyConstant =
      ∑ i : Fin 3, coefficientIntegral 0 (slotPair_involutive D) (mem_tailSlots_iff D)
        anomalyConstant i i := by
    simp only [coefficientIntegral_eq, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [coefficientIntegral] at h6
  rw [← integral_finsetSum _ fun i _ => hint i, setIntegral_congr_fun hS
    (g := fun x => ((Equiv.Perm.sign π : ℤ) : ℝ) * 3 * anomalyConstant ^ 2 / Real.pi *
      (‖screenOf 0 x 1‖ ^ 3)⁻¹) fun x hx => ?_, integral_const_mul, integral_window] at h6
  · have hcard : D.tailSlots.card = 3 := by
      rw [tailSlots_eq hD]
      simp
    rw [graphCoefficient, hcard]
    simp only [anomalyConstant] at h6 ⊢
    have hπ := Real.pi_ne_zero
    field_simp at h6 ⊢
    linarith
  · show ∑ i, curvatureCoefficient 0 _ _ _ (screenOf 0 x) i i = _
    have hu := screenOf_anchor (0 : Fin 2) x
    have hne := screenOf_ne_zero hx
    simp only [curvatureCoefficient_theta hD _ hu hne, ← Finset.mul_sum, ← Finset.sum_div]
    rw [← EuclideanSpace.real_norm_sq_eq]
    have h1 : ‖screenOf 0 x 1‖ ≠ 0 := norm_ne_zero_iff.2 fun h =>
      hne (funext fun v => by fin_cases v <;> simp [h])
    field_simp

end FurtherTheory.ThetaFace

end
