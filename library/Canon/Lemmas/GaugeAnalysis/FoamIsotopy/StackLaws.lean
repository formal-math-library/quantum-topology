/-
Stacking of foams is associative and has the cylinders as units, up to isotopy.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Canon.Lemmas.GaugeAnalysis.FoamIsotopy.Basic

/-!
# Laws of stacking up to isotopy

The changes of time that compare the two ways of stacking three foams, and a composite with a
cylinder with the foam alone, are piecewise affine.  Their corners lie where the foams are
products, so they can be rounded there, and the rounded changes of time are isotopies.

## Main results

* `GaugeAnalysis.FoamIsotopy.isIsotopic_stack_cylinder`, `isIsotopic_cylinder_stack`: cylinders are
  units up to isotopy.
* `GaugeAnalysis.FoamIsotopy.isIsotopic_stack_assoc`: stacking is associative up to isotopy.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace GaugeAnalysis.FoamIsotopy

open InstantonWeb

/-- The rounded ramp: zero at negative numbers and the identity beyond `δ`. -/
def ramp (δ u : ℝ) : ℝ :=
  u * Real.smoothTransition (u / δ)

/-- The rounded ramp is smooth. -/
theorem contDiff_ramp (δ : ℝ) : ContDiff ℝ ∞ (ramp δ) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ))

/-- The rounded ramp vanishes at non-positive numbers. -/
theorem ramp_of_nonpos {δ u : ℝ} (hδ : 0 < δ) (hu : u ≤ 0) : ramp δ u = 0 := by
  rw [ramp, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hu hδ.le),
    mul_zero]

/-- The rounded ramp is the identity beyond `δ`. -/
theorem ramp_of_le {δ u : ℝ} (hδ : 0 < δ) (hu : δ ≤ u) : ramp δ u = u := by
  rw [ramp, Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 hu), mul_one]

/-- The rounded ramp lies between the zero function and the positive part. -/
theorem ramp_mem_Icc {δ u : ℝ} (hδ : 0 < δ) : ramp δ u ∈ Icc 0 (max u 0) := by
  rcases le_total u 0 with hu | hu
  · rw [ramp_of_nonpos hδ hu, max_eq_right hu]; simp
  · rw [max_eq_left hu, ramp]
    exact ⟨mul_nonneg hu (Real.smoothTransition.nonneg _),
      mul_le_of_le_one_right hu (Real.smoothTransition.le_one _)⟩

/-- The rounded ramp has a non-negative derivative. -/
theorem deriv_ramp_nonneg {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : 0 ≤ deriv (ramp δ) u := by
  refine Monotone.deriv_nonneg fun a b hab => ?_
  rcases le_total a 0 with ha | ha
  · rw [ramp_of_nonpos hδ ha]
    exact (ramp_mem_Icc hδ).1
  · exact mul_le_mul hab (Real.smoothTransition.monotone ((div_le_div_iff_of_pos_right hδ).2 hab))
      (Real.smoothTransition.nonneg _) (ha.trans hab)

variable {K₀ K₁ K₂ K₃ : Web}

/-- At time `0` a foam shows the web it starts from. -/
theorem mem_carrier_zero (F : Foam K₀ K₁) (x : Space) :
    ((0 : ℝ), x) ∈ F.carrier ↔ x ∈ K₀.carrier := by
  obtain ⟨ε, hε, h⟩ := F.exists_collar
  exact (h 0 x).1 le_rfl hε

/-- At time `1` a foam shows the web it ends at. -/
theorem mem_carrier_one (F : Foam K₀ K₁) (x : Space) :
    ((1 : ℝ), x) ∈ F.carrier ↔ x ∈ K₁.carrier := by
  obtain ⟨ε, hε, h⟩ := F.exists_collar
  exact (h 1 x).2 (by linarith) le_rfl

/-- Up to time `1/2` a composite is its first foam at double speed. -/
theorem mem_stack_of_le (G : Foam K₁ K₂) (F : Foam K₀ K₁) {t : ℝ} (x : Space) (ht : t ≤ 1 / 2) :
    (t, x) ∈ (G.stack F).carrier ↔ (2 * t, x) ∈ F.carrier := by
  simp only [Foam.stack, mem_union, mem_preimage, Foam.rescale_apply, neg_zero, add_zero]
  refine ⟨fun h => h.elim id fun h => ?_, Or.inl⟩
  have h1 : 0 ≤ 2 * t + -1 := (G.subset_slab h).1.1
  have e : 2 * t = 1 := by linarith
  rw [e]
  rw [e, add_neg_cancel] at h
  exact (mem_carrier_one F x).2 ((mem_carrier_zero G x).1 h)

/-- From time `1/2` on a composite is its second foam at double speed. -/
theorem mem_stack_of_ge (G : Foam K₁ K₂) (F : Foam K₀ K₁) {t : ℝ} (x : Space) (ht : 1 / 2 ≤ t) :
    (t, x) ∈ (G.stack F).carrier ↔ (2 * t - 1, x) ∈ G.carrier := by
  simp only [Foam.stack, mem_union, mem_preimage, Foam.rescale_apply, neg_zero, add_zero,
    ← sub_eq_add_neg]
  refine ⟨fun h => h.elim (fun h => ?_) id, Or.inr⟩
  have h1 : 2 * t ≤ 1 := (F.subset_slab h).1.2
  have e : 2 * t = 1 := by linarith
  rw [e] at h ⊢
  rw [sub_self]
  exact (mem_carrier_zero G x).2 ((mem_carrier_one F x).1 h)

/-- In the collar at time `1` a foam shows the web it ends at. -/
theorem exists_collar_right (F : Foam K₀ K₁) : ∃ ε > 0, ∀ (t : ℝ) (x : Space),
    1 - ε < t → t ≤ 1 → ((t, x) ∈ F.carrier ↔ x ∈ K₁.carrier) := by
  obtain ⟨ε, hε, h⟩ := F.exists_collar
  exact ⟨ε, hε, fun t x => (h t x).2⟩

/-- In the collar at time `0` a foam shows the web it starts from. -/
theorem exists_collar_left (F : Foam K₀ K₁) : ∃ ε > 0, ∀ (t : ℝ) (x : Space),
    0 ≤ t → t < ε → ((t, x) ∈ F.carrier ↔ x ∈ K₀.carrier) := by
  obtain ⟨ε, hε, h⟩ := F.exists_collar
  exact ⟨ε, hε, fun t x => (h t x).1⟩

/-- A point of a cylinder is a time in `[0, 1]` and a point of the web. -/
theorem mem_cylinder (K : Web) {t : ℝ} (x : Space) (ht : t ∈ Icc (0 : ℝ) 1) :
    (t, x) ∈ (Foam.cylinder K).carrier ↔ x ∈ K.carrier :=
  ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩

/-- **A cylinder after a foam can be left out up to isotopy.** -/
theorem isIsotopic_cylinder_stack (F : Foam K₀ K₁) :
    F.IsIsotopic ((Foam.cylinder K₁).stack F) := by
  obtain ⟨ε, hε, hcol⟩ := exists_collar_right F
  obtain ⟨η, hη, hηε, hη1⟩ : ∃ η > 0, η < ε ∧ η ≤ 1 / 2 :=
    ⟨min (ε / 2) (1 / 2), by positivity, (min_le_left _ _).trans_lt (by linarith),
      min_le_right _ _⟩
  have hδ : 0 < η / 2 := by linarith
  have hc : 0 < (2 * η)⁻¹ := by positivity
  let φ : ℝ → ℝ := fun t => t / 2 + (2 * η)⁻¹ * ramp (η / 2) (t - (1 - η))
  have hsm : ContDiff ℝ ∞ φ :=
    (contDiff_id.div_const 2).add (contDiff_const.mul
      ((contDiff_ramp _).comp (contDiff_id.sub contDiff_const)))
  have hd : ∀ t, 0 < deriv φ t := fun t => by
    have h : HasDerivAt φ (1 / 2 + (2 * η)⁻¹ * (deriv (ramp (η / 2)) (t - (1 - η)) * 1)) t :=
      ((hasDerivAt_id t).div_const 2).add ((((contDiff_ramp _).differentiable (by simp) _
        ).hasDerivAt.comp t ((hasDerivAt_id t).sub_const _)).const_mul _)
    rw [h.deriv]
    nlinarith [deriv_ramp_nonneg hδ (t - (1 - η))]
  have hφ0 : φ 0 = 0 := by
    simp only [φ]
    rw [ramp_of_nonpos hδ (by linarith)]
    simp
  have hφ1 : φ 1 = 1 := by
    simp only [φ]
    rw [show (1 : ℝ) - (1 - η) = η by ring, ramp_of_le hδ (by linarith)]
    field_simp
    ring
  refine isMovedTo_of_timeChange hsm hd hφ0 hφ1 (fun _ h => F.subset_slab h)
    (fun _ h => Foam.subset_slab _ h) fun t ht x => ?_
  have hmono : StrictMono φ := strictMono_of_deriv_pos hd
  have hle : φ t ≤ 1 := hφ1 ▸ hmono.monotone ht.2
  rcases le_or_gt t (1 - η) with h | h
  · have e : φ t = t / 2 := by
      simp only [φ]
      rw [ramp_of_nonpos hδ (by linarith)]
      simp
    rw [e, mem_stack_of_le _ _ _ (by linarith [ht.2]), show 2 * (t / 2) = t by ring]
  · rw [hcol t x (by linarith) ht.2]
    have hlo : (1 - η) / 2 ≤ φ t := by
      have := mul_nonneg hc.le (ramp_mem_Icc (u := t - (1 - η)) hδ).1
      simp only [φ]
      linarith
    rcases le_total (φ t) (1 / 2) with h' | h'
    · rw [mem_stack_of_le _ _ _ h', hcol _ x (by linarith) (by linarith)]
    · rw [mem_stack_of_ge _ _ _ h', mem_cylinder K₁ x ⟨by linarith, by linarith⟩]

/-- **A cylinder before a foam can be left out up to isotopy.** -/
theorem isIsotopic_stack_cylinder (F : Foam K₀ K₁) :
    F.IsIsotopic (F.stack (Foam.cylinder K₀)) := by
  obtain ⟨ε, hε, hcol⟩ := exists_collar_left F
  obtain ⟨η, hη, hηε, hη1⟩ : ∃ η > 0, η < ε ∧ η ≤ 1 / 2 :=
    ⟨min (ε / 2) (1 / 2), by positivity, (min_le_left _ _).trans_lt (by linarith),
      min_le_right _ _⟩
  have hδ : 0 < η / 2 := by linarith
  have hc : 0 < (2 * η)⁻¹ := by positivity
  let φ : ℝ → ℝ := fun t => t / 2 + 1 / 2 - (2 * η)⁻¹ * ramp (η / 2) (η - t)
  have hsm : ContDiff ℝ ∞ φ :=
    ((contDiff_id.div_const 2).add contDiff_const).sub (contDiff_const.mul
      ((contDiff_ramp _).comp (contDiff_const.sub contDiff_id)))
  have hd : ∀ t, 0 < deriv φ t := fun t => by
    have h : HasDerivAt φ (1 / 2 - (2 * η)⁻¹ * (deriv (ramp (η / 2)) (η - t) * -1)) t :=
      (((hasDerivAt_id t).div_const 2).add_const _).sub ((((contDiff_ramp _).differentiable
        (by simp) _).hasDerivAt.comp t ((hasDerivAt_id t).const_sub _)).const_mul _)
    rw [h.deriv]
    nlinarith [deriv_ramp_nonneg hδ (η - t)]
  have hφ1 : φ 1 = 1 := by
    simp only [φ]
    rw [ramp_of_nonpos hδ (by linarith)]
    norm_num
  have hφ0 : φ 0 = 0 := by
    simp only [φ]
    rw [sub_zero, ramp_of_le hδ (by linarith)]
    field_simp
    ring
  refine isMovedTo_of_timeChange hsm hd hφ0 hφ1 (fun _ h => F.subset_slab h)
    (fun _ h => Foam.subset_slab _ h) fun t ht x => ?_
  have hmono : StrictMono φ := strictMono_of_deriv_pos hd
  have hle : 0 ≤ φ t := hφ0 ▸ hmono.monotone ht.1
  rcases le_or_gt η t with h | h
  · have e : φ t = t / 2 + 1 / 2 := by
      simp only [φ]
      rw [ramp_of_nonpos hδ (by linarith)]
      simp
    rw [e, mem_stack_of_ge _ _ _ (by linarith [ht.1]),
      show 2 * (t / 2 + 1 / 2) - 1 = t by ring]
  · rw [hcol t x ht.1 (by linarith)]
    have hhi : φ t ≤ (1 + η) / 2 := by
      have := mul_nonneg hc.le (ramp_mem_Icc (u := η - t) hδ).1
      simp only [φ]
      linarith
    rcases le_total (φ t) (1 / 2) with h' | h'
    · rw [mem_stack_of_le _ _ _ h', mem_cylinder K₀ x ⟨by linarith, by linarith⟩]
    · rw [mem_stack_of_ge _ _ _ h', hcol _ x (by linarith) (by linarith)]

/-- **Stacking is associative up to isotopy.** -/
theorem isIsotopic_stack_assoc (H : Foam K₂ K₃) (G : Foam K₁ K₂) (F : Foam K₀ K₁) :
    (H.stack (G.stack F)).IsIsotopic ((H.stack G).stack F) := by
  obtain ⟨ε₁, hε₁, hF⟩ := exists_collar_right F
  obtain ⟨ε₂, hε₂, hG⟩ := exists_collar_right G
  obtain ⟨δ, hδ, h₁, h₂, h₃⟩ : ∃ δ > 0, 4 * δ < ε₁ ∧ 4 * δ < ε₂ ∧ δ < 1 / 8 :=
    ⟨min (min ε₁ ε₂ / 8) (1 / 16), by positivity, by
      linarith [min_le_left (min ε₁ ε₂ / 8) (1 / 16), min_le_left ε₁ ε₂], by
      linarith [min_le_left (min ε₁ ε₂ / 8) (1 / 16), min_le_right ε₁ ε₂], by
      linarith [min_le_right (min ε₁ ε₂ / 8) (1 / 16)]⟩
  let φ : ℝ → ℝ := fun t =>
    t / 2 + 1 / 2 - 1 / 2 * ramp δ (1 / 2 - t) - ramp δ (1 / 4 - t)
  have hsm : ContDiff ℝ ∞ φ :=
    (((contDiff_id.div_const 2).add contDiff_const).sub (contDiff_const.mul
      ((contDiff_ramp _).comp (contDiff_const.sub contDiff_id)))).sub
      ((contDiff_ramp _).comp (contDiff_const.sub contDiff_id))
  have hd : ∀ t, 0 < deriv φ t := fun t => by
    have h : HasDerivAt φ (1 / 2 - 1 / 2 * (deriv (ramp δ) (1 / 2 - t) * -1) -
        deriv (ramp δ) (1 / 4 - t) * -1) t :=
      ((((hasDerivAt_id t).div_const 2).add_const _).sub ((((contDiff_ramp _).differentiable
        (by simp) _).hasDerivAt.comp t ((hasDerivAt_id t).const_sub _)).const_mul _)).sub
        (((contDiff_ramp _).differentiable (by simp) _).hasDerivAt.comp t
          ((hasDerivAt_id t).const_sub _))
    rw [h.deriv]
    nlinarith [deriv_ramp_nonneg hδ (1 / 2 - t), deriv_ramp_nonneg hδ (1 / 4 - t)]
  have hφ0 : φ 0 = 0 := by
    simp only [φ]
    rw [ramp_of_le hδ (by linarith), ramp_of_le hδ (by linarith)]
    norm_num
  have hφ1 : φ 1 = 1 := by
    simp only [φ]
    rw [ramp_of_nonpos hδ (by linarith), ramp_of_nonpos hδ (by linarith)]
    norm_num
  refine isMovedTo_of_timeChange hsm hd hφ0 hφ1 (fun _ h => Foam.subset_slab _ h)
    (fun _ h => Foam.subset_slab _ h) fun t _ x => ?_
  obtain ⟨a0, a1⟩ := ramp_mem_Icc (u := 1 / 2 - t) hδ
  obtain ⟨b0, b1⟩ := ramp_mem_Icc (u := 1 / 4 - t) hδ
  rcases le_or_gt (1 / 2) t with ht | ht
  · have e : φ t = t / 2 + 1 / 2 := by
      simp only [φ]
      rw [ramp_of_nonpos hδ (by linarith), ramp_of_nonpos hδ (by linarith)]
      simp
    rw [e, mem_stack_of_ge _ _ _ (by linarith), mem_stack_of_ge _ _ _ (by linarith),
      mem_stack_of_ge _ _ _ (by linarith), show 2 * (2 * (t / 2 + 1 / 2) - 1) - 1 = 2 * t - 1 by
        ring]
  rcases le_or_gt (1 / 4) t with ht' | ht'
  · have eb : ramp δ (1 / 4 - t) = 0 := ramp_of_nonpos hδ (by linarith)
    rw [mem_stack_of_le H _ _ ht.le, mem_stack_of_ge G F _ (by linarith)]
    rcases le_or_gt t (1 / 2 - δ) with h | h
    · have e : φ t = t + 1 / 4 := by
        simp only [φ]
        rw [ramp_of_le hδ (by linarith), eb]
        ring
      rw [e, mem_stack_of_ge _ _ _ (by linarith), mem_stack_of_le _ _ _ (by linarith),
        show 2 * (2 * (t + 1 / 4) - 1) = 2 * (2 * t) - 1 by ring]
    · have hlo : t + 1 / 4 ≤ φ t := by
        rw [max_eq_left (by linarith)] at a1
        simp only [φ]
        linarith
      rw [hG _ x (by linarith) (by linarith), mem_stack_of_ge _ _ _ (by linarith)]
      have hhi : φ t ≤ 3 / 4 := by
        simp only [φ]
        linarith
      rw [mem_stack_of_le _ _ _ (by linarith), hG _ x (by linarith) (by linarith)]
  · have ea : ramp δ (1 / 2 - t) = 1 / 2 - t := ramp_of_le hδ (by linarith)
    rw [mem_stack_of_le H _ _ ht.le, mem_stack_of_le G F _ (by linarith)]
    rcases le_or_gt t (1 / 4 - δ) with h | h
    · have e : φ t = 2 * t := by
        simp only [φ]
        rw [ea, ramp_of_le hδ (by linarith)]
        ring
      rw [e, mem_stack_of_le _ _ _ (by linarith)]
    · have hlo : 2 * t ≤ φ t := by
        rw [max_eq_left (by linarith)] at b1
        simp only [φ]
        linarith
      have hhi : φ t ≤ 1 / 2 := by
        simp only [φ]
        linarith
      rw [hF _ x (by linarith) (by linarith), mem_stack_of_le _ _ _ hhi,
        hF _ x (by linarith) (by linarith)]

end GaugeAnalysis.FoamIsotopy

end
