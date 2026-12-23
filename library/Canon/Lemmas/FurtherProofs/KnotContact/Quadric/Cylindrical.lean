/-
The structures given by a matrix on the contact planes are cylindrical.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cylindrical structures given by a matrix

A vector at a point off the zero section has components in the direction of the Reeb field, in that
of the symplectisation and in the contact plane.  In these components the axioms of a cylindrical
structure are statements on two by two matrices.

## Main definition

* `KnotContact.frameVector x σ τ v w`: the vector with given components.

## Main results

* `KnotContact.isCylindrical_planarStructure`, `KnotContact.isCylindrical_quadricStructure`.
* `KnotContact.quadricStructure_apply_of_eq_zero`: the standard structure is a special case.
-/

open Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- The vector at `x` with the components `σ` and `τ` in the directions of the Reeb field and of the
symplectisation, and `(v, ‖p‖ w)` in the contact plane. -/
def frameVector (x : Phase) (σ τ : ℝ) (v w : Space) : Phase :=
  (σ • direction x + v, ‖x.2‖ • (τ • direction x + w))

variable {a b : Phase → ℝ} {x : Phase}

theorem norm_direction (hx : x.2 ≠ 0) : ‖direction x‖ = 1 := by
  rw [direction, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

theorem norm_smul_direction (hx : x.2 ≠ 0) : ‖x.2‖ • direction x = x.2 :=
  smul_inv_smul₀ (norm_ne_zero_iff.2 hx) _

/-- Every vector has components. -/
theorem exists_frameVector_eq (hx : x.2 ≠ 0) (X : Phase) : ∃ σ τ v w, ⟪direction x, v⟫ = 0 ∧
    ⟪direction x, w⟫ = 0 ∧ frameVector x σ τ v w = X := by
  refine ⟨⟪direction x, X.1⟫, ⟪direction x, ‖x.2‖⁻¹ • X.2⟫, X.1 - ⟪direction x, X.1⟫ • direction x,
    ‖x.2‖⁻¹ • X.2 - ⟪direction x, ‖x.2‖⁻¹ • X.2⟫ • direction x, ?_, ?_, ?_⟩
  · simp [inner_sub_right, inner_smul_right, norm_direction hx]
  · simp [inner_sub_right, inner_smul_right, norm_direction hx]
  · rw [frameVector, add_sub_cancel, add_sub_cancel, smul_inv_smul₀ (norm_ne_zero_iff.2 hx)]

/-- The structure in the components. -/
theorem planarStructure_frameVector (hx : x.2 ≠ 0) {v w : Space} (σ τ : ℝ)
    (hv : ⟪direction x, v⟫ = 0) (hw : ⟪direction x, w⟫ = 0) :
    planarStructure a b x (frameVector x σ τ v w) =
      frameVector x τ (-σ) (a x • v + b x • w) (-(((1 + a x ^ 2) / b x) • v + a x • w)) := by
  have h0 := norm_ne_zero_iff.2 hx
  simp [planarStructure, frameVector, inner_add_right, inner_smul_right, norm_direction hx, hv, hw,
    h0]
  rw [smul_comm ‖x.2‖ σ, norm_smul_direction hx]
  exact ⟨add_assoc _ _ _, by abel⟩

theorem mem_contactSpace_iff_frameVector (hx : x.2 ≠ 0) {X : Phase} : X ∈ contactSpace x ↔
    ∃ v w, ⟪direction x, v⟫ = 0 ∧ ⟪direction x, w⟫ = 0 ∧ frameVector x 0 0 v w = X := by
  have h0 := norm_ne_zero_iff.2 hx
  change ⟪x.2, X.1⟫ = 0 ∧ ⟪x.2, X.2⟫ = 0 ↔ _
  rw [← norm_smul_direction hx]
  refine ⟨fun h => ⟨X.1, ‖x.2‖⁻¹ • X.2, ?_⟩, ?_⟩
  · simpa [inner_smul_left, inner_smul_right, h0, frameVector] using h
  · rintro ⟨v, w, hv, hw, rfl⟩
    simp [frameVector, inner_smul_left, inner_smul_right, hv, hw]

theorem liouvillePairing_frameVector (v w v' w' : Space) :
    liouvillePairing (frameVector x 0 0 v w) (frameVector x 0 0 v' w') =
      ‖x.2‖ * (⟪w, v'⟫ - ⟪w', v⟫) := by
  simp [liouvillePairing, frameVector, inner_smul_left, mul_sub]

theorem direction_scale (x : Phase) {c : ℝ} (hc : 0 < c) :
    direction (x.1, c • x.2) = direction x := by
  simp only [direction, norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1
  field_simp

theorem frameVector_scale (x : Phase) {c : ℝ} (hc : 0 < c) (σ τ : ℝ) (v w : Space) :
    frameVector (x.1, c • x.2) σ τ v w =
      ((frameVector x σ τ v w).1, c • (frameVector x σ τ v w).2) := by
  simp only [frameVector, direction_scale x hc, norm_smul, Real.norm_of_nonneg hc.le, mul_smul]

theorem contDiffOn_norm_snd : ContDiffOn ℝ ∞ (fun x : Phase => ‖x.2‖) {x | x.2 ≠ 0} :=
  contDiffOn_snd.norm ℝ fun _ hx => hx

theorem contDiffOn_direction : ContDiffOn ℝ ∞ direction {x | x.2 ≠ 0} :=
  (contDiffOn_norm_snd.inv fun _ hx => norm_ne_zero_iff.2 hx).smul contDiffOn_snd

/-- **Structures given by a matrix are cylindrical.** -/
theorem isCylindrical_planarStructure (ha : ContDiffOn ℝ ∞ a {x | x.2 ≠ 0})
    (hb : ContDiffOn ℝ ∞ b {x | x.2 ≠ 0}) (hb0 : ∀ x : Phase, x.2 ≠ 0 → 0 < b x)
    (ha' : ∀ (x : Phase) (c : ℝ), x.2 ≠ 0 → 0 < c → a (x.1, c • x.2) = a x)
    (hb' : ∀ (x : Phase) (c : ℝ), x.2 ≠ 0 → 0 < c → b (x.1, c • x.2) = b x) :
    IsCylindrical (planarStructure a b) where
  contDiffOn := by
    refine contDiffOn_clm_apply.2 fun X => ?_
    have hi := contDiffOn_norm_snd.inv fun _ hx => norm_ne_zero_iff.2 hx
    have hσ := contDiffOn_direction.inner ℝ (contDiffOn_const (c := X.1))
    have hτ := hi.smul (contDiffOn_direction.inner ℝ (contDiffOn_const (c := X.2)))
    have hv := (contDiffOn_const (c := X.1)).sub (hσ.smul contDiffOn_direction)
    have hw := (hi.smul (contDiffOn_const (c := X.2))).sub (hτ.smul contDiffOn_direction)
    exact (((hτ.smul contDiffOn_direction).add (ha.smul hv)).add (hb.smul hw)).prodMk
      ((hσ.smul contDiffOn_snd).neg.sub (contDiffOn_norm_snd.smul
        ((((contDiffOn_const.add (ha.pow 2)).div hb fun x hx => (hb0 x hx).ne').smul hv).add
          (ha.smul hw))))
  apply_apply x hx X := by
    obtain ⟨σ, τ, v, w, hv, hw, rfl⟩ := exists_frameVector_eq hx X
    have h0 := (hb0 x hx).ne'
    rw [planarStructure_frameVector hx _ _ hv hw, planarStructure_frameVector hx]
    · simp only [frameVector, Prod.neg_mk]
      refine Prod.ext ?_ ?_ <;> match_scalars <;> field_simp <;> ring
    · simp [inner_add_right, inner_smul_right, hv, hw]
    · simp [inner_add_right, inner_smul_right, hv, hw]
  apply_radial x hx := by
    change _ = (direction x, (0 : Space))
    simpa [frameVector, norm_smul_direction hx] using planarStructure_frameVector (a := a) (b := b)
      hx 0 1 (inner_zero_right _) (inner_zero_right _)
  mapsTo_contact x hx X hX := by
    obtain ⟨v, w, hv, hw, rfl⟩ := (mem_contactSpace_iff_frameVector hx).1 hX
    rw [planarStructure_frameVector hx _ _ hv hw]
    refine (mem_contactSpace_iff_frameVector hx).2 ⟨_, _, ?_, ?_, by rw [neg_zero]⟩
    · simp [inner_add_right, inner_smul_right, hv, hw]
    · simp [inner_add_right, inner_smul_right, hv, hw]
  pairing_pos x hx X hX h := by
    obtain ⟨v, w, hv, hw, rfl⟩ := (mem_contactSpace_iff_frameVector hx).1 hX
    have h0 := hb0 x hx
    rw [planarStructure_frameVector hx _ _ hv hw, neg_zero, liouvillePairing_frameVector]
    have h1 : 0 < ‖v‖ ^ 2 + ‖a x • v + b x • w‖ ^ 2 := by
      by_contra! h2
      obtain rfl : v = 0 := norm_eq_zero.1 (by nlinarith)
      obtain rfl : w = 0 := by simpa [h0.ne'] using h2
      simp [frameVector] at h
    refine mul_pos (norm_pos_iff.2 hx) ((mul_pos_iff_of_pos_left h0).1 (h1.trans_eq ?_))
    simp only [← real_inner_self_eq_norm_sq, inner_neg_left, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm v w]
    field_simp
    ring
  pairing_map x hx X hX Y hY := by
    obtain ⟨v, w, hv, hw, rfl⟩ := (mem_contactSpace_iff_frameVector hx).1 hX
    obtain ⟨v', w', hv', hw', rfl⟩ := (mem_contactSpace_iff_frameVector hx).1 hY
    have h0 := (hb0 x hx).ne'
    rw [planarStructure_frameVector hx _ _ hv hw, planarStructure_frameVector hx _ _ hv' hw',
      neg_zero, liouvillePairing_frameVector, liouvillePairing_frameVector]
    simp only [inner_neg_left, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm v, real_inner_comm w]
    field_simp
    ring
  apply_scale x c hx hc X := by
    obtain ⟨σ, τ, v, w, hv, hw, rfl⟩ := exists_frameVector_eq hx X
    rw [← frameVector_scale x hc, planarStructure_frameVector (smul_ne_zero hc.ne' hx) _ _
      (by rwa [direction_scale x hc]) (by rwa [direction_scale x hc]), frameVector_scale x hc,
      planarStructure_frameVector hx _ _ hv hw, ha' x c hx hc, hb' x c hx hc]

theorem level_scale (x : Phase) {c : ℝ} (hc : 0 < c) : level (x.1, c • x.2) = level x := by
  rw [level, direction_scale x hc, level]

theorem foot_scale (x : Phase) {c : ℝ} (hc : 0 < c) : foot (x.1, c • x.2) = foot x := by
  rw [foot, level_scale x hc, direction_scale x hc, foot]

theorem contDiffOn_level : ContDiffOn ℝ ∞ level {x | x.2 ≠ 0} :=
  contDiffOn_fst.inner ℝ contDiffOn_direction

theorem contDiffOn_foot : ContDiffOn ℝ ∞ foot {x | x.2 ≠ 0} :=
  contDiffOn_fst.sub (contDiffOn_level.smul contDiffOn_direction)

theorem contDiffOn_sqrt_foot :
    ContDiffOn ℝ ∞ (fun x => √(1 + ‖foot x‖ ^ 2)) {x | x.2 ≠ 0} :=
  (contDiffOn_const.add (contDiffOn_foot.norm_sq ℝ)).sqrt fun x _ => by positivity

/-- **The structure of the quadric is cylindrical.** -/
theorem isCylindrical_quadricStructure {κ : Space → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (h : ∀ q, κ q ∈ Icc (0 : ℝ) 1) : IsCylindrical (quadricStructure κ) := by
  have hκ' : ContDiffOn ℝ ∞ (fun x : Phase => κ x.1) {x | x.2 ≠ 0} :=
    (hκ.comp contDiff_fst).contDiffOn
  have hc (x : Phase) : 0 < √(1 + ‖foot x‖ ^ 2) := by positivity
  refine isCylindrical_planarStructure ?_ ?_ (fun x _ => ?_) (fun x c _ hc => ?_) fun x c _ hc => ?_
  · exact ((hκ'.mul contDiffOn_level).div contDiffOn_sqrt_foot fun x _ => (hc x).ne').neg
  · exact (contDiffOn_const.sub hκ').add (hκ'.mul (contDiffOn_sqrt_foot.add
      ((contDiffOn_level.pow 2).div contDiffOn_sqrt_foot fun x _ => (hc x).ne')))
  · have h1 : 1 ≤ √(1 + ‖foot x‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖foot x‖])
    have h2 : 0 ≤ level x ^ 2 / √(1 + ‖foot x‖ ^ 2) := by positivity
    nlinarith [(h x.1).1, (h x.1).2]
  · simp only [level_scale x hc, foot_scale x hc]
  · simp only [level_scale x hc, foot_scale x hc]

theorem quadricStructure_apply_of_eq_zero {κ : Space → ℝ} {x : Phase} (hx : x.2 ≠ 0)
    (h : κ x.1 = 0) (v : Phase) :
    quadricStructure κ x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)) := by
  obtain ⟨σ, τ, v, w, hv, hw, rfl⟩ := exists_frameVector_eq hx v
  rw [quadricStructure, planarStructure_frameVector hx _ _ hv hw]
  simp [frameVector, h, norm_ne_zero_iff.2 hx, add_comm]

end KnotContact

end
