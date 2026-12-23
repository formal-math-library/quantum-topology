/-
Tubes and horoballs of the commuting classes of a discrete group.
-/
import Canon.Lemmas.Hyperbolic.ThickTriangulation.Threshold
import Canon.Lemmas.Hyperbolic.LiftedHolonomy
import Canon.Lemmas.Hyperbolic.SiteCells.CuspSites
import Canon.Lemmas.Hyperbolic.ThinPart

/-!
# Tubes and horoballs

In a discrete subgroup of `SL(2, ℂ)` that holds `-1` and has no other torsion every other element
is diagonal or a translation in some frame, and commuting elements share the axis or the fixed
point. The wide tubes and the horoballs are where these move points little; by the collar lemma
those of different classes are far apart, and outside all of them nothing moves a point little.

## Main results

* `Hyperbolic.ThickTriangulation.exists_frame`, `isAxial_of_commute`,
  `apply_one_zero_of_commute`, `not_commute_axial_trans`: frames of commuting elements.
* `Hyperbolic.ThickTriangulation.tubeRadius_isAxial_mul`, `cuspWidth_smul_congruence`: the tube and
  the horoball do not depend on the frame.
* `Hyperbolic.ThickTriangulation.exists_thick`, `IsLift.le_cosh_dist_of_inTube`: displacements
  outside and near the border of the tubes.
-/

noncomputable section

open Complex Matrix MatrixGroups Set
open scoped Pointwise

namespace Hyperbolic.ThickTriangulation

open Jorgensen SiteCells

/-- A discrete subgroup of `SL(2, ℂ)` that holds `-1` and has no other torsion: the preimage of a
discrete torsion-free group of isometries. -/
structure IsLift (H : Subgroup SL(2, ℂ)) : Prop where
  discrete : DiscreteTopology H
  neg_mem : -1 ∈ H
  eq_of_pow : ∀ g ∈ H, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1 ∨ g = -1

variable {H : Subgroup SL(2, ℂ)} (hH : IsLift H)

/-- A matrix and its negative move points alike. -/
theorem neg_smul_point (A : SL(2, ℂ)) (p : UpperHalfSpace) : (-A) • p = A • p :=
  DFunLike.congr_fun (moebius_neg A) p

/-- An element in a frame moves a point as its matrix moves the point in the frame. -/
theorem dist_frame_smul (P M : SL(2, ℂ)) (p : UpperHalfSpace) :
    dist p ((P⁻¹ * M * P) • p) = dist (P • p) (M • P • p) := by
  rw [mul_smul, mul_smul, ← dist_smul P, smul_inv_smul]

/-- The diagonal entries of a commuting pair in a frame. -/
theorem commute_frame {P A B : SL(2, ℂ)} (h : Commute (P⁻¹ * A * P) B) :
    Commute A (P * B * P⁻¹) := by
  have := h.map (MulAut.conj P)
  simpa [MulAut.conj_apply, mul_assoc] using this

/-- A matrix commuting with a diagonal one with distinct eigenvalues is diagonal. -/
theorem offDiag_eq_zero {u : ℂˣ} (hu : (u : ℂ) ^ 2 ≠ 1) {Z : SL(2, ℂ)}
    (hZ : Commute (diagHom u) Z) : Z 0 1 = 0 ∧ Z 1 0 = 0 := by
  obtain ⟨d00, d01, d10, d11⟩ := diagHom_apply u
  have a1 := congrArg (fun g : SL(2, ℂ) => g 0 1) hZ.eq
  have a2 := congrArg (fun g : SL(2, ℂ) => g 1 0) hZ.eq
  simp only [mul_apply_two, d00, d01, d10, d11] at a1 a2
  have hne : (u : ℂ) - (u : ℂ)⁻¹ ≠ 0 := fun hv => hu (by
    field_simp at hv
    linear_combination hv)
  constructor
  · exact (mul_eq_zero.1 (by linear_combination a1 :
      ((u : ℂ) - (u : ℂ)⁻¹) * Z 0 1 = 0)).resolve_left hne
  · exact (mul_eq_zero.1 (by linear_combination -a2 :
      ((u : ℂ) - (u : ℂ)⁻¹) * Z 1 0 = 0)).resolve_left hne

/-- A matrix commuting with a translation fixes infinity and has equal diagonal entries. -/
theorem eq_of_commute_translation {w : ℂ} (hw : w ≠ 0) {Z : SL(2, ℂ)}
    (hZ : Commute (affineMatrix 0 w) Z) : Z 1 0 = 0 ∧ Z 1 1 = Z 0 0 := by
  obtain ⟨a, b, c, d⟩ := affineMatrix_apply 0 w
  have a1 := congrArg (fun g : SL(2, ℂ) => g 0 0) hZ.eq
  have a2 := congrArg (fun g : SL(2, ℂ) => g 0 1) hZ.eq
  simp only [mul_apply_two, a, b, c, d, zero_div, neg_zero, Complex.exp_zero, mul_one] at a1 a2
  exact ⟨(mul_eq_zero.1 (by linear_combination a1 : w * Z 1 0 = 0)).resolve_left hw,
    sub_eq_zero.1 ((mul_eq_zero.1 (by linear_combination a2 :
      w * (Z 1 1 - Z 0 0) = 0)).resolve_left hw)⟩

/-- **Commuting axial elements have one axis.** -/
theorem isAxial_of_commute {P Q : SL(2, ℂ)} {u v : ℂˣ} (hu : (u : ℂ) ^ 2 ≠ 1)
    (hv : (v : ℂ) ^ 2 ≠ 1) (h : Commute (P⁻¹ * diagHom u * P) (Q⁻¹ * diagHom v * Q)) :
    IsAxial (P * Q⁻¹) := by
  have h1 := commute_frame h
  rw [show P * (Q⁻¹ * diagHom v * Q) * P⁻¹ = (P * Q⁻¹) * diagHom v * (P * Q⁻¹)⁻¹ by group] at h1
  generalize P * Q⁻¹ = M at h1 ⊢
  obtain ⟨e01, e10⟩ := offDiag_eq_zero hu h1
  obtain ⟨-, c01, c10, -⟩ := conj_diag_apply v M
  rw [c01] at e01
  rw [c10] at e10
  have hne : (v : ℂ) - (v : ℂ)⁻¹ ≠ 0 := fun h' => hv (by
    field_simp at h'
    linear_combination h')
  have hd := det_eq M
  simp only [neg_eq_zero, mul_eq_zero, hne, or_false] at e01 e10
  rcases e01 with h00 | h01
  · exact .inr ⟨h00, e10.resolve_left fun h10 => by simp [h00, h10] at hd⟩
  · exact .inl ⟨h01, e10.resolve_right fun h11 => by simp [h01, h11] at hd⟩

/-- An axial element and a translation do not commute. -/
theorem not_commute_axial_trans {P Q : SL(2, ℂ)} {u : ℂˣ} {w : ℂ} (hu : (u : ℂ) ^ 2 ≠ 1)
    (hw : w ≠ 0) : ¬ Commute (P⁻¹ * diagHom u * P) (Q⁻¹ * affineMatrix 0 w * Q) := fun h => by
  have h1 := commute_frame h.symm
  obtain ⟨e10, e11⟩ := eq_of_commute_translation hw h1
  have hd := det_eq (Q * (P⁻¹ * diagHom u * P) * Q⁻¹)
  rw [e10, e11, mul_zero, sub_zero, ← sq] at hd
  have htr : (Q * (P⁻¹ * diagHom u * P) * Q⁻¹ : SL(2, ℂ)).val.trace = (diagHom u).val.trace := by
    rw [trace_conj, show P⁻¹ * diagHom u * P = P⁻¹ * diagHom u * P⁻¹⁻¹ by rw [inv_inv], trace_conj]
  rw [Matrix.trace_fin_two, e11] at htr
  have h2 := trace_sq_diag u
  rw [← htr] at h2
  have h3 : ((u : ℂ) - (u : ℂ)⁻¹) ^ 2 = 0 := by linear_combination 4 * hd - h2
  refine hu ?_
  rw [sq_eq_zero_iff, sub_eq_zero] at h3
  field_simp at h3
  linear_combination h3

/-- **Commuting translations fix one point.** -/
theorem apply_one_zero_of_commute {P Q : SL(2, ℂ)} {w w' : ℂ} (hw : w ≠ 0) (hw' : w' ≠ 0)
    (h : Commute (P⁻¹ * affineMatrix 0 w * P) (Q⁻¹ * affineMatrix 0 w' * Q)) :
    (P * Q⁻¹) 1 0 = 0 := by
  have h1 := commute_frame h
  rw [show P * (Q⁻¹ * affineMatrix 0 w' * Q) * P⁻¹ =
    (P * Q⁻¹) * affineMatrix 0 w' * (P * Q⁻¹)⁻¹ by group] at h1
  generalize P * Q⁻¹ = M at h1 ⊢
  obtain ⟨e10, -⟩ := eq_of_commute_translation hw h1
  obtain ⟨a, b, c, d⟩ := affineMatrix_apply 0 w'
  obtain ⟨i00, -, i10, -⟩ := inv_apply_two M
  simp only [mul_apply_two, a, b, c, d, i00, i10, zero_div, neg_zero, Complex.exp_zero,
    mul_one] at e10
  have : w' * M 1 0 ^ 2 = 0 := by linear_combination -e10
  simpa [hw'] using this

include hH

/-- An axial element does not preserve the height. -/
theorem IsLift.norm_ne_one {P : SL(2, ℂ)} {u : ℂˣ} (hu : u ∈ axialPart H P) :
    ‖(u : ℂ)‖ ≠ 1 := by
  have := hH.discrete
  have := discreteTopology_map_conj H P
  exact Jorgensen.norm_ne_one (torsionFree_map_conj hH.eq_of_pow P)
    ⟨_, hu.1, by simp [MulAut.conj_apply, mul_assoc]⟩ hu.2

/-- **Every element other than `±1` is diagonal or a translation in some frame.** -/
theorem exists_frame {B : SL(2, ℂ)} (hB : B ∈ H) (h1 : B ≠ 1) (h2 : B ≠ -1) :
    ∃ P : SL(2, ℂ), (∃ u ∈ axialPart H P, B = P⁻¹ * diagHom u * P) ∨
      ∃ w ∈ transPart H P, ∀ p : UpperHalfSpace, B • p = (P⁻¹ * affineMatrix 0 w * P) • p := by
  obtain ⟨P, ⟨u, hu, e⟩ | ⟨s, hs, e⟩⟩ := exists_conj_normalForm h1 h2
  all_goals rw [mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq, ← mul_assoc] at e
  · exact ⟨P, .inl ⟨u, ⟨e ▸ hB, hu⟩, e⟩⟩
  obtain rfl | rfl := sq_eq_one_iff.1 hs
  · have ej : jordanBlock 1 hs = affineMatrix 0 1 := by
      obtain ⟨a, b, c, d⟩ := affineMatrix_apply 0 1
      obtain ⟨a', b', c', d'⟩ := jordanBlock_apply 1 hs
      refine ext_two ?_ ?_ ?_ ?_ <;> simp [a, b, c, d, a', b', c', d']
    rw [ej] at e
    exact ⟨P, .inr ⟨1, ⟨e ▸ hB, one_ne_zero⟩, fun p => by rw [e]⟩⟩
  · have ej : jordanBlock (-1) hs = -affineMatrix 0 (-1) := by
      obtain ⟨a, b, c, d⟩ := affineMatrix_apply 0 (-1)
      obtain ⟨a', b', c', d'⟩ := jordanBlock_apply (-1) hs
      refine ext_two ?_ ?_ ?_ ?_ <;> simp [a, b, c, d, a', b', c', d']
    rw [ej, mul_neg, neg_mul] at e
    refine ⟨P, .inr ⟨-1, ⟨?_, by simp⟩, fun p => by rw [e, neg_smul_point]⟩⟩
    have := H.mul_mem hH.neg_mem hB
    rwa [e, neg_mul_neg, one_mul] at this

omit hH in
/-- An element commuting with an axial one is diagonal in its frame. -/
theorem exists_mem_axialPart_of_commute {P B : SL(2, ℂ)} {u : ℂˣ} (hu : u ∈ axialPart H P)
    (hB : B ∈ H) (h1 : B ≠ 1) (h2 : B ≠ -1) (h : Commute (P⁻¹ * diagHom u * P) B) :
    ∃ v ∈ axialPart H P, B = P⁻¹ * diagHom v * P := by
  obtain ⟨z01, z10⟩ := offDiag_eq_zero hu.2 (commute_frame h)
  have hd := det_eq (P * B * P⁻¹)
  rw [z01, zero_mul, sub_zero] at hd
  set Z := P * B * P⁻¹ with hZ
  let v : ℂˣ := Units.mk0 (Z 0 0) (left_ne_zero_of_mul_eq_one hd)
  have e : Z = diagHom v := by
    obtain ⟨a, b, c, d⟩ := diagHom_apply v
    refine ext_two a.symm (z01.trans b.symm) (z10.trans c.symm) ?_
    rw [d]
    exact eq_inv_of_mul_eq_one_right hd
  have eB : B = P⁻¹ * diagHom v * P := by rw [← e, hZ]; group
  refine ⟨v, ⟨eB ▸ hB, fun hv => ?_⟩, eB⟩
  have hBZ : B = P⁻¹ * Z * P := by rw [hZ]; group
  rcases sq_eq_one_iff.1 (show Z 0 0 ^ 2 = 1 from hv) with h00 | h00
  · have hZ1 : Z = 1 := by
      refine ext_two ?_ ?_ ?_ ?_ <;> simp [h00, z01, z10]
      simpa [h00] using hd
    exact h1 (by simp [hBZ, hZ1])
  · have hZ2 : Z = -1 := by
      refine ext_two ?_ ?_ ?_ ?_ <;> simp [h00, z01, z10]
      rw [h00] at hd
      linear_combination -hd
    exact h2 (by simp [hBZ, hZ2])

omit hH

/-- The axial part is closed under inversion. -/
theorem inv_mem_axialPart {P : SL(2, ℂ)} {u : ℂˣ} (hu : u ∈ axialPart H P) :
    u⁻¹ ∈ axialPart H P :=
  ⟨by simpa [mul_assoc] using H.inv_mem hu.1, by simpa using hu.2⟩

/-- The frames of a conjugate by an element of the group see the same axial elements. -/
theorem axialPart_mul_mem {C : SL(2, ℂ)} (hC : C ∈ H) (P : SL(2, ℂ)) :
    axialPart H (P * C) = axialPart H P := by
  ext u
  refine and_congr_left fun _ => ?_
  rw [show (P * C)⁻¹ * diagHom u * (P * C) = C⁻¹ * (P⁻¹ * diagHom u * P) * C by group,
    H.mul_mem_cancel_right hC, H.mul_mem_cancel_left (H.inv_mem hC)]

/-- The frames of a conjugate by an element of the group see the same translations. -/
theorem transPart_mul_mem {C : SL(2, ℂ)} (hC : C ∈ H) (P : SL(2, ℂ)) :
    transPart H (P * C) = transPart H P := by
  ext w
  refine and_congr_left fun _ => ?_
  rw [show (P * C)⁻¹ * affineMatrix 0 w * (P * C) = C⁻¹ * (P⁻¹ * affineMatrix 0 w * P) * C by group,
    H.mul_mem_cancel_right hC, H.mul_mem_cancel_left (H.inv_mem hC)]

/-- The tube does not change when its group element is conjugated. -/
theorem tubeRadius_mul_mem {C : SL(2, ℂ)} (hC : C ∈ H) (E : ℝ) (P : SL(2, ℂ)) :
    tubeRadius H E (P * C) = tubeRadius H E P := by
  simp [tubeRadius, thickRadii, axialPart_mul_mem hC]

/-- The cusp does not change when its group element is conjugated. -/
theorem cuspWidth_mul_mem {C : SL(2, ℂ)} (hC : C ∈ H) (P : SL(2, ℂ)) :
    cuspWidth H (P * C) = cuspWidth H P := by
  simp [cuspWidth, transPart_mul_mem hC]

/-- **The tube depends on the axis alone.** -/
theorem tubeRadius_isAxial_mul {M : SL(2, ℂ)} (hM : IsAxial M) (E : ℝ) (P : SL(2, ℂ)) :
    tubeRadius H E (M * P) = tubeRadius H E P := by
  have key : ∀ u : ℂˣ, M⁻¹ * diagHom u * M = diagHom u ∨ M⁻¹ * diagHom u * M = diagHom u⁻¹ := by
    intro u
    obtain ⟨a, b, c, d⟩ := diagHom_apply u
    obtain ⟨a', b', c', d'⟩ := diagHom_apply u⁻¹
    obtain ⟨i00, i01, i10, i11⟩ := inv_apply_two M
    have hd := det_eq M
    rcases hM with ⟨h01, h10⟩ | ⟨h00, h11⟩
    · rw [h01, zero_mul, sub_zero] at hd
      left
      refine ext_two ?_ ?_ ?_ ?_ <;>
        simp only [mul_apply_two, a, b, c, d, i00, i01, i10, i11, h01, h10]
      · linear_combination (u : ℂ) * hd
      · ring
      · ring
      · linear_combination (u : ℂ)⁻¹ * hd
    · rw [h00, zero_mul, zero_sub] at hd
      right
      refine ext_two ?_ ?_ ?_ ?_ <;>
        simp only [mul_apply_two, a, b, c, d, a', b', c', d', i00, i01, i10, i11, h00, h11,
          Units.val_inv_eq_inv_val, inv_inv]
      · linear_combination (u : ℂ)⁻¹ * hd
      · ring
      · ring
      · linear_combination (u : ℂ) * hd
  suffices h : axialPart H (M * P) = axialPart H P by simp [tubeRadius, thickRadii, h]
  have hsub : ∀ u : ℂˣ, (M * P)⁻¹ * diagHom u * (M * P) = P⁻¹ * (M⁻¹ * diagHom u * M) * P :=
    fun u => by group
  ext u
  constructor
  · intro hu
    rcases key u with h | h
    · exact ⟨by rw [← h, ← hsub]; exact hu.1, hu.2⟩
    · refine inv_inv u ▸ inv_mem_axialPart ⟨?_, by simpa using hu.2⟩
      rw [← h, ← hsub]
      exact hu.1
  · intro hu
    refine ⟨?_, hu.2⟩
    rw [hsub]
    rcases key u with h | h <;> rw [h]
    exacts [hu.1, (inv_mem_axialPart hu).1]

/-- The null vector at infinity. -/
abbrev infVector : Space := (1, 0, 0)

/-- A matrix fixing infinity scales its vector. -/
theorem congruence_infVector {M : SL(2, ℂ)} (h : M 1 0 = 0) :
    congruence M infVector = ‖M 0 0‖ ^ 2 • infVector := by
  refine eq_of_forall_polar_ofPoint_eq fun p => ?_
  obtain ⟨q, rfl⟩ : ∃ q, M • q = p := ⟨M⁻¹ • p, smul_inv_smul M p⟩
  rw [polar_congruence_infty_ofPoint, map_smul, LinearMap.smul_apply, polar_infty_ofPoint,
    smul_t_eq, h, zero_mul, zero_add, normSq_zero, zero_mul, add_zero, smul_eq_mul,
    normSq_eq_norm_sq]
  have hd := det_eq M
  rw [h, mul_zero, sub_zero] at hd
  have hn : ‖M 0 0‖ * ‖M 1 1‖ = 1 := by rw [← norm_mul, hd, norm_one]
  have := q.t_pos
  field_simp
  linear_combination -(‖M 0 0‖ * ‖M 1 1‖ + 1) * hn

/-- **The horoball depends on the fixed point alone.** -/
theorem cuspWidth_smul_congruence {M : SL(2, ℂ)} (hM : M 1 0 = 0) (P : SL(2, ℂ)) :
    cuspWidth H (M * P) • congruence (M * P)⁻¹ infVector =
      cuspWidth H P • congruence P⁻¹ infVector := by
  have hd := det_eq M
  rw [hM, mul_zero, sub_zero] at hd
  obtain ⟨i00, i01, i10, i11⟩ := inv_apply_two M
  have hconj : ∀ w : ℂ, M⁻¹ * affineMatrix 0 w * M = affineMatrix 0 (M 1 1 ^ 2 * w) := by
    intro w
    obtain ⟨a, b, c, d⟩ := affineMatrix_apply 0 w
    obtain ⟨a', b', c', d'⟩ := affineMatrix_apply 0 (M 1 1 ^ 2 * w)
    refine ext_two ?_ ?_ ?_ ?_ <;>
      simp only [mul_apply_two, a, b, c, d, a', b', c', d', i00, i01, i10, i11, hM, zero_div,
        neg_zero, Complex.exp_zero]
    · linear_combination hd
    · ring
    · ring
    · linear_combination hd
  have hmem : ∀ w : ℂ, w ∈ transPart H (M * P) ↔ M 1 1 ^ 2 * w ∈ transPart H P := fun w => by
    simp only [transPart, mem_ofPred_eq, ← hconj, mul_ne_zero_iff,
      pow_ne_zero 2 (right_ne_zero_of_mul_eq_one hd), ne_eq, not_false_eq_true, true_and]
    rw [show (M * P)⁻¹ * affineMatrix 0 w * (M * P) = P⁻¹ * (M⁻¹ * affineMatrix 0 w * M) * P by group]
  have hn : 0 < ‖M 1 1‖ ^ 2 := pow_pos (norm_pos_iff.2 (right_ne_zero_of_mul_eq_one hd)) 2
  have himg : (fun w : ℂ => ‖w‖) '' transPart H (M * P) =
      (‖M 1 1‖ ^ 2)⁻¹ • ((fun w : ℂ => ‖w‖) '' transPart H P) := by
    ext x
    rw [mem_inv_smul_set_iff₀ hn.ne']
    simp only [mem_image, hmem, smul_eq_mul]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, hw, by rw [norm_mul, norm_pow]⟩
    · rintro ⟨w, hw, hwx⟩
      refine ⟨w / M 1 1 ^ 2, ?_, ?_⟩
      · rwa [mul_div_cancel₀ _ (pow_ne_zero 2 (right_ne_zero_of_mul_eq_one hd))]
      · rw [norm_div, norm_pow, hwx, mul_div_cancel_left₀ _ hn.ne']
  rw [cuspWidth, himg, Real.sInf_smul_of_nonneg (by positivity), smul_eq_mul, _root_.mul_inv_rev,
    map_mul, Module.End.mul_apply,
    congruence_infVector (M := M⁻¹) (by rw [i10, hM, neg_zero]), map_smul, smul_smul, i00,
    ← cuspWidth]
  congr 1
  field_simp [norm_ne_zero_iff.2 (right_ne_zero_of_mul_eq_one hd)]

variable (H)

/-- A frame of a wide tube. -/
def IsTube (E : ℝ) (P : SL(2, ℂ)) : Prop := Real.sinh 4 ≤ tubeRadius H E P

/-- The point is inside the tube of the frame. -/
def InTube (E : ℝ) (P : SL(2, ℂ)) (p : UpperHalfSpace) : Prop :=
  radius (P • p) < tubeRadius H E P

/-- The point is inside the horoball of the frame. -/
def InHoroball (E : ℝ) (P : SL(2, ℂ)) (p : UpperHalfSpace) : Prop :=
  (transPart H P).Nonempty ∧ cuspWidth H P < √(2 * E) * (P • p).t

variable {H}

include hH

/-- A point inside a tube is moved little by an axial element. -/
theorem IsLift.exists_of_inTube {E : ℝ} (hE : 0 < E) {P : SL(2, ℂ)} {p : UpperHalfSpace}
    (h : InTube H E P p) :
    ∃ u ∈ axialPart H P, Real.cosh (dist p ((P⁻¹ * diagHom u * P) • p)) < 1 + E := by
  have := hH.discrete
  obtain ⟨u, hu, hlt⟩ :=
    (radius_lt_tubeRadius_iff hH.neg_mem hE P (radius_nonneg (P • p))).1 h
  exact ⟨u, hu, by rw [dist_frame_smul, cosh_dist_diagHom_smul]; linarith⟩

omit hH in
/-- A point inside a horoball is moved little by a translation. -/
theorem InHoroball.exists_lt {E : ℝ} (hE : 0 < E) {P : SL(2, ℂ)} {p : UpperHalfSpace}
    (h : InHoroball H E P p) :
    ∃ w ∈ transPart H P, Real.cosh (dist p ((P⁻¹ * affineMatrix 0 w * P) • p)) < 1 + E := by
  obtain ⟨w, hw, hlt⟩ := exists_norm_lt_of_cuspWidth_lt h.1 h.2
  refine ⟨w, hw, ?_⟩
  rw [dist_frame_smul, cosh_dist_affineMatrix_smul, add_lt_add_iff_left,
    div_lt_iff₀ (by have := (P • p).t_pos; positivity)]
  have := pow_lt_pow_left₀ hlt (norm_nonneg w) two_ne_zero
  rw [mul_pow, Real.sq_sqrt (by linarith)] at this
  linarith

omit hH in
/-- The collar: points near each other moved little commute. -/
theorem exists_collar_constant :
    ∃ E > 0, ∀ (H : Subgroup SL(2, ℂ)), IsLift H → ∀ g ∈ H, ∀ h ∈ H, ∀ p q : UpperHalfSpace,
      Real.cosh (dist p (g • p)) ≤ 1 + E → Real.cosh (dist q (h • q)) ≤ 1 + E →
      dist p q ≤ 1 → Commute g h := by
  obtain ⟨ε, hε, h⟩ := exists_lt_dist_of_not_commute 1
  refine ⟨Real.cosh ε - 1, sub_pos.2 (Real.one_lt_cosh.2 hε.ne'),
    fun H hH g hg h' hh p q hp hq hd => ?_⟩
  have := hH.discrete
  by_contra hne
  have hb : ∀ x, 0 ≤ x → Real.cosh x ≤ 1 + (Real.cosh ε - 1) → x ≤ ε := fun x hx hc => by
    have := Real.cosh_le_cosh.1 (by linarith : Real.cosh x ≤ Real.cosh ε)
    rwa [abs_of_nonneg hx, abs_of_pos hε] at this
  exact (h H hH.eq_of_pow g hg h' hh p q (hb _ dist_nonneg hp) (hb _ dist_nonneg hq) hne).not_ge hd

omit hH in
/-- **The thick part**: outside the wide tubes and the horoballs every element other than `±1`
moves a point by a universal amount. -/
theorem exists_thick {E : ℝ} (hE : 0 < E) :
    ∃ a > 0, ∀ (H : Subgroup SL(2, ℂ)), IsLift H → ∀ p : UpperHalfSpace,
      (∀ P, IsTube H E P → ¬ InTube H E P p) → (∀ P, ¬ InHoroball H E P p) →
      ∀ B ∈ H, B ≠ 1 → B ≠ -1 → 1 + a ≤ Real.cosh (dist p (B • p)) := by
  obtain ⟨a, ha, hwide⟩ := exists_dilationDefect_lt_imp_le_tubeRadius hE (R := Real.sinh 4)
  refine ⟨min a E, lt_min ha hE, fun H hH p htube hball B hB h1 h2 => ?_⟩
  have := hH.discrete
  obtain ⟨P, ⟨u, hu, rfl⟩ | ⟨w, hw, hBp⟩⟩ := exists_frame hH hB h1 h2
  · rw [dist_frame_smul, cosh_dist_diagHom_smul, add_le_add_iff_left]
    by_cases hA : dilationDefect u < a
    · have hT : IsTube H E P := hwide H hH.neg_mem P (fun v hv => hH.norm_ne_one hv) u hu hA
      have := le_of_mul_tubeRadius_le hH.neg_mem hE hu (c := 1)
        (right_mem_Icc.2 zero_le_one) ((one_mul _).le.trans (not_lt.1 (htube P hT)))
      rw [one_pow, one_mul] at this
      exact (min_le_right _ _).trans this
    · have := mul_nonneg (turnDefect_nonneg u) (sq_nonneg (radius (P • p)))
      linarith [min_le_left a E, not_lt.1 hA]
  · rw [hBp, dist_frame_smul, cosh_dist_affineMatrix_smul, add_le_add_iff_left]
    have ht := (P • p).t_pos
    have h3 : √(2 * E) * (P • p).t ≤ ‖w‖ :=
      (not_lt.1 fun h => hball P ⟨⟨w, hw⟩, h⟩).trans (cuspWidth_le hw)
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at h4
    rw [le_div_iff₀ (by positivity)]
    nlinarith [min_le_right a E]

/-- Inside a tube but not deep in it every element other than `±1` moves a point much. -/
theorem IsLift.le_cosh_dist_of_inTube {E : ℝ} (hE : 0 < E)
    (hcol : ∀ g ∈ H, ∀ h ∈ H, ∀ p q : UpperHalfSpace, Real.cosh (dist p (g • p)) ≤ 1 + E →
      Real.cosh (dist q (h • q)) ≤ 1 + E → dist p q ≤ 1 → Commute g h)
    {P : SL(2, ℂ)} {p : UpperHalfSpace} (hp : InTube H E P p) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hcp : c * tubeRadius H E P ≤ radius (P • p)) {B : SL(2, ℂ)} (hB : B ∈ H) (h1 : B ≠ 1)
    (h2 : B ≠ -1) : 1 + c ^ 2 * E ≤ Real.cosh (dist p (B • p)) := by
  have := hH.discrete
  by_contra! hlt
  obtain ⟨u, hu, hup⟩ := hH.exists_of_inTube hE hp
  obtain ⟨v, hv, rfl⟩ := exists_mem_axialPart_of_commute hu hB h1 h2 (hcol _ hu.1 _ hB p p hup.le
    (hlt.le.trans (by nlinarith [pow_le_one₀ (n := 2) hc.1 hc.2])) (by simp))
  rw [dist_frame_smul, cosh_dist_diagHom_smul, add_lt_add_iff_left] at hlt
  exact (le_of_mul_tubeRadius_le hH.neg_mem hE hv hc hcp).not_gt hlt

end Hyperbolic.ThickTriangulation
