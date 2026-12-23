/-
The section of a neck bounds the distance of the holonomies from minus one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.NeckSection

/-!
# The values on the sheets and the loops

The bounds are stated for both signs: the holonomies are near `-1`, or they are near `1`.

## Main results

* `FurtherProofs.PropertyP.norm_smul_segmentTransport_add_one_le`: all loops of a strip have
  nearly the same holonomy.
* `FurtherProofs.PropertyP.IsNeckTransport.norm_smul_add_one_le`: the values bound the holonomies.
-/

open scoped Quaternion
open FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

/-- The loops of a strip have nearly the holonomy of the loop at the base point. -/
theorem norm_smul_segmentTransport_add_one_le {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {η : ℝ}
    {W : Set (ℝ × ℂ)} {τ x : ℝ × ℂ} (σ : ℤˣ) (hα : IsConnectionOn α sheet) (hη0 : 0 ≤ η)
    (hη : ∀ x v w, x ∈ coreSheet → ‖formCurvature α x v w‖ ≤ η * ‖v‖ * ‖w‖) (hW : IsCoreStrip W)
    (hx : x ∈ W) (hx' : x + τ ∈ W) (hx3 : ‖x‖ ≤ 3) (hτ1 : ‖τ‖ ≤ 1) {V : ℍ[ℝ]} (hV : ‖V‖ = 1)
    (h : dist (baseTransport α (x + τ) * V) (baseTransport α x) ≤ 36 * η) :
    ‖σ • segmentTransport α x (x + τ) + 1‖ ≤ ‖σ • V + 1‖ + 41 * η := by
  have hc : ‖((0 : ℝ), ringPoint)‖ ≤ 1 := by
    rw [Prod.norm_def, norm_ringPoint, norm_zero]
    norm_num
  have h1 := norm_segmentTransport_mul_sub_le (hα.mono (hW.subset.trans coreSheet_subset))
    hW.isOpen hW.convex hη0 (fun x hx v w => hη x v w (hW.subset hx)) (hW.mem 0) hx hx' (R := 5)
    ((norm_sub_le _ _).trans (by linarith))
    ((norm_sub_le _ _).trans (by linarith [norm_add_le x τ]))
  have h2 : ‖x + τ - x‖ ≤ 1 := by rwa [add_sub_cancel_left]
  have hE := norm_baseTransport hα hW hx
  have h3 : dist (segmentTransport α x (x + τ) * baseTransport α x * V) (baseTransport α x) ≤
      41 * η := by
    have h4 : dist (segmentTransport α x (x + τ) * baseTransport α x) (baseTransport α (x + τ)) ≤
        5 * η := by
      rw [dist_eq_norm]
      exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_left h2 hη0])
    rw [← dist_mul_right_of_norm hV] at h4
    linarith [dist_triangle (segmentTransport α x (x + τ) * baseTransport α x * V) _ _ |>.trans
      (add_le_add h4 h)]
  rw [dist_eq_norm] at h3
  have h5 : ‖σ • segmentTransport α x (x + τ) + 1‖ =
      ‖(segmentTransport α x (x + τ) * baseTransport α x * V - baseTransport α x) +
        baseTransport α x * (σ • V + 1)‖ := by
    rw [show (segmentTransport α x (x + τ) * baseTransport α x * V - baseTransport α x) +
      baseTransport α x * (σ • V + 1) =
        (σ • segmentTransport α x (x + τ) + 1) * (baseTransport α x * σ • V) by
      rw [add_mul, mul_smul_comm, smul_mul_smul_comm, Int.units_mul_self, one_smul, one_mul,
        mul_add, mul_smul_comm, mul_one, mul_assoc]
      abel, norm_mul, norm_mul, hE, norm_units_zsmul, hV, mul_one, mul_one]
  rw [h5]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hE, one_mul]
  linarith

namespace IsNeckTransport

variable {p : ℍ[ℝ]} {ε : ℝ} {E E' : ℝ × ℂ → ℍ[ℝ]} {U V A J T : ℍ[ℝ]}
  (h : IsNeckTransport p ε E E' U V A J T) {σ : ℤˣ} {x : ℝ × ℂ} (hx : x ∈ sheetCell)
include h hx

/-- The values on the lower sheet are not small. -/
theorem one_le_norm_sheetValue : 1 ≤ ‖sheetValue σ E E' U V A J 1 x‖ + 3 * ε := by
  have h1 : ‖sheetValue σ E E' U V A J 1 x‖ = ‖stepWord A 1 J x.2‖ := by
    show ‖E' x * _‖ = _
    rw [norm_mul, h.norm_low (sheetCell_subset hx), one_mul]
  have h3 := one_le_norm_add h.norm_T h.norm_A h.norm_J h.T_A h.T_J
    (fun i => pieceStep_mem i x.2.re) (exists_pieceStep_eq _) (X := fun i => stepTo A i x.2.re)
    fun i => rfl
  rw [h1]
  simpa [stepWord, stepTo_one] using h3

/-- **The loops are controlled by the values** on the sheets. -/
theorem norm_smul_add_one_le (i : Fin 2) :
    ‖σ • U + 1‖ ≤ 8 * (‖sheetValue σ E E' U V A J i x‖ + 3 * ε) ∧
      ‖σ • V + 1‖ ≤ 8 * (‖sheetValue σ E E' U V A J i x‖ + 3 * ε) := by
  have h0 := h.nonneg
  have hn : ∀ {X : ℍ[ℝ]}, ‖X‖ = 1 → ‖σ • X‖ = 1 := fun hX => (norm_units_zsmul _ _).trans hX
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have h1 : ‖sheetValue σ E E' U V A J 0 x‖ = ‖signWord σ U V J x.2‖ := by
      show ‖E x * _‖ = _
      rw [norm_mul, h.norm_up (sheetCell_subset hx), one_mul]
    have h2 := norm_stepWord_le_norm_signWord (σ := σ) (z := x.2) h.norm_U h.norm_V h.norm_J h.J_J
    have hc : ∀ {X : ℍ[ℝ]}, ‖T * X - X * T‖ ≤ ε → ‖T * σ • X - σ • X * T‖ ≤ ε := fun hX => by
      rwa [mul_smul_comm, smul_mul_assoc, ← smul_sub, norm_units_zsmul]
    have h3 := norm_add_one_le h.norm_T (hn h.norm_U) (hn h.norm_V) h.norm_J (hc h.T_U) (hc h.T_V)
      h.T_J (fun i => pieceStep_mem i x.2.re) (fun i => pieceStep_mem i x.2.im)
      (exists_pieceStep_eq _) (exists_pieceStep_eq _)
      (X := fun i => stepTo (σ • U) i x.2.re * stepTo (σ • V) i x.2.im) fun i => rfl
    rw [stepWord, ← h1] at h2
    exact h3.imp (fun h4 => h4.trans (by linarith)) fun h4 => h4.trans (by linarith)
  · have h3 : ∀ {X : ℍ[ℝ]}, ‖X‖ = 1 → ‖σ • X + 1‖ ≤ 2 := fun {X} hX =>
      (norm_add_le _ _).trans (by
        rw [hn hX, norm_one]
        norm_num)
    have h4 := h.one_le_norm_sheetValue (σ := σ) hx
    exact ⟨(h3 h.norm_U).trans (by linarith), (h3 h.norm_V).trans (by linarith)⟩

end IsNeckTransport

end FurtherProofs.PropertyP
