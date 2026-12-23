/-
A strip at the last corner of the second triangle of a long rectangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueContinuity
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.MovedStrip
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndPatching

/-!
# A strip beyond the second puncture of a long rectangle

Static potentials on two triangles glue along a long neck also when the second has a strip at its
last corner, at any time `2 V`, and then the neck commutes with the three operators up to an error
that depends on the length of the neck alone.  The glued potentials vary continuously with `V`.
When the strip is far out they are the potential glued from the two triangles below the window of
the end patching and the strip above it.

## Main results

* `FloerTheory.RectangleSigns.exists_isRectanglePotential_outerStrip`: they are potentials.
* `FloerTheory.RectangleSigns.exists_isPatched_outerStrip_neck`: patched along the neck.
* `FloerTheory.RectangleSigns.exists_isPatched_outerStrip_end`: patched at the end.
* `FloerTheory.RectangleSigns.continuousOn_rectangleModelMap_outerStrip`: continuity in `V`.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs (TriangleW TriangleE IsTrianglePotential IsTriangleStaticPotential
  triangleModelMap outgoingField sideField sideField_one exists_isTrianglePotential_outgoing
  isJunction_outgoing sideShift)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {a b m c e e' : Fin d → ℝ} {R V T U : ℝ}
  {S₁ S₂ S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

section Pieces

variable (h₁ : IsTriangleStaticPotential a b m R S₁) (h₂ : IsTriangleStaticPotential m c e R S₂)
  (hV : 0 ≤ V) (hT : 2 * R + 2 ≤ T)
include h₁ h₂ hV hT

omit h₁ hT in
/-- Before the second puncture the strip is not seen. -/
theorem outgoingField_eq_of_le {x : ℝ × ℝ} (hx : x.2 ≤ -R) :
    outgoingField S₂ S' V x = diagI m := by
  rw [outgoingField, if_neg (by linarith [h₂.1])]
  exact (h₂.2 x.1 x.2).1 hx

/-- Where the first piece is seen it is its potential. -/
theorem gluedPotential_outer_eq_first {x : ℝ × ℝ} (hx : x.2 ≤ 3 * T / 2) :
    gluedPotential T S₁ (outgoingField S₂ S' V) x = S₁ x := by
  unfold gluedPotential
  split_ifs with h
  · rfl
  · rw [outgoingField_eq_of_le h₂ hV (show ((x.1, x.2 - 2 * T) : ℝ × ℝ).2 ≤ -R by
        simp only; linarith [h₁.1]),
      show S₁ x = diagI m from (h₁.2 x.1 x.2).2.1 (by linarith [h₁.1])]

/-- Where the second piece is seen it is its potential, moved. -/
theorem gluedPotential_outer_eq_second {x : ℝ × ℝ} (hx : T / 2 ≤ x.2) :
    gluedPotential T S₁ (outgoingField S₂ S' V) x =
      outgoingField S₂ S' V (x.1, x.2 - 2 * T) := by
  unfold gluedPotential
  split_ifs with h
  · rw [outgoingField_eq_of_le h₂ hV (show ((x.1, x.2 - 2 * T) : ℝ × ℝ).2 ≤ -R by
        simp only; linarith [h₁.1]),
      show S₁ x = diagI m from (h₁.2 x.1 x.2).2.1 (by linarith [h₁.1])]
  · rfl

omit h₂ in
/-- Far out it is the strip. -/
theorem gluedPotential_outer_eq_strip (h₂ : IsTriangleStaticPotential m c e R S₂)
    (hS : IsStatic e e' R S') (hU : T + V = U) (hfar : 4 * T + 4 * R ≤ U) {x : ℝ × ℝ}
    (hx : U / 2 ≤ x.2) :
    gluedPotential T S₁ (outgoingField S₂ S' V) x = S' (moveTime (sideShift 1 U) x) := by
  have hR := h₁.1
  have hJ := isJunction_outgoing h₂ hS
  rw [gluedPotential_outer_eq_second h₁ h₂ hV hT (by linarith), ← sideField_one,
    hJ.sideField_eq (by linarith), if_pos (by simp; linarith)]
  congr 1
  simp [moveTime, sideShift, ← hU]
  ring

omit h₂ hV in
/-- Far below the strip it is the potential of the two triangles. -/
theorem gluedPotential_outer_eq_glued (h₂ : IsTriangleStaticPotential m c e R S₂)
    (hS : IsStatic e e' R S') (hU : T + V = U) (hfar : 4 * T + 4 * R ≤ U) {x : ℝ × ℝ}
    (hx : x.2 ≤ 3 * U / 2) :
    gluedPotential T S₁ (outgoingField S₂ S' V) x = gluedPotential T S₁ S₂ x := by
  have hR := h₁.1
  unfold gluedPotential
  split_ifs with h
  · rfl
  · rw [← sideField_one, (isJunction_outgoing h₂ hS).sideField_eq (by linarith)]
    split_ifs with h'
    · simp only [Units.val_one, Int.cast_one, one_mul] at h'
      refine ((hS _ _).1 ?_).trans (((h₂.2 x.1 (x.2 - 2 * T)).2.1 h').symm)
      simp [sideShift]
      linarith
    · rfl

end Pieces

/-- The glued potentials are potentials of the rectangle. -/
theorem exists_isRectanglePotential_outerStrip (a b m c e e' : Fin d → ℝ) (R : ℝ) :
    ∃ L, ∀ V ≥ L, ∀ T : ℝ, 2 * R + 2 ≤ T →
      ∀ S₁ S₂ S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      IsTrianglePotential a b m S₁ → IsTriangleStaticPotential a b m R S₁ →
      IsTrianglePotential m c e S₂ → IsTriangleStaticPotential m c e R S₂ →
      IsPotential e e' S' → IsStatic e e' R S' →
        IsTrianglePotential m c e' (outgoingField S₂ S' V) ∧
          IsRectanglePotential (2 * T) ![a, b, c, e']
            (gluedPotential T S₁ (outgoingField S₂ S' V)) := by
  obtain ⟨L, hL⟩ := exists_isTrianglePotential_outgoing m c e e' R
  refine ⟨max L 0, fun V hV T hT S₁ S₂ S' hS₁ h₁ hS₂ h₂ hS' h' => ?_⟩
  obtain ⟨hX, kX⟩ := hL V ((le_max_left _ _).trans hV) S₂ S' hS₂ h₂ hS' h'
  rw [sideField_one] at hX kX
  have hV0 : 0 ≤ V := (le_max_right _ _).trans hV
  exact ⟨hX, isRectanglePotential_of_pieces (t₀ := T / 2) (t₁ := 3 * T / 2) hS₁ h₁ hX kX
    (by linarith [h₁.1]) (by linarith [h₁.1]) (by linarith [h₁.1]) (by linarith [h₁.1])
    (fun _ => gluedPotential_outer_eq_first h₁ h₂ hV0 hT)
    fun _ => gluedPotential_outer_eq_second h₁ h₂ hV0 hT⟩

/-- **Patched along the neck**, up to an error that does not depend on the strip. -/
theorem exists_isPatched_outerStrip_neck (h₁ : IsTriangleStaticPotential a b m R S₁)
    (h₂ : IsTriangleStaticPotential m c e R S₂) (hS₁ : IsTrianglePotential a b m S₁) :
    ∃ C, 1 ≤ C ∧ ∀ ε > 0, ∃ N : ℝ, ∀ (T : NeckLength), N ≤ T → ∀ V ≥ (0 : ℝ),
      IsTrianglePotential m c e' (outgoingField S₂ S' V) →
      IsRectanglePotential (2 * (T : ℝ)) ![a, b, c, e']
        (gluedPotential T S₁ (outgoingField S₂ S' V)) →
      (trianglePatching d T).IsPatched
        (rectangleModelMap (neckHeight_le T) (gluedPotential T S₁ (outgoingField S₂ S' V)))
        (triangleModelMap d S₁) (triangleModelMap d (outgoingField S₂ S' V)) C ε := by
  obtain ⟨C, K, hC, hK, hP⟩ := exists_isPatched_neckPatching d (4 : ℝ≥0∞)
    (C := fun _ => ({0} : Finset ℝ)) (fun _ => isSpaced_zero) (zero_le_one (α := ℝ))
  refine ⟨C, hC, fun ε hε => ⟨max (2 * R + 2) (K / ε), fun T hT V hV hX hB => ?_⟩⟩
  simp only [max_le_iff] at hT
  obtain ⟨hT, hTε⟩ := hT
  have hp := hP (T : ℝ) (isLongNeck_neckLength T) (isSpaced_pair (neckHeight_le T))
    (gluePunctures_triangles (T : ℝ)) (fun _ => Gauge.mulI d)
    (gluedPotential T S₁ (outgoingField S₂ S' V))
    (fun _ _ => Gauge.mulI d) (fun k => bif k then outgoingField S₂ S' V else S₁)
    (rectangleModelMap (neckHeight_le T) (gluedPotential T S₁ (outgoingField S₂ S' V)))
    (fun k => bif k then triangleModelMap d (outgoingField S₂ S' V) else triangleModelMap d S₁)
    (isLeadMap_rectangleModelMap hB)
    (fun k => by
      cases k
      · exact FarFloer.Signs.coeFn_triangleModelMap hS₁
      · exact FarFloer.Signs.coeFn_triangleModelMap hX)
    (fun x _ v => ⟨by simp [norm_smul], fun _ => by simp [norm_smul]⟩)
    (fun k x _ hk => ⟨rfl, by
      cases k
      · rw [gluedPotential_outer_eq_first h₁ h₂ hV hT (show x.2 ≤ 3 * (T : ℝ) / 2 from hk)]
        simp [glueShift, moveTime]
      · rw [gluedPotential_outer_eq_second h₁ h₂ hV hT (show (T : ℝ) / 2 ≤ x.2 from hk)]
        simp [glueShift, moveTime]⟩)
  refine hp.mono ?_
  have hT0 : (0 : ℝ) < T := (isLongNeck_neckLength T).pos
  rw [div_le_iff₀ hε] at hTε
  rw [div_le_iff₀ hT0]
  linarith

/-- **Patched at the end** when the strip is far out. -/
theorem exists_isPatched_outerStrip_end (h₁ : IsTriangleStaticPotential a b m R S₁)
    (h₂ : IsTriangleStaticPotential m c e R S₂) (hS : IsPotential e e' S')
    (hSs : IsStatic e e' R S') {T : NeckLength} (hT : 2 * R + 2 ≤ (T : ℝ))
    (hB₀ : IsRectanglePotential (2 * (T : ℝ)) ![a, b, c, e] (gluedPotential T S₁ S₂)) :
    ∃ C, ∀ ε > 0, ∀ᶠ U : ℝ in atTop, ∀ (hU : 4 ≤ U)
      (hF : IsFarBelow ({0, 2 * (T : ℝ)} : Finset ℝ) U),
      IsRectanglePotential (2 * (T : ℝ)) ![a, b, c, e']
        (gluedPotential T S₁ (outgoingField S₂ S' (U - T))) →
      (endPatching d 4 1 (isSpaced_pair (neckHeight_le T)) le_rfl hU hF).IsPatched
        (rectangleModelMap (neckHeight_le T)
          (gluedPotential T S₁ (outgoingField S₂ S' (U - T))))
        (rectangleModelMap (neckHeight_le T) (gluedPotential T S₁ S₂))
        (FarFloer.Signs.spacedStripMap (p := 4) S') C ε := by
  obtain ⟨C, K, -, hK, hP⟩ :=
    exists_isPatched_endPatching d (4 : ℝ≥0∞) ({0, 2 * (T : ℝ)} : Finset ℝ)
    (isSpaced_pair (neckHeight_le T)) (zero_le_one (α := ℝ))
  obtain ⟨M, hM⟩ := hS.exists_bound
  refine ⟨C, fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop (4 * (T : ℝ) + 4 * R), eventually_ge_atTop (K / ε)]
    with U hU₁ hU₂ hU hF hB
  have hR := h₁.1
  refine (hP 1 U U le_rfl hU hF (fun _ => Gauge.mulI d) (fun _ => Gauge.mulI d)
    (fun _ => Gauge.mulI d) _ _ S' _ _ _ (isLeadMap_rectangleModelMap hB)
    (isLeadMap_rectangleModelMap hB₀)
    (FarFloer.Signs.isModelMap_spacedStripMap hS.contDiffOn.continuousOn hM)
    (fun _ _ v => ⟨by simp [norm_smul], by simp [norm_smul], by simp [norm_smul]⟩)
    (fun x _ hx => ⟨rfl, gluedPotential_outer_eq_glued h₁ hT h₂ hSs
      (add_sub_cancel _ _) hU₁ (by simp at hx; linarith)⟩)
    (fun x _ hx => ⟨rfl, gluedPotential_outer_eq_strip h₁ (by linarith) hT h₂ hSs
      (add_sub_cancel _ _) hU₁ (by simp at hx; linarith)⟩)).mono ?_
  rw [div_le_iff₀ hε] at hU₂
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- **Continuity in the time of the strip.** -/
theorem continuousOn_rectangleModelMap_outerStrip (h₂ : IsTriangleStaticPotential m c e R S₂)
    (hS' : IsPotential e e' S') (h' : IsStatic e e' R S') {T : NeckLength} {K : Set ℝ}
    {V : ℝ → ℝ} (hc : ContinuousOn V K) (hV : ∀ τ ∈ K, R ≤ V τ)
    (hB : ∀ τ ∈ K, IsRectanglePotential (2 * (T : ℝ)) ![a, b, c, e']
      (gluedPotential T S₁ (outgoingField S₂ S' (V τ)))) :
    ContinuousOn (fun τ => rectangleModelMap (neckHeight_le T)
      (gluedPotential T S₁ (outgoingField S₂ S' (V τ)))) K := by
  refine continuousOn_rectangleModelMap hB fun τ₀ hτ₀ ε hε => ?_
  obtain ⟨δ, hδ, hmod⟩ := IsStatic.exists_modulus hS' h' hε
  filter_upwards [(hc τ₀ hτ₀).eventually (Metric.ball_mem_nhds (V τ₀) (half_pos hδ)),
    self_mem_nhdsWithin] with τ hτ hτK x hx
  have hJ := isJunction_outgoing h₂ h'
  unfold gluedPotential
  split_ifs with h
  · simp [hε.le]
  · simp only [← sideField_one]
    rw [hJ.sideField_eq (hV τ hτK), hJ.sideField_eq (hV τ₀ hτ₀)]
    split_ifs
    · simp only [moveTime, sideShift, Units.val_one, Int.cast_one, one_mul]
      refine hmod x.1 hx.1 (x.2 - 2 * T - 2 * V τ) (x.2 - 2 * T - 2 * V τ₀) ?_
      rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_two, abs_sub_comm]
      rw [Real.dist_eq] at hτ
      linarith
    · simp [hε.le]

end FloerTheory.RectangleSigns

end
