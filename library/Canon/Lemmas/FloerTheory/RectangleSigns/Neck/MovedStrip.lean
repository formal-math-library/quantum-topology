/-
A strip moving between the two triangles of a long rectangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueContinuity
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSide
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.GluedPotential
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GlueField

/-!
# A strip moving along the neck

Static potentials on a triangle, a strip and a triangle, with common ends, glue to potentials of
the rectangle of height `2 T` with the strip at any time `2 V` far from both punctures.  They
vary continuously with `V`, are glued from the pair of triangles that has the strip at the last
corner of the first when `V` is small, and from the pair that has it at the first corner of the
second when `T - V` is small.

## Main definitions

* `FloerTheory.RectangleSigns.movedStripPotential`: the potential with the strip at the time `2 V`.

## Main results

* `FloerTheory.RectangleSigns.movedStripPotential_eq_left`,
  `FloerTheory.RectangleSigns.movedStripPotential_eq_right`: the two ends of the way.
* `FloerTheory.RectangleSigns.exists_isRectanglePotential_movedStrip`: they are potentials.
* `FloerTheory.RectangleSigns.continuousOn_rectangleModelMap`: continuity of the operators.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs (TriangleW TriangleE IsTrianglePotential IsTriangleStaticPotential
  incomingField outgoingField sideField_one exists_isTrianglePotential_outgoing)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {a b m m' c e : Fin d → ℝ} {R V T : ℝ}
  {S₁ S' S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- `S₁` and `S₂` at the two punctures of the rectangle of height `2 T`, with the strip `S'` at the
time `2 V` between them. -/
def movedStripPotential (T : ℝ) (S₁ S' S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (V : ℝ) :
    ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  gluedPotential T (outgoingField S₁ S' V) (incomingField S' S₂ (T - V))

section Pieces

variable (h₁ : IsTriangleStaticPotential a b m R S₁) (h' : IsStatic m m' R S')
  (h₂ : IsTriangleStaticPotential m' c e R S₂) (hV : R ≤ V) (hVT : V + R ≤ T)
include h₁ h' h₂ hV hVT

omit h₁ hV in
/-- Away from the upper puncture it is the first triangle with the strip at its last corner. -/
theorem movedStripPotential_eq_bottom {x : ℝ × ℝ} (hx : x.2 ≤ 2 * T - R) :
    movedStripPotential T S₁ S' S₂ V x = outgoingField S₁ S' V x := by
  have hR := h₂.1
  unfold movedStripPotential gluedPotential
  split_ifs with hxT
  · rfl
  · rw [outgoingField, if_pos (by linarith), incomingField]
    split_ifs with hi
    · congr 1
      exact Prod.ext rfl (by simp only; ring)
    · rw [(h₂.2 x.1 (x.2 - 2 * T)).1 (by linarith)]
      exact ((h' x.1 (x.2 - 2 * V)).2 (by simp only [not_le] at hi; linarith)).symm

omit h₁ in
/-- Above the strip it is the second triangle. -/
theorem movedStripPotential_eq_top {x : ℝ × ℝ} (hx : 2 * V + R ≤ x.2) :
    movedStripPotential T S₁ S' S₂ V x = S₂ (x.1, x.2 - 2 * T) := by
  have hR := h₂.1
  unfold movedStripPotential gluedPotential
  split_ifs with hxT
  · rw [outgoingField, if_pos (by linarith), (h' x.1 (x.2 - 2 * V)).2 (by linarith),
      (h₂.2 x.1 (x.2 - 2 * T)).1 (by linarith)]
  · rw [incomingField]
    split_ifs with hi
    · rw [show ((x.1, x.2 - 2 * T).1, (x.1, x.2 - 2 * T).2 + 2 * (T - V)) =
          (x.1, x.2 - 2 * V) from Prod.ext rfl (by simp only; ring),
        (h' x.1 (x.2 - 2 * V)).2 (by linarith),
        (h₂.2 x.1 (x.2 - 2 * T)).1 (by simp only at hi; linarith)]
    · rfl

omit h₁ in
/-- **With the strip low it is glued from the first triangle with the strip and the second.** -/
theorem movedStripPotential_eq_left (h : 2 * V + R ≤ T) :
    movedStripPotential T S₁ S' S₂ V = gluedPotential T (outgoingField S₁ S' V) S₂ := by
  funext x
  by_cases hx : x.2 ≤ T
  · simp [movedStripPotential, gluedPotential, hx]
  · rw [movedStripPotential_eq_top h' h₂ hV hVT (x := x) (by linarith), gluedPotential,
      if_neg hx]

omit h₂ hVT in
/-- **With the strip high it is glued from the first triangle and the second with the strip.** -/
theorem movedStripPotential_eq_right (h : T + R ≤ 2 * V) :
    movedStripPotential T S₁ S' S₂ V = gluedPotential T S₁ (incomingField S' S₂ (T - V)) := by
  funext x
  by_cases hx : x.2 ≤ T
  · simp only [movedStripPotential, gluedPotential, if_pos hx]
    rw [outgoingField]
    split_ifs with ho
    · rw [(h' x.1 (x.2 - 2 * V)).1 (by linarith)]
      exact ((h₁.2 x.1 x.2).2.1 (by linarith)).symm
    · rfl
  · simp [movedStripPotential, gluedPotential, hx]

end Pieces

/-- The glued potentials are potentials of the rectangle. -/
theorem exists_isRectanglePotential_movedStrip (a b c e m m' : Fin d → ℝ) (R : ℝ) :
    ∃ L, ∀ V ≥ L, ∀ T ≥ V + L, ∀ S₁ S' S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      IsTrianglePotential a b m S₁ → IsTriangleStaticPotential a b m R S₁ → IsPotential m m' S' →
      IsStatic m m' R S' → IsTrianglePotential m' c e S₂ →
      IsTriangleStaticPotential m' c e R S₂ →
        IsRectanglePotential (2 * T) ![a, b, c, e] (movedStripPotential T S₁ S' S₂ V) := by
  obtain ⟨L, hL⟩ := exists_isTrianglePotential_outgoing a b m m' R
  refine ⟨max L (max R 1) + 1, fun V hV T hT S₁ S' S₂ hS₁ h₁ hS' h' hS₂ h₂ => ?_⟩
  have hR := h₁.1
  have hVL : L ≤ V := by linarith [le_max_left L (max R 1)]
  have hVR : R + 1 ≤ V := by linarith [le_max_right L (max R 1), le_max_left R 1]
  have hTV : V + R + 1 ≤ T := by linarith [le_max_right L (max R 1), le_max_left R 1]
  obtain ⟨hX, kX⟩ := hL V hVL S₁ S' hS₁ h₁ hS' h'
  rw [sideField_one] at hX kX
  exact isRectanglePotential_of_pieces (t₀ := 2 * V + R) (t₁ := 2 * T - R) hX kX hS₂ h₂
    (by linarith) (by linarith) (by linarith) (by linarith)
    (fun _ => movedStripPotential_eq_bottom h' h₂ (by linarith))
    fun _ => movedStripPotential_eq_top h' h₂ (by linarith) (by linarith)

/-- **The operators depend continuously on the potentials**, in the sup norm. -/
theorem continuousOn_rectangleModelMap {h : ℝ} {hh : 1 / 5 ≤ h} {φ : Fin 4 → Fin d → ℝ}
    {P : Type*} [TopologicalSpace P] {K : Set P}
    {B : P → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : ∀ τ ∈ K, IsRectanglePotential h φ (B τ))
    (hc : ∀ τ₀ ∈ K, ∀ ε > 0, ∀ᶠ τ in 𝓝[K] τ₀, ∀ x ∈ strip, ‖B τ x - B τ₀ x‖ ≤ ε) :
    ContinuousOn (fun τ => rectangleModelMap hh (B τ)) K := by
  intro τ₀ hτ₀
  refine (Metric.tendsto_nhds (α := RectangleW d hh →L[ℝ] RectangleE d h)).2 fun ε hε => ?_
  filter_upwards [hc τ₀ hτ₀ (ε / 2) (half_pos hε), self_mem_nhdsWithin] with τ hτ hτK
  refine lt_of_le_of_lt ((dist_eq_norm (rectangleModelMap hh (B τ))
    (rectangleModelMap hh (B τ₀))).trans_le <|
      ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun η => ?_) (half_lt_self hε)
  refine Lp.norm_le_mul_norm_of_ae_le_mul (g := (η :
    Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4
      (puncturedMeasure ({0, h} : Finset ℝ)))) ?_
  rw [sub_apply]
  filter_upwards [Lp.coeFn_sub (rectangleModelMap hh (B τ) η) (rectangleModelMap hh (B τ₀) η),
    isLeadMap_rectangleModelMap (hh := hh) (hB τ hτK) η,
    isLeadMap_rectangleModelMap (hh := hh) (hB τ₀ hτ₀) η,
    ae_mem_interior ({0, h} : Finset ℝ)] with x h₁ h₂ h₃ hx
  rw [h₁, Pi.sub_apply, h₂, h₃, add_sub_add_left_eq_sub, ← smul_sub, ← sub_apply, norm_smul,
    Real.norm_eq_abs, abs_of_pos (scale_spec _ x).1]
  refine (mul_le_of_le_one_left (norm_nonneg _) (scale_spec _ x).2.1).trans ?_
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hτ x (interior_subset hx)) (norm_fst_le _) (norm_nonneg _) (half_pos hε).le)

/-- **The potentials with a moving strip vary continuously.** -/
theorem eventually_norm_movedStrip_sub_le (h₁ : IsTriangleStaticPotential a b m R S₁)
    (hS' : IsPotential m m' S') (h' : IsStatic m m' R S')
    (h₂ : IsTriangleStaticPotential m' c e R S₂) {K : Set ℝ} {V : ℝ → ℝ} (hc : ContinuousOn V K)
    (hV : ∀ τ ∈ K, R ≤ V τ ∧ V τ + R ≤ T) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝[K] τ₀, ∀ x ∈ strip, ‖movedStripPotential T S₁ S' S₂ (V τ) x -
      movedStripPotential T S₁ S' S₂ (V τ₀) x‖ ≤ ε := by
  obtain ⟨δ, hδ, hmod⟩ := IsStatic.exists_modulus hS' h' hε
  filter_upwards [(hc τ₀ hτ₀).eventually (Metric.ball_mem_nhds (V τ₀) (half_pos hδ)),
    self_mem_nhdsWithin] with τ hτ hτK x hx
  obtain ⟨a₁, a₂⟩ := hV τ hτK
  obtain ⟨b₁, b₂⟩ := hV τ₀ hτ₀
  have hR := h₂.1
  by_cases ht : 2 * max (V τ) (V τ₀) + R ≤ x.2
  · rw [movedStripPotential_eq_top h' h₂ a₁ a₂ (by linarith [le_max_left (V τ) (V τ₀)]),
      movedStripPotential_eq_top h' h₂ b₁ b₂ (by linarith [le_max_right (V τ) (V τ₀)]), sub_self,
      norm_zero]
    exact hε.le
  · have hmax : max (V τ) (V τ₀) + R ≤ T := by
      rcases max_cases (V τ) (V τ₀) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
    have hlt : x.2 ≤ 2 * T - R := by linarith [not_le.1 ht]
    have hJ : FarFloer.Signs.IsJunction 1 R (diagI m) S₁ S' :=
      FarFloer.Signs.isJunction_outgoing h₁ h'
    rw [movedStripPotential_eq_bottom h' h₂ a₂ hlt,
      movedStripPotential_eq_bottom h' h₂ b₂ hlt, ← sideField_one, ← sideField_one,
      hJ.sideField_eq a₁, hJ.sideField_eq b₁]
    split_ifs with hR'
    · simp only [moveTime, FarFloer.Signs.sideShift, Units.val_one, Int.cast_one, one_mul]
      refine hmod x.1 hx.1 (x.2 - 2 * V τ) (x.2 - 2 * V τ₀) ?_
      rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_two, abs_sub_comm]
      rw [Real.dist_eq] at hτ
      linarith
    · rw [sub_self, norm_zero]
      exact hε.le

end FloerTheory.RectangleSigns

end
