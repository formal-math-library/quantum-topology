/-
Disconnected diagrams on lines.
-/
import Canon.Jacobi.KnotAnomaly
import Canon.Jacobi.Operations
import Canon.Lemmas.Jacobi.Invariance.Renaming
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Disconnected diagrams on lines

The configurations of a disconnected diagram on a line have a motion, made of a translation of a
part along the line and a homothety, that fixes the first and the last leg and moves every edge
along itself.  So the form of the anomaly vanishes on them.

## Main results

* `Jacobi.Invariance.anomalyIntegral_eq_zero_of_not_connected`.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Jacobi.Invariance

open Diagram

variable {t m : ℕ}

/-- The projection along a vector. -/
def alongProj (y : Convergence.Space) : Convergence.Space →ₗ[ℝ] Convergence.Space :=
  LinearMap.id - ((‖y‖ ^ 2)⁻¹ • (innerₗ Convergence.Space y)).smulRight y

theorem alongProj_apply (y a : Convergence.Space) :
    alongProj y a = (1 : ℝ) • a + (-((‖y‖ ^ 2)⁻¹ * ⟪y, a⟫)) • y := by
  simp [alongProj, sub_eq_add_neg, neg_smul]

theorem alongProj_smul_self (r : ℝ) (y : Convergence.Space) : alongProj y (r • y) = 0 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · rw [map_smul, alongProj_apply, real_inner_self_eq_norm_sq, inv_mul_cancel₀ (by simpa using hy)]
    simp

/-- The form of a diagram on a line vanishes where a motion of the vertices fixes the first and
the last leg and moves every edge along itself. -/
theorem anomalyDensity_eq_zero_of_motion (D : Diagram (Fin t) (Fin (m + 2)))
    (c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)))
    (ξ : Fin t ⊕ Fin (m + 2) → Convergence.Space) (hξ : ξ ≠ 0)
    (h₀ : ξ (Sum.inr 0) = 0) (h₁ : ξ (Sum.inr (Fin.last (m + 1))) = 0)
    (hline : ∀ l, ∃ a : ℝ, ξ (Sum.inr l) = a • lineDirection c.1)
    (hedge : ∀ h, ∃ r : ℝ, ξ (vertexOf (D.pair h)) - ξ (vertexOf h) =
      r • (linePosition c (vertexOf (D.pair h)) - linePosition c (vertexOf h))) :
    D.anomalyDensity c = 0 := by
  choose a ha using hline
  set q := linePosition c with hq
  let z : HalfEdge (Fin t) (Fin (m + 2)) → ℝ :=
    Sum.elim (fun p => ξ (Sum.inl p.1) p.2)
      fun l => if l = 0 ∨ l = Fin.last (m + 1) then 0 else a l
  have hsum : ∑ b, z b • lineFrame c b = ξ := by
    funext v
    rw [Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    rcases v with v | l
    · rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin (m + 2)))), add_zero,
        Fintype.sum_prod_type, Finset.sum_eq_single v (fun w _ hw => by
          simp [z, lineFrame, Ne.symm hw]) (by simp)]
      · ext i
        simp [z, lineFrame, Pi.single_apply]
      · intro l _
        simp only [z, lineFrame, Sum.elim_inr, Pi.smul_apply]
        split_ifs <;> simp_all
    · rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin t × Fin 3))), zero_add,
        Finset.sum_eq_single l]
      · simp only [z, lineFrame, Sum.elim_inr, Pi.smul_apply]
        split_ifs with h e e'
        · simp [e, h₀]
        · simp [e', h₁]
        · simp_all
        · simp_all
        · simp_all
        · simp [ha]
      · intro l' _ hl'
        simp only [z, lineFrame, Sum.elim_inr, Pi.smul_apply]
        split_ifs <;> simp_all [Ne.symm hl']
      · simp
      · intro p _
        simp [lineFrame]
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! h
    exact hξ (by rw [← hsum]; simp [h])
  rw [anomalyDensity, Convergence.directionFormValue_eq_pairForm D (isEdgeDirection_edgeTails D),
    ← hq]
  set y := fun h => q (vertexOf (D.pair h)) - q (vertexOf h) with hy
  have hproj : Convergence.pairForm (Convergence.pair_involutive D)
        (Convergence.mem_iff_pair_notMem (isEdgeDirection_edgeTails D)) y
        (Convergence.edgeVelocity D) (lineFrame c) =
      Convergence.pairForm (Convergence.pair_involutive D)
        (Convergence.mem_iff_pair_notMem (isEdgeDirection_edgeTails D)) y
        (fun h => (alongProj (y h)).comp (Convergence.edgeVelocity D h)) (lineFrame c) := by
    simp only [Convergence.pairForm_apply, LinearMap.comp_apply]
    refine Finset.sum_congr rfl fun σ _ => congrArg (_ * ·) (Finset.prod_congr rfl fun h _ => ?_)
    rw [alongProj_apply, alongProj_apply]
    conv_rhs => arg 1; rw [← one_smul ℝ (y h)]
    exact (Convergence.solidAngleForm_rescale one_pos _ _ _ _ _).symm
  rw [hproj, Convergence.pairForm_eq_zero_of_comb _ _ _ _ _ z hb fun h _ => ?_, mul_zero]
  obtain ⟨r, hr⟩ := hedge h
  rw [hsum, LinearMap.comp_apply, show Convergence.edgeVelocity D h ξ = r • y h from hr,
    alongProj_smul_self]

/-- The form of the anomaly vanishes for a disconnected diagram. -/
theorem anomalyDensity_eq_zero_of_not_connected {D : Diagram (Fin t) (Fin (m + 2))}
    (hD : ¬D.Connected) {c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ D.anomalyDomain) : D.anomalyDensity c = 0 := by
  classical
  obtain ⟨a₀, ha₀⟩ : ∃ a, ¬D.Linked (Sum.inr 0) a := by
    by_contra! h
    exact hD ⟨⟨Sum.inr 0⟩, fun a b => (h a).symm.trans (h b)⟩
  set q := linePosition c with hq
  set x := lineDirection c.1 with hx
  have hx0 : x ≠ 0 := by
    intro e
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) e
    simp [hx, lineDirection] at h0
    nlinarith [Real.sin_sq_add_cos_sq c.1.1, Real.sin_sq_add_cos_sq c.1.2]
  have hlast : lineParameter c.2.1 (Fin.last (m + 1)) = 1 := by
    rw [lineParameter, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
  have hq0 : q (Sum.inr 0) = 0 := by simp [hq, linePosition, lineParameter]
  have hstep : ∀ h, D.Linked (Sum.inr 0) (vertexOf (D.pair h)) ↔
      D.Linked (Sum.inr 0) (vertexOf h) := fun h =>
    ⟨fun e => e.trans (D.linked_pair h).symm, fun e => e.trans (D.linked_pair h)⟩
  by_cases hl : D.Linked (Sum.inr 0) (Sum.inr (Fin.last (m + 1)))
  · refine anomalyDensity_eq_zero_of_motion D c
      (fun b => if D.Linked (Sum.inr 0) b then 0 else x) (fun e => hx0 ?_) (if_pos (.refl D _))
      (if_pos hl) (fun l => ⟨if D.Linked (Sum.inr 0) (Sum.inr l) then 0 else 1, ?_⟩)
      fun h => ⟨0, by simp [hstep h]⟩
    · simpa [ha₀] using congrFun e a₀
    · split_ifs <;> simp [← hx]
  · refine anomalyDensity_eq_zero_of_motion D c
      (fun b => q b - if D.Linked (Sum.inr 0) b then 0 else x) (fun e => ?_)
      (by simp [Linked.refl D, hq0]) (by simp [hl, hq, linePosition, hlast, ← hx])
      (fun l => ⟨lineParameter c.2.1 l - if D.Linked (Sum.inr 0) (Sum.inr l) then 0 else 1, ?_⟩)
      fun h => ⟨1, by simp [hstep h, hq, sub_sub_sub_cancel_right]⟩
    · set b := vertexOf (D.pair (Sum.inr 0)) with hb
      have hb0 : b ≠ Sum.inr 0 := fun e' => D.pair_ne (Sum.inr 0) (by
        rcases hp : D.pair (Sum.inr 0) with ⟨v, i⟩ | l <;> simp [hb, hp, vertexOf] at e'
        rw [e'])
      have he : D.Linked (Sum.inr 0) b := D.linked_pair (Sum.inr 0)
      have := congrFun e b
      simp only [he, if_true, sub_zero, Pi.zero_apply] at this
      exact hb0 (hc.2.2 (this.trans hq0.symm))
    · split_ifs <;> simp [hq, linePosition, ← hx, sub_smul]

/-- The integral of a disconnected diagram on a line is zero. -/
theorem anomalyIntegral_eq_zero_of_not_connected {D : Diagram (Fin t) (Fin (m + 2))}
    (hD : ¬D.Connected) : D.anomalyIntegral = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ hc => anomalyDensity_eq_zero_of_not_connected hD hc

end Jacobi.Invariance
