/-
The structures of a system of tubes depend only on the times of the curves near a point.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeStructure

/-!
# The structures of a system of tubes are local

The complex structure and the metric of a system of tubes at a point change with the times only when
the curves near the point do.

## Main definitions and results

* `TubeSystem.AgreeAt τ τ' p`: the curves near the point are the same at the times `τ` and `τ'`.
* `TubeSystem.AgreeAt.complex_eq`, `TubeSystem.AgreeAt.metric_eq`: then so are the structures.
-/

open Filter Topology SingularInstanton
open scoped Quaternion

noncomputable section

namespace FurtherProofs.SingularCube.TubeSystem

variable {ι κ : Type*} [Fintype ι] (T : TubeSystem ι κ)

/-- At the times `τ` and `τ'` each curve has the same equation near the point `p` and the same rate
there, or both times `p` is not in its tube. -/
def AgreeAt (τ τ' : ι → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ j, (T.curve j).equation τ =ᶠ[𝓝 (Diagram.vertProj p)] (T.curve j).equation τ' ∧
      (T.curve j).rate τ (Diagram.vertProj p) = (T.curve j).rate τ' (Diagram.vertProj p) ∨
    T.size ≤ ‖(T.curve j).zeta τ p‖ ^ 2 ∧ T.size ≤ ‖(T.curve j).zeta τ' p‖ ^ 2

namespace AgreeAt

variable {T} {τ τ' : ι → ℝ} {p : EuclideanSpace ℝ (Fin 3)}

omit [Fintype ι] in
/-- The complex equations are the same. -/
private theorem zeta_eq {C : PlaneCurve ι}
    (h : C.equation τ =ᶠ[𝓝 (Diagram.vertProj p)] C.equation τ') : C.zeta τ p = C.zeta τ' p := by
  rw [PlaneCurve.zeta, PlaneCurve.zeta, h.eq_of_nhds]

/-- The same curves pass through the point. -/
theorem zeta_eq_zero_iff (h : T.AgreeAt τ τ' p) (j : κ) :
    (T.curve j).zeta τ p = 0 ↔ (T.curve j).zeta τ' p = 0 := by
  rcases h j with h | h
  · rw [zeta_eq h.1]
  · have h0 (σ : ι → ℝ) (hσ : T.size ≤ ‖(T.curve j).zeta σ p‖ ^ 2) : (T.curve j).zeta σ p ≠ 0 :=
      fun h0 => by
        rw [h0] at hσ
        simpa using T.size_pos.trans_le hσ
    exact iff_of_false (h0 _ h.1) (h0 _ h.2)

/-- The weights are the same, and they are zero unless the curve has the same equation and rate. -/
private theorem weight_eq (h : T.AgreeAt τ τ' p) {m : ℝ} (hm : 2 ≤ m) (j : κ) :
    T.weight m j τ p = T.weight m j τ' p ∧ (T.weight m j τ' p = 0 ∨
      (T.curve j).equation τ =ᶠ[𝓝 (Diagram.vertProj p)] (T.curve j).equation τ' ∧
        (T.curve j).rate τ (Diagram.vertProj p) = (T.curve j).rate τ' (Diagram.vertProj p)) := by
  rcases h j with h | h
  · exact ⟨by rw [weight, weight, zeta_eq h.1], .inr h⟩
  · have h0 (σ : ι → ℝ) (hσ : T.size ≤ ‖(T.curve j).zeta σ p‖ ^ 2) : T.weight m j σ p = 0 :=
      weight_of_ge (mul_le_mul hm hσ T.size_pos.le (by linarith))
    exact ⟨(h0 _ h.1).trans (h0 _ h.2).symm, .inl (h0 _ h.2)⟩

variable [Fintype κ]

/-- The vector fields are the same. -/
private theorem field_eq (h : T.AgreeAt τ τ' p) : T.field τ p = T.field τ' p := by
  have h1 (j : κ) : T.weight 2 j τ p • (T.curve j).velocity τ (Diagram.vertProj p) =
      T.weight 2 j τ' p • (T.curve j).velocity τ' (Diagram.vertProj p) := by
    obtain ⟨h2, h3 | h3⟩ := h.weight_eq le_rfl j
    · rw [h2, h3, zero_smul, zero_smul]
    · rw [h2, PlaneCurve.velocity, PlaneCurve.velocity, h3.1.fderiv_eq, h3.2]
  rw [field, Finset.sum_congr rfl fun j _ => (h.weight_eq le_rfl j).1,
    Finset.sum_congr rfl fun j _ => h1 j, field]

/-- The slopes are the same. -/
private theorem slope_eq (h : T.AgreeAt τ τ' p) : T.slope τ p = T.slope τ' p := by
  simp only [slope, (h.weight_eq le_rfl _).1]

/-- The frames are the same. -/
private theorem frame_eq {x : ℍ[ℝ]} (h : T.AgreeAt τ τ' (T.chart x)) :
    T.frame τ x = T.frame τ' x := by
  rw [frame, frame, h.field_eq, h.slope_eq]

/-- **The complex structures are the same.** -/
theorem complex_eq {x : ℍ[ℝ]} (h : T.AgreeAt τ τ' (T.chart x)) :
    T.complex τ x = T.complex τ' x := by
  have h1 : T.direction τ x = T.direction τ' x := by
    ext k
    rw [direction, direction, h.field_eq]
  rw [complex, complex, h.frame_eq, h1]

/-- **The metrics are the same.** -/
theorem metric_eq {x : ℍ[ℝ]} (h : T.AgreeAt τ τ' (T.chart x)) : T.metric τ x = T.metric τ' x := by
  rw [metric, metric, h.frame_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨h2, h3 | h3⟩ := h.weight_eq (m := 8) (by norm_num) j
  · rw [h2, h3, zero_smul, zero_smul]
  · have h4 (c : Fin 4 → ℝ) : T.zetaForm j τ x c = T.zetaForm j τ' x c := by
      rw [zetaForm, zetaForm, PlaneCurve.zetaDeriv, PlaneCurve.zetaDeriv, h3.1.fderiv_eq, h3.2]
    rw [h2]
    congr 1
    ext μ ν
    simp only [coneGram, Matrix.of_apply, h4, zeta_eq h3.1]

end AgreeAt

end FurtherProofs.SingularCube.TubeSystem
