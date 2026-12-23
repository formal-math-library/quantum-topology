/-
The Euler characteristic of a space from that of its double.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.StepSheet
import Canon.Bridge.Proofs.Topology.CoverEuler

/-!
# Doubles

Two copies of a space are joined by intervals over finitely many points.  The Euler characteristic
of the result is twice that of the space less the number of intervals.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_hasEulerChar_of_double`
* `FurtherTheorems.ZeroSurgery.isConnected_half`
-/

noncomputable section

open Set Function Topology Canon
open scoped ContinuousMap unitInterval

namespace FurtherTheorems.ZeroSurgery

variable {D : Type} [TopologicalSpace D]

/-- Two copies of a space, joined by intervals over the points of a set. -/
def double (B : Set D) : Set (D × ℝ) := {q | |q.2| ≤ 1 ∧ (|q.2| = 1 ∨ q.1 ∈ B)}

omit [TopologicalSpace D] in
/-- A point of the double above the lower copy moves straight to the upper copy, and rises. -/
private theorem line_mem {B : Set D} {ε : ℝ} (hε : |ε| = 1) {q : D × ℝ} (hq : q ∈ double B)
    (h : -1 < ε * q.2) (s : I) : (q.1, (1 - (s : ℝ)) * ε + s * q.2) ∈ double B ∧
      ε * q.2 ≤ ε * ((1 - (s : ℝ)) * ε + s * q.2) := by
  obtain ⟨ht, hd⟩ := hq
  have hε2 : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have hle : ε * q.2 ≤ 1 := (le_abs_self _).trans (by rwa [abs_mul, hε, one_mul])
  obtain ⟨h0, h1⟩ := s.2
  refine ⟨⟨?_, hd.imp (fun h' => ?_) id⟩, ?_⟩
  · calc |(1 - (s : ℝ)) * ε + s * q.2| ≤ |(1 - (s : ℝ)) * ε| + |s * q.2| := abs_add_le _ _
      _ = (1 - s) * |ε| + s * |q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg h0]
      _ ≤ 1 := by rw [hε]; nlinarith
  · have : q.2 = ε := (abs_eq_abs.1 (h'.trans hε.symm)).resolve_right fun h' => by
      rw [h', mul_neg, hε2] at h
      exact lt_irrefl _ h
    show |(1 - (s : ℝ)) * ε + s * q.2| = 1
    rw [this, ← add_mul, sub_add_cancel, one_mul, hε]
  · rw [show ε * ((1 - (s : ℝ)) * ε + s * q.2) = (1 - s) * (ε * ε) + s * (ε * q.2) by ring, hε2]
    nlinarith

/-- **A half of the double** of a connected space is connected. -/
theorem isConnected_half [ConnectedSpace D] (B : Set D) {ε : ℝ} (hε : |ε| = 1) :
    IsConnected {q | q ∈ double B ∧ 0 ≤ ε * q.2} := by
  have hε2 : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have htop : ∀ d : D, (d, ε) ∈ {q | q ∈ double B ∧ 0 ≤ ε * q.2} := fun d =>
    ⟨⟨hε.le, .inl hε⟩, hε2 ▸ zero_le_one⟩
  obtain ⟨d₀⟩ : Nonempty D := inferInstance
  refine ⟨⟨_, htop d₀⟩, isPreconnected_of_forall (d₀, ε) fun q hq =>
    ⟨range (fun d : D => (d, ε)) ∪ range fun s : I => (q.1, (1 - (s : ℝ)) * ε + s * q.2),
      ?_, .inl ⟨d₀, rfl⟩, .inr ⟨1, by simp⟩, ?_⟩⟩
  · rintro _ (⟨d, rfl⟩ | ⟨s, rfl⟩)
    · exact htop d
    · obtain ⟨h1, h2⟩ := line_mem hε hq.1 (by linarith [hq.2]) s
      exact ⟨h1, hq.2.trans h2⟩
  · exact IsPreconnected.union (q.1, ε) ⟨q.1, rfl⟩ ⟨0, by simp⟩
      (isPreconnected_range (by fun_prop)) (isPreconnected_range (by fun_prop))

/-- The part of the double near one copy shrinks to that copy. -/
private def halfEquiv (B : Set D) {ε : ℝ} (hε : |ε| = 1) :
    {q : double B | -(1 / 2) < ε * q.1.2} ≃ₕ D where
  toFun := ⟨fun q => q.1.1.1, by fun_prop⟩
  invFun := ⟨fun d => ⟨⟨(d, ε), hε.le, .inl hε⟩, by
    show -(1 / 2) < ε * ε
    nlinarith [mul_self_nonneg ε]⟩, by fun_prop⟩
  left_inv := by
    have hm : ∀ (s : I) (q : {q : double B | -(1 / 2) < ε * q.1.2}),
        (q.1.1.1, (1 - (s : ℝ)) * ε + s * q.1.1.2) ∈ double B ∧
          -(1 / 2) < ε * ((1 - (s : ℝ)) * ε + s * q.1.1.2) := fun s q => by
      have hq : -(1 / 2) < ε * q.1.1.2 := q.2
      obtain ⟨h1, h2⟩ := line_mem hε q.1.2 (by linarith) s
      exact ⟨h1, hq.trans_le h2⟩
    refine ⟨⟨⟨fun p => ⟨⟨_, (hm p.1 p.2).1⟩, (hm p.1 p.2).2⟩, ?_⟩, fun q => ?_, fun q => ?_⟩⟩
    · exact Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
    · exact Subtype.ext (Subtype.ext (Prod.ext rfl (by simp)))
    · exact Subtype.ext (Subtype.ext (Prod.ext rfl (by simp)))
  right_inv := ⟨ContinuousMap.Homotopy.refl _⟩

/-- The intervals of the double shrink to their middles. -/
private def middleEquiv (B : Set D) : {q : double B | |q.1.2| < 1 / 2} ≃ₕ B where
  toFun := ⟨fun q => ⟨q.1.1.1, q.1.2.2.resolve_left fun h => by
    have h1 : |q.1.1.2| < 1 / 2 := q.2
    rw [h] at h1
    norm_num at h1⟩, by fun_prop⟩
  invFun := ⟨fun b => ⟨⟨(b, 0), by simp [double]⟩, by simp⟩, by fun_prop⟩
  left_inv := by
    have hm : ∀ (s : I) (q : {q : double B | |q.1.2| < 1 / 2}),
        (q.1.1.1, s * q.1.1.2) ∈ double B ∧ |s * q.1.1.2| < 1 / 2 :=
        fun s ⟨⟨⟨d, t⟩, ht, hd⟩, hq⟩ => by
      change |t| = 1 ∨ d ∈ B at hd
      change |t| < 1 / 2 at hq
      have h1 : |(s : ℝ) * t| < 1 / 2 := by
        rw [abs_mul, abs_of_nonneg s.2.1]
        exact (mul_le_of_le_one_left (abs_nonneg t) s.2.2).trans_lt hq
      exact ⟨⟨h1.le.trans (by norm_num), .inr (hd.resolve_left fun h => by
        rw [h] at hq
        norm_num at hq)⟩, h1⟩
    refine ⟨⟨⟨fun p => ⟨⟨_, (hm p.1 p.2).1⟩, (hm p.1 p.2).2⟩, ?_⟩, fun q => ?_, fun q => ?_⟩⟩
    · exact Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
    · exact Subtype.ext (Subtype.ext (Prod.ext rfl (by simp)))
    · exact Subtype.ext (Subtype.ext (Prod.ext rfl (by simp)))
  right_inv := ⟨ContinuousMap.Homotopy.refl _⟩

/-- **The Euler characteristic of a double** is twice that of the space less the number of
intervals. -/
theorem exists_hasEulerChar_of_double [T1Space D] {B : Set D} (hB : B.Finite) {r : ℤ}
    (h : HasEulerChar (double B) r) : ∃ a, HasEulerChar D a ∧ 2 * a = r + B.ncard := by
  have := hB.to_subtype
  have hc : Continuous fun q : double B => q.1.2 := continuous_snd.comp continuous_subtype_val
  have hU : ∀ ε : ℝ, IsOpen {q : double B | -(1 / 2) < ε * q.1.2} := fun ε =>
    isOpen_lt continuous_const (continuous_const.mul hc)
  have hcov : {q : double B | -(1 / 2) < 1 * q.1.2} ∪ {q : double B | -(1 / 2) < -1 * q.1.2} =
      univ := eq_univ_of_forall fun q => by
    rcases le_or_gt 0 q.1.2 with h | h
    · exact .inl (show -(1 / 2) < 1 * q.1.2 by linarith)
    · exact .inr (show -(1 / 2) < -1 * q.1.2 by linarith)
  have hI : HasEulerChar ↥({q : double B | -(1 / 2) < 1 * q.1.2} ∩
      {q : double B | -(1 / 2) < -1 * q.1.2}) B.ncard := by
    rw [show {q : double B | -(1 / 2) < 1 * q.1.2} ∩ {q : double B | -(1 / 2) < -1 * q.1.2} =
      {q : double B | |q.1.2| < 1 / 2} from ext fun q => by
        show (-(1 / 2) < 1 * q.1.2 ∧ -(1 / 2) < -1 * q.1.2) ↔ |q.1.2| < 1 / 2
        rw [abs_lt]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith]
    exact (hasEulerChar_of_discrete B).of_homotopyEquiv (middleEquiv B).symm
  obtain ⟨a, ha⟩ := HasEulerChar.exists_of_cover (hU 1) (hU (-1)) hcov h hI
  have hD := ha.of_homotopyEquiv (halfEquiv B (by simp))
  have := h.unique (ha.of_cover (hU 1) (hU (-1)) hcov
    (hD.of_homotopyEquiv (halfEquiv B (by simp)).symm) hI)
  exact ⟨a, hD, by linarith⟩

end FurtherTheorems.ZeroSurgery

end
