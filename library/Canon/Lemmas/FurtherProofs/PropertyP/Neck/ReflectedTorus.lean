/-
The reflection of a double torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SewnTori
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.TorusLabels

/-!
# The reflection of a double torus

The complex conjugation of the two coordinates of a double torus gives coordinates of the same
surface in the other orientation.  The second label is inverted.

## Main results

* `FurtherProofs.PropertyP.IsDoubleTorus.comp_conj`
* `FurtherProofs.PropertyP.IsTorusLabel.comp_conj`
-/

open scoped ContDiff Manifold ComplexConjugate
open Set Function Real

noncomputable section

namespace FurtherProofs.PropertyP

/-- The turns of the opposite number. -/
theorem turns_neg (y : ℝ) : turns (-y) = -turns y := by
  obtain ⟨q, h1, h2⟩ : ∃ q : ℤ, 2 * (q : ℝ) ≤ 4 * y + 3 / 2 ∧ 4 * y + 3 / 2 ≤ 2 * q + 3 :=
    ⟨⌊(4 * y + 3 / 2) / 2⌋, by linarith [Int.floor_le ((4 * y + 3 / 2) / 2)],
      by linarith [Int.lt_floor_add_one ((4 * y + 3 / 2) / 2)]⟩
  rw [turns_eq h1 h2, turns_eq (q := -q) (by push_cast; linarith) (by push_cast; linarith),
    show 4 * -y + 3 / 2 - 2 * ((-q : ℤ) : ℝ) - 1 = 1 - (4 * y + 3 / 2 - 2 * q - 1) by
      push_cast; ring, smoothTransition_one_sub]
  obtain ⟨k, rfl | rfl⟩ := q.even_or_odd'
  · rw [show -(2 * k) / 2 = -k by omega, show (-(2 * k) + 1) / 2 = -k by omega,
      show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
    push_cast
    ring
  · rw [show -(2 * k + 1) / 2 = -k - 1 by omega, show (-(2 * k + 1) + 1) / 2 = -k by omega,
      show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    push_cast
    ring

theorem conj_add_int (z : ℂ) (m n : ℤ) : conj (z + ⟨m, n⟩) = conj z + ⟨m, (-n : ℤ)⟩ := by
  apply Complex.ext <;> simp [add_comm]

theorem ringInversion_conj (z : ℂ) : ringInversion (conj z) = conj (ringInversion z) := by
  rw [ringInversion, ringInversion, Complex.normSq_conj, Complex.real_smul, Complex.real_smul,
    map_mul, Complex.conj_ofReal]

theorem conj_mem_widePlane {z : ℂ} (hz : z ∈ widePlane) : conj z ∈ widePlane := fun m n => by
  have h := hz m (-n)
  rwa [Int.cast_neg, sub_neg_eq_add, ← abs_neg (z.im + n), neg_add'] at h

theorem conj_mem_gluingRing {z : ℂ} (hz : z ∈ gluingRing) : conj z ∈ gluingRing := by
  simpa [gluingRing] using hz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {R : Type*} [TopologicalSpace R] [ChartedSpace H R]
  {up low : ℂ → R}

theorem IsHoledTorus.comp_conj {p : ℂ → R} (h : IsHoledTorus I p) : IsHoledTorus I (p ∘ conj) where
  isLocalDiffeomorphAt z hz := (Complex.conjCLE.toDiffeomorph.isLocalDiffeomorph z).comp I R
    (h.isLocalDiffeomorphAt _ (conj_mem_holedPlane hz))
  eq_iff _ _ hz hz' :=
    (h.eq_iff _ _ (conj_mem_holedPlane hz) (conj_mem_holedPlane hz')).trans conj_eq_add_iff

/-- **A double torus can be reflected.** -/
theorem IsDoubleTorus.comp_conj (h : IsDoubleTorus I up low) :
    IsDoubleTorus I (up ∘ conj) (low ∘ conj) where
  isHoledTorus_up := h.isHoledTorus_up.comp_conj
  isHoledTorus_low := h.isHoledTorus_low.comp_conj
  eq_iff z z' hz hz' := by
    refine (h.eq_iff _ _ (conj_mem_holedPlane hz) (conj_mem_holedPlane hz')).trans ?_
    constructor
    · rintro ⟨w, hw, m, n, m', n', h1, h2⟩
      refine ⟨conj w, conj_mem_gluingRing hw, m, -n, m', -n', ?_, ?_⟩
      · rw [← Complex.conj_conj z, h1, conj_add_int]
      · rw [← Complex.conj_conj z', h2, conj_add_int, ringInversion_conj]
    · rintro ⟨w, hw, m, n, m', n', rfl, rfl⟩
      exact ⟨conj w, conj_mem_gluingRing hw, m, -n, m', -n', conj_add_int _ _ _,
        (conj_add_int _ _ _).trans (by rw [ringInversion_conj])⟩
  exists_eq x := by
    obtain ⟨z, hz, h1⟩ := h.exists_eq x
    exact ⟨conj z, conj_mem_holedPlane hz, by simpa using h1⟩

/-- The labels of the reflected torus. -/
theorem IsTorusLabel.comp_conj {α : Fin 2 → R → Circle} (h : IsTorusLabel I up low α) :
    IsTorusLabel I (up ∘ conj) (low ∘ conj) ![α 0, (α 1)⁻¹] where
  contMDiff := Fin.forall_fin_two.2 ⟨h.contMDiff 0, (h.contMDiff 1).inv⟩
  apply_up := Fin.forall_fin_two.2 ⟨fun z hz => h.apply_up 0 _ (conj_mem_widePlane hz),
    fun z hz => inv_eq_one.2 (h.apply_up 1 _ (conj_mem_widePlane hz))⟩
  apply_low := Fin.forall_fin_two.2 ⟨fun z hz => h.apply_low 0 _ (conj_mem_holedPlane hz),
    fun z hz => by
      refine (congrArg (·⁻¹) (h.apply_low 1 _ (conj_mem_holedPlane hz))).trans ?_
      show (Circle.exp (2 * π * turns (-z.im)))⁻¹ = Circle.exp (2 * π * turns z.im)
      rw [turns_neg, mul_neg, Circle.exp_neg, inv_inv]⟩

end FurtherProofs.PropertyP
