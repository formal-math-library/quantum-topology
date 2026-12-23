/-
Cut-off translations in the normal directions of a tube.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.Defs

/-!
# Shifting the normal coordinates of a tube

For a cut-off function `β` of the normal coordinates of a tube `π : ℝ³ → M` and a small vector `v`
of the plane, the maps which subtract `u β v` from the normal coordinates form a diffeotopy of `M`.

## Main results

* `FurtherProofs.SkeinFloer.tubeMove`: the maps.
* `FurtherProofs.SkeinFloer.exists_forall_isInteriorDiffeotopy_tubeMove`: they form a diffeotopy.
* `FurtherProofs.SkeinFloer.tubeMove_mem_tubeCircle_iff`: the circles which are moved to a given
  circle of the tube.
-/

open Set Function Metric
open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein CoreComplement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {π : EuclideanSpace ℝ (Fin 3) → M} {β : ℝ × ℝ → ℝ}

/-- The map of `M` which subtracts `u β v` from the normal coordinates of the tube `π`. -/
def tubeMove (π : EuclideanSpace ℝ (Fin 3) → M) (β : ℝ × ℝ → ℝ) (v : ℝ × ℝ) (u : ℝ) : M → M :=
  coverImplant π fun p => tubeShift β v (u, p)

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The moved points of the tube. -/
theorem tubeMove_apply (hfib : ∀ x y, π x = π y ↔ x - y ∈ tubeLattice) (v : ℝ × ℝ) (u : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : tubeMove π β v u (π p) = π (tubeShift β v (u, p)) :=
  coverImplant_apply hfib (fun z _ hγ => tubeShift_add β v u z hγ) p

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The map sends to the circle with normal coordinates `(r, 0)` the points of the tube whose
shifted normal coordinates are `(r, 0)`. -/
theorem tubeMove_mem_tubeCircle_iff (hfib : ∀ x y, π x = π y ↔ x - y ∈ tubeLattice) (v : ℝ × ℝ)
    (u r : ℝ) (x : M) : tubeMove π β v u x ∈ tubeCircle π r ↔
      ∃ p, π p = x ∧ p 1 - u * β (p 1, p 2) * v.1 = r ∧ p 2 - u * β (p 1, p 2) * v.2 = 0 := by
  constructor
  · rintro ⟨q, ⟨hq1, hq2⟩, hqx⟩
    have hx : x ∈ range π := (coverImplant_mem_range_iff hfib
      (fun z _ hγ => tubeShift_add β v u z hγ)).1 ⟨q, hqx⟩
    obtain ⟨p, rfl⟩ := hx
    rw [tubeMove_apply hfib] at hqx
    have hγ := (hfib _ _).1 hqx
    have e1 := apply_add_of_mem_zmultiples_single hγ (tubeShift β v (u, p))
      (show (1 : Fin 3) ≠ 0 by decide)
    have e2 := apply_add_of_mem_zmultiples_single hγ (tubeShift β v (u, p))
      (show (2 : Fin 3) ≠ 0 by decide)
    rw [add_sub_cancel] at e1 e2
    refine ⟨p, rfl, ?_, ?_⟩
    · rw [← hq1, e1]
      simp [tubeShift]
    · rw [← hq2, e2]
      simp [tubeShift]
  · rintro ⟨p, rfl, h1, h2⟩
    rw [tubeMove_apply hfib]
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [← h1]
      simp [tubeShift]
    · rw [← h2]
      simp [tubeShift]

variable [T2Space M] [IsManifold I ∞ M]

/-- **Shifts of the normal coordinates.**  For a smooth cut-off function `β` of compact support
and small vectors `v`, the maps which subtract `u β v` from the normal coordinates of a tube form a
diffeotopy, and they preserve each orientation to which the tube carries the standard one. -/
theorem exists_forall_isInteriorDiffeotopy_tubeMove (hE : Module.finrank ℝ E = 3)
    (hπ : IsLatticeCover I π tubeLattice) (hβ : ContDiff ℝ ∞ β) (hc : HasCompactSupport β) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : ℝ × ℝ, ‖v‖ < ε → IsInteriorDiffeotopy I (tubeMove π β v) ∧
      ∀ o : Manifold.Orientation I M, (Manifold.Orientation.euclidean 3).Preserves o π →
        ∀ u ∈ Icc (0 : ℝ) 1, o.Preserves o (tubeMove π β v u) := by
  have hfib := hπ.2.2.2
  have hloc : ∀ z, IsLocalDiffeomorphAt (𝓡 3) I ∞ π z := hπ.isLocalDiffeomorphAt hE
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) hc hβ (by simp)
  obtain ⟨ρ, hρ⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hβ0 : ∀ z : EuclideanSpace ℝ (Fin 3), ((z 1, z 2) : ℝ × ℝ) ∉ closedBall (0 : ℝ × ℝ) ρ →
      β (z 1, z 2) = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hρ h)
  -- the compact set whose translates contain the points which are moved
  set K : Set (EuclideanSpace ℝ (Fin 3)) :=
    (fun q : ℝ × ℝ × ℝ =>
      (q.1 • EuclideanSpace.single 0 1 + normalVec q.2 : EuclideanSpace ℝ (Fin 3))) ''
        (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℝ × ℝ) ρ) with hK
  have hKc : IsCompact K := by
    refine (isCompact_Icc.prod (isCompact_closedBall _ _)).image ?_
    unfold normalVec
    fun_prop
  have hid : ∀ (v : ℝ × ℝ) (u : ℝ) (z : EuclideanSpace ℝ (Fin 3)),
      (∀ γ ∈ tubeLattice, z + γ ∉ K) → tubeShift β v (u, z) = z := by
    intro v u z hz
    refine tubeShift_of_eq_zero v u (hβ0 z fun hzρ => ?_)
    refine hz ((-⌊z 0⌋) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
      (AddSubgroup.zsmul_mem_zmultiples _ _) ⟨(Int.fract (z 0), (z 1, z 2)), ⟨?_, hzρ⟩, ?_⟩
    · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · ext j
      fin_cases j
      · simp [normalVec, ← Int.self_sub_floor, sub_eq_add_neg]
      · simp [normalVec]
      · simp [normalVec]
  have hCpos : (0 : ℝ) < 2 * ((C : ℝ) + 1) := by positivity
  refine ⟨1 / (2 * ((C : ℝ) + 1)), by positivity, fun v hv => ?_⟩
  have hv2 : C * ‖normalVec v‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    have h2 : ‖normalVec v‖ ≤ 2 * ‖v‖ := norm_normalVec_le v
    have h3 : 2 * ‖v‖ < 1 / ((C : ℝ) + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      rw [lt_div_iff₀ hCpos] at hv
      linarith
    have h4 : (C : ℝ) * (1 / ((C : ℝ) + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left (h2.trans h3.le) C.coe_nonneg]
  have hequiv : ∀ (u : ℝ) (z : EuclideanSpace ℝ (Fin 3)), ∀ γ ∈ tubeLattice,
      tubeShift β v (u, z + γ) = tubeShift β v (u, z) + γ := fun u z γ hγ =>
    tubeShift_add β v u z hγ
  have hl : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun z => tubeShift β v (u, z)) z := by
    intro u hu z
    obtain ⟨D, hD, -⟩ := exists_diffeomorph_tubeShift hβ hC hv2 hu
    have e : (fun z => tubeShift β v (u, z)) = D := funext fun z => (hD z).symm
    rw [e]
    exact D.isLocalDiffeomorph z
  refine ⟨isInteriorDiffeotopy_coverImplant hfib hloc hπ.2.2.1 (contDiff_tubeShift hβ v) hequiv hKc
    (hid v) (tubeShift_zero β v) (fun u hu => ?_) hl, fun o ho u hu => ?_⟩
  · obtain ⟨D, hD, -⟩ := exists_diffeomorph_tubeShift hβ hC hv2 hu
    have e : (fun z => tubeShift β v (u, z)) = D := funext fun z => (hD z).symm
    rw [e]
    exact D.injective
  · obtain ⟨D, hD, hdet⟩ := exists_diffeomorph_tubeShift hβ hC hv2 hu
    exact preserves_coverImplant_of_det_pos hfib hloc (hequiv u) (hl u hu) hKc (hid v u) hdet ho

end FurtherProofs.SkeinFloer
