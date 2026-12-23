/-
Lemmas only: the slope of the value of a side.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Coarse.SideValue

/-!
# The slope of the value of a side

Along an axis the value of a two-sided set changes only with exposed faces of the set on that axis,
and in the sense in which they face.  Strictly between zero and one it is regular.

## Main results

* `FloerLinks.Lattice.IsTwoSided.exists_exposed_of_fderiv_sideValue_ne_zero`
* `FloerLinks.Lattice.IsTwoSided.fderiv_sideValue_ne_zero`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Finset
open FloerLinks.Detection (outerFaces mem_outerFaces)
open scoped ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {P : Finset Vertex} {v : Vertex} {y : Space}

namespace IsTwoSided

variable (hP : IsTwoSided P)

include hP

/-- Near a vertex the value is the share of the sector of the set. -/
theorem eventually_sideValue_eq_sectorValue (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hv : IsNear v (latticeCoords N y)) {o : Octant} (ho : octantCube v o ∈ P) :
    sideValue N κ P =ᶠ[𝓝 y] sectorValue N κ (↑(outerFaces P) : Set Square) v o :=
  (eventually_isNear_latticeCoords hv).mono fun z hz => by
    rw [hP.sectorValue_eq hκ hκ₁ hz o, if_pos ho]

/-- **The value changes along an axis only with faces exposed on it**, in the sense in which they
face. -/
theorem exists_exposed_of_fderiv_sideValue_ne_zero (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hv : IsNear v (latticeCoords N y)) {q : Plane}
    (h : fderiv ℝ (sideValue N κ P) y (EuclideanSpace.single (axisIndex q) 1) ≠ 0) :
    ∃ o, octantCube v o ∈ P ∧ IsExposed (↑(outerFaces P) : Set Square) v o q ∧
      0 < fderiv ℝ (sideValue N κ P) y (EuclideanSpace.single (axisIndex q) 1) *
        sideSgn (o.side q) := by
  classical
  set w : Space := EuclideanSpace.single (axisIndex q) 1 with hw
  obtain ⟨o₁, ho₁⟩ : ∃ o, octantCube v o ∈ P := by
    by_contra! hnone
    refine h ?_
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ))
      ((eventually_sideValue_eq_sum (P := P) hκ hκ₁ hv).mono fun z hz => by simp [hz, hnone])]
    simp
  have he := (hP.eventually_sideValue_eq_sectorValue hκ hκ₁ hv ho₁).fderiv_eq (𝕜 := ℝ)
  rw [he, fderiv_sectorValue] at h ⊢
  obtain ⟨d, hd⟩ := (hP.acute v).exists_direction o₁
  set p := magnified N κ v y
  set e := κ⁻¹ • latticeCoords N w
  have hcoord : ∀ r, pointCoord r e = if r = q then κ⁻¹ * N else 0 := fun r => by
    cases r <;> cases q <;>
      simp [e, hw, axisIndex, pointCoord, latticeCoords]
  have hf : HasFDerivAt (sectorFun (↑(outerFaces P) : Set Square) v o₁)
      (fderiv ℝ (sectorFun (↑(outerFaces P) : Set Square) v o₁) p)
      ((fun t : ℝ => p + t • e) 0) := by
    simpa using (contDiff_sectorFun.differentiable (by simp) p).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add p
  have hval : fderiv ℝ (sectorFun (↑(outerFaces P) : Set Square) v o₁) p e =
      κ⁻¹ * N * -(d q : ℝ) *
        (deriv step (pointCoord q p - normalCoord q v) *
          exposedWeight (↑(outerFaces P) : Set Square) v o₁ q p) := by
    refine ((hf.comp_hasDerivAt (f := fun t : ℝ => p + t • e) (0 : ℝ) hl).unique
      (hasDerivAt_sectorFun hd p e 0)).trans ?_
    rw [zero_smul, add_zero, sum_eq_single q (fun r _ hr => by simp [hcoord r, hr])
      (fun h' => absurd (mem_planes q) h'), hcoord q, if_pos rfl]
    ring
  rw [hval] at h ⊢
  obtain ⟨a, ha, hwa⟩ := exists_ne_zero_of_sum_ne_zero
    (show exposedWeight (↑(outerFaces P) : Set Square) v o₁ q p ≠ 0 from fun h0 => h (by
      rw [h0, mul_zero, mul_zero]))
  rw [mem_filter, mem_sector] at ha
  refine ⟨a, ((hP.sameSector v o₁ a).1 ha.1).1 ho₁, ha.2, ?_⟩
  have hds : (-(d q : ℝ)) * sideSgn (a.side q) = 1 := by
    rw [hd.2 a q ha.1 ha.2]
    cases a.side q <;> simp [sideSgn]
  calc (0 : ℝ) < κ⁻¹ * N * (deriv step (pointCoord q p - normalCoord q v) *
        exposedWeight (↑(outerFaces P) : Set Square) v o₁ q p) := by
        refine lt_of_le_of_ne (mul_nonneg (by positivity)
          (mul_nonneg monotone_step.deriv_nonneg (exposedWeight_nonneg q p))) fun h0 => h ?_
        rw [mul_right_comm (κ⁻¹ * N), ← h0, zero_mul]
    _ = _ := by linear_combination -(κ⁻¹ * N * (deriv step (pointCoord q p - normalCoord q v) *
        exposedWeight (↑(outerFaces P) : Set Square) v o₁ q p)) * hds

/-- **Strictly between zero and one the value is regular.** -/
theorem fderiv_sideValue_ne_zero (hN : 0 < N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (h₀ : 0 < sideValue N κ P y) (h₁ : sideValue N κ P y < 1) :
    fderiv ℝ (sideValue N κ P) y ≠ 0 := by
  set v := vertexNear N y
  have hv : IsNear v (latticeCoords N y) := isNear_nearestVertex _
  obtain ⟨o, ho⟩ : ∃ o, octantCube v o ∈ P := by
    by_contra! hnone
    exact h₀.ne' (sideValue_eq_zero hκ hκ₁ hnone)
  have he := hP.eventually_sideValue_eq_sectorValue hκ hκ₁ hv ho
  obtain ⟨w, hw⟩ := exists_fderiv_sectorValue_neg hN hκ (hP.acute v) (o := o)
    (by rwa [← he.eq_of_nhds]) (by rwa [← he.eq_of_nhds])
  intro h0
  rw [← he.fderiv_eq, h0] at hw
  exact lt_irrefl _ hw

end IsTwoSided

end FloerLinks.Lattice

end
