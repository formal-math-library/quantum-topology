/-
Two points of Teichmüller space are joined by a smooth curve of markings.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Coordinates

/-!
# Smooth curves of markings

A lift to `SL(2, ℝ)` of a point of Teichmüller space is joined by a smooth curve of markings to any
other one, up to the signs of the matrices at the end: a segment in the global coordinates joins
the two points of Teichmüller space, a smooth path in `SL(2, ℝ)` corrects the conjugacy classes at
the two ends, and a sign character the lift at the first one.

## Main statements

* `LaszloTransport.exists_isSmoothPath`: `SL(2, ℝ)` is smoothly path connected.
* `LaszloTransport.exists_isSmoothMarkingCurve`: so is Teichmüller space.
-/

open FurtherTheory.Faithful.Marking FlatConnection QuantumRep.SUn
open scoped ContDiff MatrixGroups

noncomputable section

namespace LaszloTransport

/-! ### Smooth paths of matrices -/

/-- A path in `SL(2, ℝ)` with smooth entries. -/
def IsSmoothPath (P : ℝ → SL(2, ℝ)) : Prop :=
  ∀ i j, ContDiff ℝ ∞ fun t => (P t).1 i j

theorem isSmoothPath_const (A : SL(2, ℝ)) : IsSmoothPath fun _ => A :=
  fun _ _ => contDiff_const

theorem IsSmoothPath.mul {P Q : ℝ → SL(2, ℝ)} (hP : IsSmoothPath P) (hQ : IsSmoothPath Q) :
    IsSmoothPath fun t => P t * Q t := fun i j => by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hP i k).mul (hQ k j)

theorem IsSmoothPath.inv {P : ℝ → SL(2, ℝ)} (hP : IsSmoothPath P) :
    IsSmoothPath fun t => (P t)⁻¹ := fun i j => by
  simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  exacts [hP 1 1, (hP 0 1).neg, (hP 1 0).neg, hP 0 0]

/-- The upper unipotent matrix with the given corner. -/
def upper (x : ℝ) : SL(2, ℝ) := ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The lower unipotent matrix with the given corner. -/
def lower (x : ℝ) : SL(2, ℝ) := ⟨!![1, 0; x, 1], by simp [Matrix.det_fin_two]⟩

theorem coe_upper (x : ℝ) : (upper x : Matrix (Fin 2) (Fin 2) ℝ) = !![1, x; 0, 1] := rfl

theorem coe_lower (x : ℝ) : (lower x : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; x, 1] := rfl

theorem isSmoothPath_upper (x : ℝ) : IsSmoothPath fun t => upper (t * x) := fun i j => by
  fin_cases i <;> fin_cases j
  exacts [contDiff_const, contDiff_id.mul contDiff_const, contDiff_const, contDiff_const]

theorem isSmoothPath_lower (x : ℝ) : IsSmoothPath fun t => lower (t * x) := fun i j => by
  fin_cases i <;> fin_cases j
  exacts [contDiff_const, contDiff_const, contDiff_id.mul contDiff_const, contDiff_const]

theorem upper_zero : upper 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_upper]

theorem lower_mul_lower (x y : ℝ) : lower x * lower y = lower (x + y) := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_lower, Matrix.mul_fin_two]
  fin_cases i <;> fin_cases j <;> simp

theorem lower_zero : lower 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_lower]

/-- A matrix whose lower left entry is not zero is a product of three unipotent ones. -/
theorem upper_mul_lower_mul_upper (M : SL(2, ℝ)) (hM : M.1 1 0 ≠ 0) :
    upper ((M.1 0 0 - 1) / M.1 1 0) * lower (M.1 1 0) * upper ((M.1 1 1 - 1) / M.1 1 0) = M := by
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact M.2
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_upper, coe_lower, Matrix.mul_fin_two]
  fin_cases i <;> fin_cases j <;> simp
  · field_simp; ring
  · field_simp; linear_combination hdet
  · field_simp; ring

/-- Every element of `SL(2, ℝ)` is joined to `1` by a smooth path. -/
theorem exists_isSmoothPath_one (M : SL(2, ℝ)) : ∃ P, IsSmoothPath P ∧ P 0 = 1 ∧ P 1 = M := by
  have main : ∀ M : SL(2, ℝ), M.1 1 0 ≠ 0 → ∃ P, IsSmoothPath P ∧ P 0 = 1 ∧ P 1 = M := fun M hM =>
    ⟨_, ((isSmoothPath_upper ((M.1 0 0 - 1) / M.1 1 0)).mul (isSmoothPath_lower (M.1 1 0))).mul
      (isSmoothPath_upper ((M.1 1 1 - 1) / M.1 1 0)), by simp [upper_zero, lower_zero],
      by simpa using upper_mul_lower_mul_upper M hM⟩
  by_cases hM : M.1 1 0 = 0
  · have hd : (M * lower 1).1 1 0 ≠ 0 := fun h => by
      have h' := M.2
      simp only [Matrix.SpecialLinearGroup.coe_mul, coe_lower, Matrix.mul_apply, Fin.sum_univ_two,
        hM] at h
      rw [Matrix.det_fin_two, hM] at h'
      simp_all
    obtain ⟨P, hP, hP0, hP1⟩ := main _ hd
    refine ⟨_, hP.mul (isSmoothPath_lower (-1)), by simp [hP0, lower_zero], ?_⟩
    rw [hP1, one_mul, mul_assoc, lower_mul_lower, add_neg_cancel, lower_zero, mul_one]
  · exact main M hM

/-- Two elements of `SL(2, ℝ)` are joined by a smooth path. -/
theorem exists_isSmoothPath (A B : SL(2, ℝ)) : ∃ P, IsSmoothPath P ∧ P 0 = A ∧ P 1 = B := by
  obtain ⟨P, hP, hP0, hP1⟩ := exists_isSmoothPath_one (A⁻¹ * B)
  exact ⟨_, (isSmoothPath_const A).mul hP, by simp [hP0], by simp [hP1]⟩

/-! ### Markings -/

/-- If the homomorphisms `h` and `K₀` differ by central elements, so that `x ↦ h x * (K₀ x)⁻¹` is a
central character, this is the product of this character and `K`. -/
def centralTwist {G H : Type*} [Group G] [Group H] (h K₀ K : G →* H)
    (hz : ∀ x, h x * (K₀ x)⁻¹ ∈ Subgroup.center H) : G →* H :=
  MonoidHom.mk' (fun x => h x * (K₀ x)⁻¹ * K x) fun x x' => by
    have hc := Subgroup.mem_center_iff.1 (hz x') ((K₀ x)⁻¹ * K x)
    calc h (x * x') * (K₀ (x * x'))⁻¹ * K (x * x')
        = h x * (h x' * (K₀ x')⁻¹ * ((K₀ x)⁻¹ * K x)) * K x' := by
          simp only [map_mul, mul_inv_rev, mul_assoc]
      _ = h x * (K₀ x)⁻¹ * K x * (h x' * (K₀ x')⁻¹ * K x') := by
          rw [← hc]
          simp only [mul_assoc]

theorem centralTwist_apply {G H : Type*} [Group G] [Group H] {h K₀ K : G →* H}
    (hz : ∀ x, h x * (K₀ x)⁻¹ ∈ Subgroup.center H) (x : G) :
    centralTwist h K₀ K hz x = h x * (K₀ x)⁻¹ * K x :=
  rfl

/-- Two points of Teichmüller space are joined by a smooth curve of markings that starts at a given
lift of the first one and ends at a lift of the second one. -/
theorem exists_isSmoothMarkingCurve {g : ℕ} (hg : 2 ≤ g)
    {h h' : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    (hh' : IsTeichmullerPoint h') :
    ∃ c, IsSmoothMarkingCurve c ∧ c 0 = h ∧ projectiveHom (c 1) = projectiveHom h' := by
  obtain ⟨N, ⟨C⟩⟩ := FurtherTheory.Faithful.exists_teichmullerCoordinates hg
  obtain ⟨-, -, a, ha⟩ := C.same_lift_coord h hh
  obtain ⟨-, -, b, hb⟩ := C.same_lift_coord h' hh'
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective _ a
  obtain ⟨B, rfl⟩ := QuotientGroup.mk'_surjective _ b
  obtain ⟨P, hP, hP0, hP1⟩ := exists_isSmoothPath A B
  -- the segment in the coordinates, and the conjugated curve of markings
  let y (t : ℝ) : EuclideanSpace ℝ (Fin N) := C.coord h + t • (C.coord h' - C.coord h)
  have hy : ContDiff ℝ ∞ y := contDiff_const.add (contDiff_id.smul contDiff_const)
  let K (t : ℝ) : SurfaceGroupExtension g →* SL(2, ℝ) :=
    (MulAut.conj (P t)).toMonoidHom.comp (C.lift (y t))
  have hK : ∀ t x, K t x = P t * C.lift (y t) x * (P t)⁻¹ := fun _ _ => rfl
  have hproj : ∀ t x, projectiveHom (K t) x =
      QuotientGroup.mk' _ (P t) * projectiveHom (C.lift (y t)) x * (QuotientGroup.mk' _ (P t))⁻¹ :=
    fun t x => by simp only [projectiveHom, MonoidHom.comp_apply, hK, map_mul, map_inv]
  -- the sign character by which the curve differs from `h` at the start
  have hz₀ : ∀ x, projectiveHom h x * (projectiveHom (K 0) x)⁻¹ = 1 := fun x => by
    rw [ha, hproj, hP0, mul_inv_eq_one]
    simp [y]
  have hz : ∀ x, h x * (K 0 x)⁻¹ ∈ Subgroup.center SL(2, ℝ) := fun x =>
    (QuotientGroup.eq_one_iff _).1 (hz₀ x)
  have hprojc : ∀ t x, projectiveHom (centralTwist h (K 0) (K t) hz) x = projectiveHom (K t) x :=
    fun t x => by
      change projectiveHom h x * (projectiveHom (K 0) x)⁻¹ * projectiveHom (K t) x = _
      rw [hz₀, one_mul]
  refine ⟨fun t => centralTwist h (K 0) (K t) hz, ⟨fun t => ?_, fun x => ?_⟩, ?_, ?_⟩
  · exact isTeichmullerPoint_of_projective_conj (C.isTeichmullerPoint_lift (y t))
      (QuotientGroup.mk' _ (P t)) fun x => (hprojc t x).trans (hproj t x)
  · exact (isSmoothPath_const _).mul
      ((hP.mul fun i j => (C.contDiff_lift x i j).comp hy).mul hP.inv)
  · exact MonoidHom.ext fun x => by rw [centralTwist_apply, inv_mul_cancel_right]
  · refine MonoidHom.ext fun x => ?_
    rw [hprojc, hproj, hb, hP1]
    simp [y]

end LaszloTransport
