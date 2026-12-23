/-
Simplices of hyperbolic space as sections of cones of Hermitian matrices.
-/
import Canon.Lemmas.Hyperbolic.IdealCycleVolume
import Canon.Lemmas.Hyperbolic.PicardVolumeExact
import Canon.Lemmas.Hyperbolic.SiteCells.HalfSpace
import Canon.Lemmas.FurtherNotions.IdealDegree.SignedCones

/-!
# Sectors of hyperbolic space

A family of four Hermitian matrices spans a cone, whose section with the hyperboloid is a simplex of
hyperbolic space, with vertices at infinity where the matrices are singular. Planes have volume
zero, and the simplex of positive semidefinite matrices has finite volume, since the vertices
inside hyperbolic space are combinations of points at infinity.

## Main definitions and results

* `FurtherNotions.IdealDegree.sector`: the points of hyperbolic space in the cone of four matrices.
* `FurtherNotions.IdealDegree.sign_det_infinityVector`: the orientation of an ideal simplex is the side
  of the real line on which its shape lies.
* `FurtherNotions.IdealDegree.volume_sector_lt_top`
-/

noncomputable section

open Finset Module Hyperbolic Hyperbolic.SiteCells Complex ComplexConjugate MeasureTheory
open scoped OnePoint MatrixGroups

namespace FurtherNotions.IdealDegree

/-- The coordinates of a Hermitian matrix. -/
def spaceEquiv : Space ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![x.1, x.2.1, x.2.2.im, x.2.2.re]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  invFun y := (y 0, y 1, ⟨y 3, y 2⟩)
  left_inv x := by simp
  right_inv y := by ext i; fin_cases i <;> simp

/-- A basis of the space of Hermitian matrices. -/
def spaceFrame : Basis (Fin 4) ℝ Space := Basis.ofEquivFun spaceEquiv

/-- The null vector of a point at infinity. -/
def infinityVector (w : OnePoint ℂ) : Space :=
  (normSq (PreBloch.coord w).1, normSq (PreBloch.coord w).2,
    (PreBloch.coord w).1 * conj (PreBloch.coord w).2)

/-- Its matrix is the null matrix of the point. -/
theorem toMatrix_infinityVector (w : OnePoint ℂ) :
    toMatrix (infinityVector w) = idealPointMatrix w := by
  induction w using OnePoint.rec <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [toMatrix, infinityVector, PreBloch.coord, idealPointMatrix]

/-- The determinant of four null vectors. -/
theorem det_infinityVector (v : Fin 4 → OnePoint ℂ) :
    spaceFrame.det (infinityVector ∘ v) =
      (PreBloch.det (v 3) (v 0) * PreBloch.det (v 2) (v 1) *
        conj (PreBloch.det (v 3) (v 1) * PreBloch.det (v 2) (v 0))).im := by
  rw [Basis.det_apply, Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three, Fin.sum_univ_four, Matrix.submatrix_apply, Basis.toMatrix_apply,
    spaceFrame, Basis.ofEquivFun_repr_apply, spaceEquiv, Function.comp_apply, infinityVector,
    PreBloch.det]
  simp [Fin.succAbove, normSq_apply]
  ring

/-- **The orientation of an ideal simplex** is the side of the real line on which its shape lies. -/
theorem sign_det_infinityVector (v : Fin 4 → OnePoint ℂ) (hv : Function.Injective v) :
    SignType.sign (spaceFrame.det (infinityVector ∘ v)) =
      SignType.sign (PreBloch.shape v hv).1.im := by
  have h : PreBloch.det (v 3) (v 1) * PreBloch.det (v 2) (v 0) ≠ 0 := by
    refine mul_ne_zero ?_ ?_ <;>
      exact fun h => hv.ne (by decide) ((PreBloch.det_eq_zero_iff _ _).1 h)
  set d := PreBloch.det (v 3) (v 1) * PreBloch.det (v 2) (v 0)
  have e : PreBloch.det (v 3) (v 0) * PreBloch.det (v 2) (v 1) * conj d =
      (normSq d : ℝ) * (PreBloch.shape v hv).1 := by
    show _ = (normSq d : ℂ) * (PreBloch.det (v 3) (v 0) * PreBloch.det (v 2) (v 1) / d)
    rw [← mul_conj]
    field_simp
  rw [det_infinityVector, e, im_ofReal_mul, sign_mul, sign_pos (normSq_pos.2 h), one_mul]

/-- A null vector is positive semidefinite and not zero. -/
theorem infinityVector_mem_causal (w : OnePoint ℂ) :
    infinityVector w ∈ causal ∧ infinityVector w ≠ 0 := by
  induction w using OnePoint.rec <;>
    simp [causal, infinityVector, PreBloch.coord, quad, normSq_nonneg]

/-- The points of hyperbolic space in the cone of four Hermitian matrices. -/
def sector (x : Fin 4 → Space) : Set UpperHalfSpace := ofPoint ⁻¹' coneSpan x

/-- An ideal simplex is the sector of the null vectors of its vertices. -/
theorem idealSimplex_eq_sector (v : Fin 4 → OnePoint ℂ) :
    idealSimplex v = sector (infinityVector ∘ v) := by
  ext p
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [← (Function.LeftInverse.injective ofMatrix_toMatrix).eq_iff, toMatrix_ofPoint, map_sum]
  simp only [map_smul, Function.comp_apply, toMatrix_infinityVector]

/-- An affine line of the plane has area zero. -/
theorem volume_setOf_add_eq_zero {m : ℂ →ₗ[ℝ] ℝ} {b : ℝ} (h : m ≠ 0 ∨ b ≠ 0) :
    volume {z : ℂ | b + m z = 0} = 0 := by
  by_cases hm : m = 0
  · have : {z : ℂ | b + m z = 0} = ∅ := by
      ext z
      simpa [hm] using h.resolve_left (not_not.2 hm)
    rw [this, measure_empty]
  · obtain ⟨w, hw⟩ : ∃ w, m w ≠ 0 := by
      by_contra! h
      exact hm (LinearMap.ext h)
    have hker : volume (LinearMap.ker m : Set ℂ) = 0 :=
      Measure.addHaar_submodule volume _ fun h =>
        hw (LinearMap.congr_fun (LinearMap.ker_eq_top.1 h) w)
    rw [← measure_preimage_add_right volume ((b / m w) • w)] at hker
    refine measure_mono_null (fun z hz => ?_) hker
    have hz' : b + m z = 0 := hz
    show m (z + (b / m w) • w) = 0
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw, add_comm, hz']

/-- **A plane of hyperbolic space has volume zero.** -/
theorem volume_setOf_apply_ofPoint_eq_zero {ℓ : Space →ₗ[ℝ] ℝ} (hℓ : ℓ ≠ 0) :
    volume {p : UpperHalfSpace | ℓ (ofPoint p) = 0} = 0 := by
  set a := ℓ (1, 0, 0)
  set b := ℓ (0, 1, 0)
  set m : ℂ →ₗ[ℝ] ℝ := ℓ ∘ₗ LinearMap.inr ℝ ℝ (ℝ × ℂ) ∘ₗ LinearMap.inr ℝ ℝ ℂ
  have hℓ' : ∀ x : Space, ℓ x = x.1 * a + x.2.1 * b + m x.2.2 := fun x => by
    have : x = x.1 • ((1, 0, 0) : Space) + x.2.1 • ((0, 1, 0) : Space) + (0, 0, x.2.2) := by
      ext <;> simp
    conv_lhs => rw [this, map_add, map_add, map_smul, map_smul]
    rfl
  have hp : ∀ p : UpperHalfSpace, ℓ (ofPoint p) = 0 ↔
      (normSq p.z + p.t ^ 2) * a + b + m p.z = 0 := fun p => by
    have ht := p.t_pos.ne'
    have hm : m (p.z / p.t) = m p.z / p.t := by
      rw [show p.z / (p.t : ℂ) = p.t⁻¹ • p.z by rw [real_smul, ofReal_inv, div_eq_inv_mul],
        map_smul, smul_eq_mul, div_eq_inv_mul]
    rw [hℓ']
    simp only [ofPoint, hm]
    constructor <;> intro h
    · field_simp at h
      linarith
    · field_simp
      linarith
  by_cases ha : a = 0
  · refine measure_mono_null (fun p h => ?_) (UpperHalfSpace.volume_setOf_z_mem_eq_zero
      (volume_setOf_add_eq_zero (m := m) (b := b) ?_))
    · have := (hp p).1 h
      simpa [ha] using this
    · by_contra! h
      refine hℓ (LinearMap.ext fun x => ?_)
      rw [hℓ', ha, h.1, h.2]
      simp
  · refine measure_mono_null (fun p h => ?_) (Picard.volume_setOf_t_eq
      (f := fun z => √(-(b + m z) / a - normSq z)) ?_)
    · have h' := (hp p).1 h
      show p.t = √(-(b + m p.z) / a - normSq p.z)
      rw [show -(b + m p.z) / a - normSq p.z = p.t ^ 2 by field_simp; linarith,
        Real.sqrt_sq p.t_pos.le]
    · have hm : Continuous m := LinearMap.continuous_of_finiteDimensional m
      exact (((continuous_const.add hm).neg.div_const a).sub continuous_normSq).sqrt.measurable

/-- The points whose vector lies in a proper subspace have volume zero. -/
theorem volume_preimage_ofPoint_eq_zero {W : Submodule ℝ Space} (hW : W ≠ ⊤) :
    volume (ofPoint ⁻¹' (W : Set Space)) = 0 := by
  obtain ⟨ℓ, hℓ, hle⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hW)
  exact measure_mono_null (fun p hp => hle hp) (volume_setOf_apply_ofPoint_eq_zero hℓ)

/-- The cone of a family lies in its span. -/
theorem coneSpan_subset_span {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] (v : ι → E) :
    coneSpan v ⊆ Submodule.span ℝ (Set.range v) := by
  rintro _ ⟨c, -, rfl⟩
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The sector of dependent matrices has volume zero. -/
theorem volume_sector_eq_zero {x : Fin 4 → Space} (hx : spaceFrame.det x = 0) :
    volume (sector x) = 0 := by
  refine measure_mono_null (Set.preimage_mono (coneSpan_subset_span x))
    (volume_preimage_ofPoint_eq_zero fun h => ?_)
  have hli : LinearIndependent ℝ x := linearIndependent_of_top_le_span_of_card_eq_finrank h.ge
    (by rw [finrank_eq_card_basis spaceFrame])
  exact (((Basis.is_basis_iff_det spaceFrame).1 ⟨hli, h⟩).ne_zero) hx

/-- The ideal simplex of four points at infinity has finite volume. -/
theorem volume_sector_infinityVector_lt_top (v : Fin 4 → OnePoint ℂ) :
    volume (sector (infinityVector ∘ v)) < ⊤ := by
  by_cases hv : Function.Injective v
  · rw [← idealSimplex_eq_sector, volume_idealSimplex v hv]
    exact ENNReal.ofReal_lt_top
  · refine (volume_sector_eq_zero ?_).trans_lt ENNReal.zero_lt_top
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hv
    exact AlternatingMap.map_eq_zero_of_eq _ _ (by simp [hij]) hne

/-- A positive semidefinite matrix is a combination of the null vectors of `∞` and of one other
point at infinity. -/
theorem exists_eq_add_infinityVector {x : Space} (hx : x ∈ causal) :
    ∃ (w : OnePoint ℂ) (a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧
      x = a • infinityVector ∞ + b • infinityVector w := by
  obtain ⟨h1, h2, h3⟩ := hx
  rcases h2.eq_or_lt with h | h
  · have hw : x.2.2 = 0 := by
      rw [quad, ← h, mul_zero, zero_sub, neg_nonneg] at h3
      exact normSq_eq_zero.1 (le_antisymm h3 (normSq_nonneg _))
    refine ⟨∞, x.1, 0, h1, le_rfl, ?_⟩
    ext <;> simp [infinityVector, PreBloch.coord, ← h, hw]
  · refine ⟨((x.2.2 / x.2.1 : ℂ) : OnePoint ℂ), quad x / x.2.1, x.2.1, div_nonneg h3 h.le, h.le, ?_⟩
    have hb : (x.2.1 : ℂ) ≠ 0 := ofReal_ne_zero.2 h.ne'
    have e1 : x.1 = quad x / x.2.1 + x.2.1 * normSq (x.2.2 / x.2.1) := by
      rw [normSq_div, normSq_ofReal, quad]
      field_simp
      ring
    have e2 : x.2.2 = x.2.1 • (x.2.2 / x.2.1) := by
      rw [real_smul, mul_div_cancel₀ _ hb]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simpa [infinityVector, PreBloch.coord] using e1
    · simp [infinityVector, PreBloch.coord]
    · simpa [infinityVector, PreBloch.coord] using e2

/-- **The sector of positive semidefinite matrices has finite volume.** -/
theorem volume_sector_lt_top {x : Fin 4 → Space} (hx : ∀ i, x i ∈ causal) :
    volume (sector x) < ⊤ := by
  choose w a b ha hb hab using fun i => exists_eq_add_infinityVector (hx i)
  have hsub : sector x ⊆ ⋃ i : Fin 5,
      sector (infinityVector ∘ ((Fin.cons ∞ w : Fin 5 → OnePoint ℂ) ∘ i.succAbove)) := by
    rintro p ⟨c, hc, hp⟩
    have hp' : ofPoint p ∈ coneSpan (infinityVector ∘ (Fin.cons ∞ w : Fin 5 → OnePoint ℂ)) := by
      refine ⟨Fin.cons (∑ i, c i * a i) fun i => c i * b i, fun j => ?_, ?_⟩
      · refine Fin.cases ?_ (fun i => mul_nonneg (hc i) (hb i)) j
        show 0 ≤ ∑ i, c i * a i
        exact sum_nonneg fun i _ => mul_nonneg (hc i) (ha i)
      · conv_rhs => rw [Fin.sum_univ_succ]
        simp only [hp, Function.comp_apply, Fin.cons_zero, Fin.cons_succ, sum_smul, mul_smul,
          ← sum_add_distrib, ← smul_add, ← hab]
    obtain ⟨i, hi⟩ := exists_mem_coneSpan_succAbove
      (by rw [finrank_eq_card_basis spaceFrame, Fintype.card_fin]; norm_num) hp'
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  exact (measure_mono hsub).trans_lt ((measure_iUnion_le _).trans_lt (by
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.2 fun i _ => volume_sector_infinityVector_lt_top _))

end FurtherNotions.IdealDegree

end
