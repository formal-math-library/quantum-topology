/-
Möbius transformations and the reflection of the Riemann sphere.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.Hyperbolic.SphereAction
import Mathlib.Topology.Algebra.Field
import Mathlib.Analysis.Complex.HalfPlane

/-!
# Maps of the Riemann sphere

Möbius transformations are continuous on the sphere and the matrix is determined up to sign by the
transformation; the complex conjugation extends to the reflection of the sphere in the line.

## Main definitions

* `Kleinian.Uniformisation.conjSphere`: the reflection.
* `Kleinian.Uniformisation.upperSphere`, `Kleinian.Uniformisation.lowerSphere`: the two open halves.

## Main results

* `Kleinian.Uniformisation.continuous_moebiusAtInfinity`: continuity.
* `Kleinian.Uniformisation.mk_eq_mk_of_moebiusAtInfinity_eq`: faithfulness.
* `Kleinian.Uniformisation.dense_upperSphere_union_lowerSphere`: the halves are dense.
-/

open OnePoint Set Filter Topology Hyperbolic Complex
open scoped MatrixGroups

noncomputable section

namespace Kleinian.Uniformisation

/-- The Möbius transformation of a matrix at a finite point off the pole. -/
theorem moebiusAtInfinity_coe_div {g : SL(2, ℂ)} {z : ℂ} (h : g 1 0 * z + g 1 1 ≠ 0) :
    moebiusAtInfinity g z =
      (((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) : ℂ) : OnePoint ℂ) := by
  rw [moebiusAtInfinity, OnePoint.smul_some_eq_ite]
  simp [Matrix.SpecialLinearGroup.toGL, h]

/-- The Möbius transformation of a matrix at the pole. -/
theorem moebiusAtInfinity_coe_pole {g : SL(2, ℂ)} {z : ℂ} (h : g 1 0 * z + g 1 1 = 0) :
    moebiusAtInfinity g z = ∞ := by
  rw [moebiusAtInfinity, OnePoint.smul_some_eq_ite]
  simp [Matrix.SpecialLinearGroup.toGL, h]

/-- The Möbius transformation of a matrix at infinity. -/
theorem moebiusAtInfinity_infty (g : SL(2, ℂ)) :
    moebiusAtInfinity g ∞ =
      if g 1 0 = 0 then ∞ else ((g 0 0 / g 1 0 : ℂ) : OnePoint ℂ) := by
  rw [moebiusAtInfinity, OnePoint.smul_infty_eq_ite]
  by_cases h : g 1 0 = 0 <;> simp [Matrix.SpecialLinearGroup.toGL, h]

/-- **Möbius transformations are continuous on the sphere.** -/
theorem continuous_moebiusAtInfinity (g : SL(2, ℂ)) : Continuous (moebiusAtInfinity g) :=
  OnePoint.continuous_gl_smul _

/-- The homeomorphism of the sphere of a matrix. -/
def moebiusHomeomorph (g : SL(2, ℂ)) : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := moebiusAtInfinity g
  invFun := moebiusAtInfinity g⁻¹
  left_inv := moebiusAtInfinity_inv_apply g
  right_inv p := by simpa using moebiusAtInfinity_inv_apply g⁻¹ p
  continuous_toFun := continuous_moebiusAtInfinity g
  continuous_invFun := continuous_moebiusAtInfinity g⁻¹

@[simp] theorem moebiusHomeomorph_apply (g : SL(2, ℂ)) (p : OnePoint ℂ) :
    moebiusHomeomorph g p = moebiusAtInfinity g p :=
  rfl

/-- A matrix fixing every point of the sphere is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_moebiusAtInfinity {g : SL(2, ℂ)}
    (h : ∀ p, moebiusAtInfinity g p = p) : g = 1 ∨ g = -1 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.2
  have hc : g 1 0 = 0 := by
    by_contra hc
    simpa [moebiusAtInfinity_infty, hc] using h ∞
  have hd : g 1 1 ≠ 0 := fun e => by simp [hc, e] at hdet
  have h0 := h ((0 : ℂ) : OnePoint ℂ)
  have h1 := h ((1 : ℂ) : OnePoint ℂ)
  rw [moebiusAtInfinity_coe_div (by simpa [hc] using hd), OnePoint.coe_eq_coe] at h0 h1
  have hb : g 0 1 = 0 := by simpa [hc, hd] using h0
  have had : g 0 0 = g 1 1 := by simpa [hc, hb, div_eq_one_iff_eq hd] using h1
  rw [hc, hb, had, mul_zero, sub_zero, mul_self_eq_one_iff] at hdet
  rcases hdet with e | e
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc, hb, had, e]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc, hb, had, e]

/-- The transformation determines the element of the projective group. -/
theorem mk_eq_mk_of_moebiusAtInfinity_eq {g h : SL(2, ℂ)}
    (e : ∀ p, moebiusAtInfinity g p = moebiusAtInfinity h p) :
    (g : PSL(2, ℂ)) = (h : PSL(2, ℂ)) := by
  refine QuotientGroup.eq.2 ?_
  have : ∀ p, moebiusAtInfinity (g⁻¹ * h) p = p := fun p => by
    rw [moebiusAtInfinity_mul, ← e, moebiusAtInfinity_inv_apply]
  rw [Subgroup.mem_center_iff]
  intro x
  rcases eq_one_or_eq_neg_one_of_moebiusAtInfinity this with h1 | h1 <;> rw [h1] <;>
    simp [mul_neg, neg_mul]

/-- The reflection of the sphere in the line. -/
def conjSphere : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  Complex.conjCLE.toHomeomorph.onePointCongr

@[simp] theorem conjSphere_coe (z : ℂ) :
    conjSphere z = ((starRingEnd ℂ z : ℂ) : OnePoint ℂ) :=
  rfl

@[simp] theorem conjSphere_infty : conjSphere ∞ = ∞ :=
  rfl

theorem conjSphere_conjSphere (p : OnePoint ℂ) : conjSphere (conjSphere p) = p := by
  induction p using OnePoint.rec <;> simp

/-- The open upper half of the sphere. -/
def upperSphere : Set (OnePoint ℂ) :=
  (↑) '' {z : ℂ | 0 < z.im}

/-- The open lower half of the sphere. -/
def lowerSphere : Set (OnePoint ℂ) :=
  (↑) '' {z : ℂ | z.im < 0}

@[simp] theorem coe_mem_upperSphere {z : ℂ} : (z : OnePoint ℂ) ∈ upperSphere ↔ 0 < z.im := by
  simp [upperSphere]

@[simp] theorem coe_mem_lowerSphere {z : ℂ} : (z : OnePoint ℂ) ∈ lowerSphere ↔ z.im < 0 := by
  simp [lowerSphere]

@[simp] theorem infty_notMem_upperSphere : (∞ : OnePoint ℂ) ∉ upperSphere := by
  simp [upperSphere]

@[simp] theorem infty_notMem_lowerSphere : (∞ : OnePoint ℂ) ∉ lowerSphere := by
  simp [lowerSphere]

theorem isOpen_upperSphere : IsOpen upperSphere :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const continuous_im)

theorem isOpen_lowerSphere : IsOpen lowerSphere :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_im continuous_const)

theorem disjoint_upperSphere_lowerSphere : Disjoint upperSphere lowerSphere := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ h
  exact lt_asymm (show 0 < z.im from hz) (coe_mem_lowerSphere.1 h)

theorem mapsTo_conjSphere_upper : MapsTo conjSphere upperSphere lowerSphere := by
  rintro _ ⟨z, hz, rfl⟩
  simpa using hz

theorem mapsTo_conjSphere_lower : MapsTo conjSphere lowerSphere upperSphere := by
  rintro _ ⟨z, hz, rfl⟩
  simpa using hz

theorem conjSphere_eq_self {p : OnePoint ℂ} (hu : p ∉ upperSphere) (hl : p ∉ lowerSphere) :
    conjSphere p = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    simp only [coe_mem_upperSphere, coe_mem_lowerSphere, not_lt] at hu hl
    rw [conjSphere_coe, Complex.conj_eq_iff_im.2 (le_antisymm hu hl)]

/-- A point off the lower half is in the closure of the upper half. -/
theorem mem_closure_upperSphere {p : OnePoint ℂ} (hp : p ∉ lowerSphere) :
    p ∈ closure upperSphere := by
  induction p using OnePoint.rec with
  | coe z =>
    refine map_mem_closure OnePoint.continuous_coe ?_ (fun w hw => mem_image_of_mem _ hw)
    rw [Complex.closure_setOfPred_lt_im]
    simpa using hp
  | infty =>
    refine mem_closure_of_tendsto (f := fun t : ℝ => (((t : ℂ) * I : ℂ) : OnePoint ℂ))
      (b := atTop) ?_ ((eventually_gt_atTop 0).mono fun t ht => by simpa using ht)
    rw [OnePoint.nhds_infty_eq]
    refine (tendsto_map.comp ?_).mono_right le_sup_left
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_abs_atTop_atTop.congr fun t => by simp

theorem closure_upperSphere_subset : closure upperSphere ⊆ lowerSphereᶜ := by
  refine closure_minimal ?_ isOpen_lowerSphere.isClosed_compl
  exact fun p hu hl => disjoint_left.1 disjoint_upperSphere_lowerSphere hu hl

theorem frontier_lowerSphere_subset : frontier lowerSphere ⊆ closure upperSphere \ upperSphere :=
  fun p hp => by
    rw [isOpen_lowerSphere.frontier_eq] at hp
    refine ⟨mem_closure_upperSphere hp.2, fun hu => ?_⟩
    exact (disjoint_upperSphere_lowerSphere.closure_right isOpen_upperSphere).le_bot ⟨hu, hp.1⟩

/-- The two halves are dense. -/
theorem dense_upperSphere_union_lowerSphere : Dense (upperSphere ∪ lowerSphere) := fun p => by
  by_cases hp : p ∈ lowerSphere
  · exact subset_closure (Or.inr hp)
  · exact closure_mono subset_union_left (mem_closure_upperSphere hp)

/-- Matrices with real entries commute with the reflection. -/
theorem conjSphere_moebiusAtInfinity {g : SL(2, ℂ)}
    (hg : ∀ i j, starRingEnd ℂ (g i j) = g i j) (p : OnePoint ℂ) :
    conjSphere (moebiusAtInfinity g p) = moebiusAtInfinity g (conjSphere p) := by
  induction p using OnePoint.rec with
  | infty =>
    rw [conjSphere_infty, moebiusAtInfinity_infty]
    split <;> simp [hg]
  | coe z =>
    have e : g 1 0 * starRingEnd ℂ z + g 1 1 = starRingEnd ℂ (g 1 0 * z + g 1 1) := by
      simp [hg]
    by_cases h : g 1 0 * z + g 1 1 = 0
    · rw [moebiusAtInfinity_coe_pole h, conjSphere_coe, conjSphere_infty,
        moebiusAtInfinity_coe_pole (by rw [e, h, map_zero])]
    · rw [moebiusAtInfinity_coe_div h, conjSphere_coe, conjSphere_coe,
        moebiusAtInfinity_coe_div (by rw [e]; exact fun h' => h ((map_eq_zero _).1 h'))]
      simp [hg]

end Kleinian.Uniformisation
