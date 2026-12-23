/-
The special unitary groups are simply connected.
-/
import Canon.Lemmas.FundamentalGroup.OpenCover
import Canon.Lemmas.FundamentalGroup.Product
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The special unitary groups are simply connected

By induction on the size.  The first column maps `SU(n + 1)` onto the unit sphere of `ℂ ^ (n + 1)`.
Away from the vector `-e₀` it has a continuous section, made of the unitary matrix
`-1 + u u* / (1 + conj v₀)`, `u = v + e₀`, with the second column rescaled.  So the matrices with
`g₀₀ ≠ -1` form a product of a punctured sphere and `SU(n)`, the same holds of those with
`g₀₀ ≠ 1`, and the two open sets meet in a path connected set.

## Main results

* `Gauge.simplyConnectedSpace_specialUnitaryGroup`: `SU(n)` is simply connected.
-/

open scoped Matrix.Norms.L2Operator ComplexConjugate ContinuousMap
open Matrix Set

noncomputable section

namespace Gauge

namespace SpecialUnitaryColumn

variable {n : ℕ}

/-- The first coordinate vector of `ℂ ^ (n + 1)`. -/
def pole (n : ℕ) : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single 0 1

/-- The first column of a matrix of size `n + 1`. -/
def column (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 fun i => g i 0

/-- The unit sphere of `ℂ ^ (n + 1)` without the vector `-e₀`. -/
def domain (n : ℕ) : Set (EuclideanSpace ℂ (Fin (n + 1))) := {v | ‖v‖ = 1 ∧ v ≠ -pole n}

theorem norm_pole (n : ℕ) : ‖pole n‖ = 1 := by simp [pole]

theorem norm_eq_one_iff {v : EuclideanSpace ℂ (Fin (n + 1))} :
    ‖v‖ = 1 ↔ ∑ i, conj (v i) * v i = 1 := by
  have h : ∑ i, conj (v i) * v i = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [h, Complex.ofReal_eq_one, pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero]

/-- A unit vector whose first coordinate is a unit real number is a multiple of the pole. -/
theorem eq_smul_pole {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : ‖v‖ = 1) {c : ℂ} (hc : ‖c‖ = 1)
    (h0 : v 0 = c) : v = c • pole n := by
  have h : ∑ i : Fin n, ‖v i.succ‖ ^ 2 = 0 := by
    have h1 := EuclideanSpace.norm_sq_eq v
    rw [Fin.sum_univ_succ, hv, h0, hc] at h1
    linarith
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [pole, h0]
  · have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).1 h j
      (Finset.mem_univ j)
    simp [pole, norm_eq_zero.1 (sq_eq_zero_iff.1 hj)]

theorem apply_zero_ne_neg_one {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ∈ domain n) :
    v 0 ≠ -1 := fun h => hv.2 <| by
  simpa using eq_smul_pole hv.1 (c := -1) (by simp) h

theorem norm_column {g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hg : g ∈ unitaryGroup (Fin (n + 1)) ℂ) : ‖column g‖ = 1 := by
  rw [norm_eq_one_iff]
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.1 hg) 0) 0
  simpa [Matrix.mul_apply, column] using h

/-- The unitary matrix with first column `v`: `-1 + u u* / (1 + conj v₀)` with `u = v + e₀`. -/
def reflection (v : EuclideanSpace ℂ (Fin (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  -1 + (1 + conj (v 0))⁻¹ •
    vecMulVec (fun i => v i + pole n i) (fun i => conj (v i + pole n i))

theorem reflection_apply (v : EuclideanSpace ℂ (Fin (n + 1))) (i j : Fin (n + 1)) :
    reflection v i j = -(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j +
      (1 + conj (v 0))⁻¹ * ((v i + pole n i) * conj (v j + pole n j)) := by
  simp [reflection, vecMulVec_apply]

theorem one_add_conj_ne_zero {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ∈ domain n) :
    1 + conj (v 0) ≠ 0 := fun h => apply_zero_ne_neg_one hv <| by
  have := congrArg conj (eq_neg_of_add_eq_zero_right h)
  simpa using this

theorem column_reflection {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ∈ domain n) :
    column (reflection v) = v := by
  ext i
  have h0 := one_add_conj_ne_zero hv
  simp only [column, reflection_apply, pole, map_add]
  refine Fin.cases ?_ (fun j => ?_) i <;>
  · simp
    field_simp
    ring

theorem reflection_mem {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ∈ domain n) :
    reflection v ∈ unitaryGroup (Fin (n + 1)) ℂ := by
  have h0 := one_add_conj_ne_zero hv
  have h0' : 1 + v 0 ≠ 0 := fun h => apply_zero_ne_neg_one hv (eq_neg_of_add_eq_zero_right h)
  set u : Fin (n + 1) → ℂ := fun i => v i + pole n i with hu
  have huu : star u ⬝ᵥ u = (1 + conj (v 0)) + (1 + v 0) := by
    have h1 := norm_eq_one_iff.1 hv.1
    rw [Fin.sum_univ_succ] at h1
    simp only [dotProduct, hu, pole, Pi.star_apply, RCLike.star_def, Fin.sum_univ_succ, map_add]
    simp
    linear_combination h1
  rw [mem_unitaryGroup_iff']
  have hR : reflection v = -1 + (1 + conj (v 0))⁻¹ • vecMulVec u (star u) := rfl
  rw [hR, star_eq_conjTranspose, conjTranspose_add, conjTranspose_neg, conjTranspose_one,
    conjTranspose_smul, conjTranspose_vecMulVec, star_star]
  simp only [add_mul, mul_add, neg_mul, mul_neg, one_mul, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, vecMulVec_mul_vecMulVec, huu, smul_smul, vecMulVec_smul]
  rw [star_inv₀, star_add, star_one, RCLike.star_def, Complex.conj_conj]
  match_scalars
  · simp
  · field_simp
    ring

/-- The diagonal matrix that corrects the determinant of the reflection. -/
def correction (v : EuclideanSpace ℂ (Fin (n + 2))) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
  diagonal fun i => if i = 1 then conj (reflection v).det else 1

theorem correction_mem {v : EuclideanSpace ℂ (Fin (n + 2))} (hv : v ∈ domain (n + 1)) :
    correction v ∈ unitaryGroup (Fin (n + 2)) ℂ := by
  have h := det_of_mem_unitary (reflection_mem hv)
  rw [mem_unitaryGroup_iff', correction, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rcases eq_or_ne i 1 with rfl | hi
  · simpa [mul_comm] using (Unitary.mem_iff.1 h).1
  · simp [hi]

/-- The section of the first column away from `-e₀`. -/
def lift (v : domain (n + 1)) : specialUnitaryGroup (Fin (n + 2)) ℂ :=
  ⟨reflection v.1 * correction v.1, by
    refine mem_specialUnitaryGroup_iff.2 ⟨mul_mem (reflection_mem v.2) (correction_mem v.2), ?_⟩
    rw [det_mul, correction, det_diagonal, Finset.prod_ite_eq' Finset.univ (1 : Fin (n + 2))]
    simpa using (Unitary.mem_iff.1 (det_of_mem_unitary (reflection_mem v.2))).2⟩

theorem column_lift (v : domain (n + 1)) : column (lift v).1 = v.1 := by
  conv_rhs => rw [← column_reflection v.2]
  ext i
  simp [column, lift, correction, mul_diagonal]

theorem continuous_lift : Continuous (lift (n := n)) := by
  have hr : Continuous fun v : domain (n + 1) => reflection v.1 := by
    refine continuous_matrix fun i j => ?_
    simp only [reflection_apply]
    refine continuous_const.add (Continuous.mul (Continuous.inv₀ ?_ fun v =>
      one_add_conj_ne_zero v.2) ?_) <;> fun_prop
  refine Continuous.subtype_mk (hr.matrix_mul ?_) _
  refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
  split_ifs
  · exact Complex.continuous_conj.comp hr.matrix_det
  · exact continuous_const

/-- A matrix of size `n` as a block of a matrix of size `n + 1`, with `1` in the corner. -/
def extend (h : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun i => Fin.cons 0 (h i))

@[simp] theorem extend_zero_zero (h : Matrix (Fin n) (Fin n) ℂ) : extend h 0 0 = 1 := rfl

@[simp] theorem extend_zero_succ (h : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    extend h 0 j.succ = 0 := by simp [extend]

@[simp] theorem extend_succ_zero (h : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    extend h i.succ 0 = 0 := by simp [extend]

@[simp] theorem extend_succ_succ (h : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    extend h i.succ j.succ = h i j := by simp [extend]

theorem extend_mem {h : Matrix (Fin n) (Fin n) ℂ} (hh : h ∈ specialUnitaryGroup (Fin n) ℂ) :
    extend h ∈ specialUnitaryGroup (Fin (n + 1)) ℂ := by
  obtain ⟨hu, hdet⟩ := mem_specialUnitaryGroup_iff.1 hh
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
  · ext a b
    refine Fin.cases ?_ (fun i => ?_) a
    · refine Fin.cases ?_ (fun j => ?_) b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm]
    · refine Fin.cases ?_ (fun j => ?_) b <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun
        (mem_unitaryGroup_iff.1 hu) i) j
  · rw [det_succ_row_zero, Fin.sum_univ_succ]
    have : (extend h).submatrix Fin.succ Fin.succ = h := by ext; simp
    simp [this, hdet]

theorem continuous_extend : Continuous (extend (n := n)) := by
  refine continuous_matrix fun i j => ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp <;> fun_prop

/-- A special unitary matrix that fixes the pole is a block matrix. -/
theorem eq_extend {g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hg : g ∈ specialUnitaryGroup (Fin (n + 1)) ℂ) (h : column g = pole n) :
    g.submatrix Fin.succ Fin.succ ∈ specialUnitaryGroup (Fin n) ℂ ∧
      g = extend (g.submatrix Fin.succ Fin.succ) := by
  obtain ⟨hu, hdet⟩ := mem_specialUnitaryGroup_iff.1 hg
  have hcol : ∀ i, g i 0 = pole n i := fun i => congrArg (fun v => v i) h
  have hrow : ∀ j, conj (g 0 j) = pole n j := by
    intro j
    have h1 : (star g * g) j 0 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) j 0 := by
      rw [mem_unitaryGroup_iff'.1 hu]
    simpa [Matrix.mul_apply, hcol, pole, Matrix.one_apply, Pi.single_apply] using h1
  have heq : g = extend (g.submatrix Fin.succ Fin.succ) := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [hcol, pole]
    · have := hrow j.succ
      simp [pole] at this
      simp [this]
    · simp [hcol, pole]
    · simp
  refine ⟨mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩, heq⟩
  · ext i j
    have h1 := congrFun (congrFun (mem_unitaryGroup_iff.1 hu) i.succ) j.succ
    rw [heq] at h1
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using h1
  · rw [heq, det_succ_row_zero, Fin.sum_univ_succ] at hdet
    have : (extend (g.submatrix Fin.succ Fin.succ)).submatrix Fin.succ Fin.succ =
        g.submatrix Fin.succ Fin.succ := by ext; simp
    simpa [this] using hdet

/-- The matrices of `SU(n + 2)` whose first column is not `-e₀`. -/
def chart (n : ℕ) : Set (specialUnitaryGroup (Fin (n + 2)) ℂ) := {g | g.1 0 0 ≠ -1}

theorem column_mul (g h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hh : column h = pole n) :
    column (g * h) = column g := by
  have hc : ∀ i, h i 0 = pole n i := fun i => congrArg (fun v => v i) hh
  ext i
  simp [column, Matrix.mul_apply, hc, pole]

theorem column_extend (h : Matrix (Fin n) (Fin n) ℂ) : column (extend h) = pole n := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [column, pole]

theorem column_mem_domain {g : specialUnitaryGroup (Fin (n + 2)) ℂ} (hg : g ∈ chart n) :
    column g.1 ∈ domain (n + 1) := by
  refine ⟨norm_column (mem_specialUnitaryGroup_iff.1 g.2).1, fun h => hg ?_⟩
  simpa [column, pole] using congrArg (fun v => v 0) h

/-- The product coordinates on the chart. -/
def glue (p : domain (n + 1) × specialUnitaryGroup (Fin (n + 1)) ℂ) : chart n :=
  ⟨lift p.1 * ⟨extend p.2.1, extend_mem p.2.2⟩, by
    have h := congrArg (fun v => v 0)
      ((column_mul (lift p.1).1 _ (column_extend p.2.1)).trans (column_lift p.1))
    exact fun h' => apply_zero_ne_neg_one p.1.2 (h.symm.trans h')⟩

theorem continuous_glue : Continuous (glue (n := n)) := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.mul (continuous_lift.comp continuous_fst) ?_
  exact Continuous.subtype_mk (continuous_extend.comp (continuous_subtype_val.comp continuous_snd)) _

theorem column_unglue (g : chart n) :
    column (star (lift ⟨column g.1.1, column_mem_domain g.2⟩).1 * g.1.1) = pole (n + 1) := by
  set k := lift ⟨column g.1.1, column_mem_domain g.2⟩ with hk
  have hc : ∀ i, k.1 i 0 = g.1.1 i 0 := fun i => congrArg (fun v => v i) (column_lift _)
  ext i
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 k.2).1) i) 0
  simpa [column, Matrix.mul_apply, hc, pole, Matrix.one_apply, Pi.single_apply] using h

/-- The inverse of the product coordinates. -/
def unglue (g : chart n) : domain (n + 1) × specialUnitaryGroup (Fin (n + 1)) ℂ :=
  (⟨column g.1.1, column_mem_domain g.2⟩,
    ⟨(star (lift ⟨column g.1.1, column_mem_domain g.2⟩).1 * g.1.1).submatrix Fin.succ Fin.succ,
      (eq_extend (star (lift ⟨column g.1.1, column_mem_domain g.2⟩) * g.1).2
        (column_unglue g)).1⟩)

theorem continuous_column :
    Continuous fun g : chart n => column g.1.1 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (continuous_subtype_val.comp continuous_subtype_val).matrix_elem i 0)

theorem continuous_unglue : Continuous (unglue (n := n)) := by
  have hl : Continuous fun g : chart n => lift ⟨column g.1.1, column_mem_domain g.2⟩ :=
    continuous_lift.comp (continuous_column.subtype_mk _)
  refine (continuous_column.subtype_mk _).prodMk (Continuous.subtype_mk ?_ _)
  exact ((continuous_subtype_val.comp hl).matrix_conjTranspose.matrix_mul
    (continuous_subtype_val.comp continuous_subtype_val)).matrix_submatrix _ _

/-- The chart is the product of the punctured sphere and the smaller group. -/
def chartHomeomorph (n : ℕ) :
    domain (n + 1) × specialUnitaryGroup (Fin (n + 1)) ℂ ≃ₜ chart n where
  toFun := glue
  invFun := unglue
  left_inv p := by
    have hcol : column (glue p).1.1 = p.1.1 :=
      (column_mul _ _ (column_extend p.2.1)).trans (column_lift p.1)
    have h1 : (unglue (glue p)).1 = p.1 := Subtype.ext hcol
    refine Prod.ext h1 (Subtype.ext ?_)
    change (star (lift (unglue (glue p)).1).1 * (glue p).1.1).submatrix Fin.succ Fin.succ = p.2.1
    rw [h1]
    change (star (lift p.1).1 * ((lift p.1).1 * extend p.2.1)).submatrix Fin.succ Fin.succ = p.2.1
    rw [← mul_assoc, mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (lift p.1).2).1,
      one_mul]
    ext i j
    simp
  right_inv g := by
    refine Subtype.ext (Subtype.ext ?_)
    change (lift (unglue g).1).1 * extend (unglue g).2.1 = g.1.1
    have h := (eq_extend (star (lift (unglue g).1) * g.1).2 (column_unglue g)).2
    refine (congrArg ((lift (unglue g).1).1 * ·) h.symm).trans ?_
    change (lift (unglue g).1).1 * (star (lift (unglue g).1).1 * g.1.1) = g.1.1
    rw [← mul_assoc, mem_unitaryGroup_iff.1
      (mem_specialUnitaryGroup_iff.1 (lift (unglue g).1).2).1, one_mul]
  continuous_toFun := continuous_glue
  continuous_invFun := continuous_unglue

/-- The space without the closed ray through `-e₀`. -/
def raylessSpace (n : ℕ) : Set (EuclideanSpace ℂ (Fin (n + 1))) :=
  {x | ∀ r : ℝ, 0 ≤ r → x ≠ -(r • pole n)}

theorem pole_ne_zero (n : ℕ) : pole n ≠ 0 := fun h => by simpa [h] using norm_pole n

theorem starConvex_raylessSpace (n : ℕ) : StarConvex ℝ (pole n) (raylessSpace n) := by
  intro x hx a b ha hb hab r hr h
  rcases hb.eq_or_lt with rfl | hb'
  · have h1 : (a + r) • pole n = 0 := by
      rw [zero_smul, add_zero] at h
      rw [add_smul, h, neg_add_cancel]
    rcases smul_eq_zero.1 h1 with h2 | h2
    · linarith
    · exact pole_ne_zero n h2
  · refine hx ((r + a) / b) (by positivity) ?_
    have h1 : b • x = -((r + a) • pole n) := by
      rw [add_smul, eq_sub_of_add_eq' h]
      abel
    calc x = b⁻¹ • (b • x) := by rw [smul_smul, inv_mul_cancel₀ hb'.ne', one_smul]
      _ = _ := by rw [h1, smul_neg, smul_smul, inv_mul_eq_div]

theorem ne_zero_of_mem_raylessSpace {x : EuclideanSpace ℂ (Fin (n + 1))}
    (hx : x ∈ raylessSpace n) : x ≠ 0 := by
  simpa using hx 0 le_rfl

theorem norm_normalize {x : EuclideanSpace ℂ (Fin (n + 1))} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

theorem eq_norm_smul {x y : EuclideanSpace ℂ (Fin (n + 1))} (hx : x ≠ 0) (h : ‖x‖⁻¹ • x = y) :
    x = ‖x‖ • y := by
  rw [← h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

theorem contractibleSpace_domain (n : ℕ) : ContractibleSpace (domain n) := by
  have hO : ContractibleSpace (raylessSpace n) := by
    refine (starConvex_raylessSpace n).contractibleSpace ⟨pole n, fun r hr h => ?_⟩
    have h1 : (1 + r) • pole n = 0 := by
      rw [add_smul, one_smul]
      nth_rewrite 1 [h]
      rw [neg_add_cancel]
    rcases smul_eq_zero.1 h1 with h2 | h2
    · linarith
    · exact pole_ne_zero n h2
  let i : C(domain n, raylessSpace n) := ⟨fun v => ⟨v.1, fun r hr h => by
    have h1 : r = 1 := by
      have := congrArg norm h
      rwa [v.2.1, norm_neg, norm_smul, norm_pole, mul_one, Real.norm_of_nonneg hr,
        eq_comm] at this
    exact v.2.2 (by rw [h, h1, one_smul])⟩, by fun_prop⟩
  let r : C(raylessSpace n, domain n) :=
    ⟨fun x => ⟨‖x.1‖⁻¹ • x.1, norm_normalize (ne_zero_of_mem_raylessSpace x.2), fun h => x.2
      ‖x.1‖ (norm_nonneg _) ((eq_norm_smul (ne_zero_of_mem_raylessSpace x.2) h).trans
        (smul_neg _ _))⟩, by
      refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ (by fun_prop) fun x =>
        norm_ne_zero_iff.2 (ne_zero_of_mem_raylessSpace x.2)) continuous_subtype_val) _⟩
  have hri : r.comp i = ContinuousMap.id (domain n) := by
    ext v : 2
    simp [r, i, v.2.1]
  have := hO
  rw [contractible_iff_id_nullhomotopic, ← hri]
  have h := ((id_nullhomotopic (raylessSpace n)).comp_left i).comp_right r
  simpa using h

/-- The unit sphere without the two poles is path connected. -/
theorem isPathConnected_bipolar (n : ℕ) :
    IsPathConnected {v : EuclideanSpace ℂ (Fin (n + 2)) |
      ‖v‖ = 1 ∧ v ≠ pole (n + 1) ∧ v ≠ -pole (n + 1)} := by
  set P : Submodule ℝ (EuclideanSpace ℂ (Fin (n + 2))) := ℝ ∙ pole (n + 1) with hP
  have hcodim : 1 < Module.rank ℝ (EuclideanSpace ℂ (Fin (n + 2)) ⧸ P) := by
    have h1 := P.finrank_quotient_add_finrank
    have h2 : Module.finrank ℝ P = 1 := finrank_span_singleton (pole_ne_zero _)
    have h3 : Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 2))) = 2 * (n + 2) := by
      rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    rw [← Module.finrank_eq_rank, ← Nat.cast_one, Nat.cast_lt]
    omega
  have hne : ∀ x ∈ (P : Set (EuclideanSpace ℂ (Fin (n + 2))))ᶜ, x ≠ 0 :=
    fun x hx h => hx (h ▸ P.zero_mem)
  convert (isPathConnected_compl_of_one_lt_codim hcodim).image' (f := fun x => ‖x‖⁻¹ • x)
    (ContinuousOn.smul (ContinuousOn.inv₀ continuous_norm.continuousOn fun x hx =>
      norm_ne_zero_iff.2 (hne x hx)) continuousOn_id) using 1
  ext v
  constructor
  · rintro ⟨hv, h1, h2⟩
    refine ⟨v, fun hmem => ?_, by simp [hv]⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hmem
    rw [norm_smul, norm_pole, mul_one, Real.norm_eq_abs, abs_eq zero_le_one] at hv
    rcases hv with rfl | rfl
    · exact h1 (one_smul _ _)
    · exact h2 (neg_one_smul _ _)
  · rintro ⟨x, hx, rfl⟩
    refine ⟨norm_normalize (hne x hx), fun h => hx ?_, fun h => hx ?_⟩
    · exact Submodule.mem_span_singleton.2 ⟨‖x‖, (eq_norm_smul (hne x hx) h).symm⟩
    · exact Submodule.mem_span_singleton.2
        ⟨-‖x‖, by rw [neg_smul, ← smul_neg, ← eq_norm_smul (hne x hx) h]⟩

/-- The flip that exchanges the two charts. -/
def flip (n : ℕ) : specialUnitaryGroup (Fin (n + 2)) ℂ :=
  ⟨diagonal fun i => if i = 0 ∨ i = 1 then -1 else 1, by
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      simp only [Pi.star_apply]
      split_ifs <;> simp
    · rw [det_diagonal, Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp [Fin.ext_iff]⟩

theorem flip_mul_flip (n : ℕ) : flip n * flip n = 1 := by
  refine Subtype.ext ?_
  change (flip n).1 * (flip n).1 = 1
  rw [flip, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  split_ifs <;> simp

/-- Left multiplication by the flip. -/
def flipHomeomorph (n : ℕ) :
    specialUnitaryGroup (Fin (n + 2)) ℂ ≃ₜ specialUnitaryGroup (Fin (n + 2)) ℂ where
  toFun g := flip n * g
  invFun g := flip n * g
  left_inv g := (mul_assoc _ _ g).symm.trans (by rw [flip_mul_flip, one_mul])
  right_inv g := (mul_assoc _ _ g).symm.trans (by rw [flip_mul_flip, one_mul])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem flipHomeomorph_apply_zero_zero (g : specialUnitaryGroup (Fin (n + 2)) ℂ) :
    (flipHomeomorph n g).1 0 0 = -g.1 0 0 := by
  change ((flip n).1 * g.1) 0 0 = _
  rw [flip, diagonal_mul]
  simp

theorem isOpen_chart (n : ℕ) : IsOpen (chart n) :=
  isOpen_ne.preimage (continuous_subtype_val.matrix_elem 0 0)

end SpecialUnitaryColumn

open SpecialUnitaryColumn in
/-- The group `SU(n)` is simply connected. -/
theorem simplyConnectedSpace_specialUnitaryGroup :
    ∀ n : ℕ, SimplyConnectedSpace (specialUnitaryGroup (Fin n) ℂ)
  | 0 =>
    haveI : Unique (specialUnitaryGroup (Fin 0) ℂ) :=
      ⟨⟨1⟩, fun g => Subtype.ext (Subsingleton.elim _ _)⟩
    inferInstance
  | 1 =>
    haveI : Unique (specialUnitaryGroup (Fin 1) ℂ) :=
      ⟨⟨1⟩, fun g => Subtype.ext <| by
        ext i j
        obtain rfl := Subsingleton.elim i 0
        obtain rfl := Subsingleton.elim j 0
        simpa [det_fin_one] using (mem_specialUnitaryGroup_iff.1 g.2).2⟩
    inferInstance
  | n + 2 => by
    have := simplyConnectedSpace_specialUnitaryGroup (n + 1)
    have := contractibleSpace_domain (n + 1)
    have hU : IsSimplyConnected (chart n) :=
      haveI := SimplyConnectedSpace.prod (X := domain (n + 1))
        (Y := specialUnitaryGroup (Fin (n + 1)) ℂ)
      (chartHomeomorph n).symm.toHomotopyEquiv.simplyConnectedSpace
    refine SimplyConnectedSpace.of_isOpen_union (U := chart n)
      (V := flipHomeomorph n ⁻¹' chart n) (isOpen_chart n)
      ((isOpen_chart n).preimage (flipHomeomorph n).continuous) ?_ hU
      ((flipHomeomorph n).isSimplyConnected_preimage.2 hU) ?_
    · refine eq_univ_of_forall fun g => or_iff_not_imp_left.2 fun h => ?_
      simp only [chart, mem_ofPred_eq, not_not] at h
      simp only [chart, mem_preimage, mem_ofPred_eq, flipHomeomorph_apply_zero_zero, h]
      norm_num
    · have key : ∀ p, (glue p).1.1 0 0 = (p.1.1 : EuclideanSpace ℂ (Fin (n + 2))) 0 := fun p =>
        congrArg (fun v => v 0) ((column_mul _ _ (column_extend p.2.1)).trans (column_lift p.1))
      have hP : IsPathConnected {v : domain (n + 1) | v.1 ≠ pole (n + 1)} := by
        rw [Topology.IsInducing.subtypeVal.isPathConnected_iff]
        convert isPathConnected_bipolar n using 1
        ext v
        simp only [mem_image, Subtype.exists, domain, mem_ofPred_eq]
        constructor
        · rintro ⟨a, ha, ha', rfl⟩
          exact ⟨ha.1, ha', ha.2⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨v, ⟨h1, h3⟩, h2, rfl⟩
      convert (hP.prod isPathConnected_univ).image
        (continuous_subtype_val.comp (continuous_glue (n := n))) using 1
      ext g
      simp only [mem_inter_iff, mem_preimage, chart, mem_ofPred_eq, flipHomeomorph_apply_zero_zero,
        mem_image, mem_prod, mem_univ, and_true, ne_eq, neg_inj]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨p, hp⟩ := (chartHomeomorph n).surjective ⟨g, h1⟩
        have hp' : glue p = ⟨g, h1⟩ := hp
        refine ⟨p, fun h => h2 ?_, congrArg Subtype.val hp'⟩
        have h3 := key p
        rw [hp', h] at h3
        simpa [pole] using h3
      · rintro ⟨p, hp, rfl⟩
        refine ⟨(glue p).2, fun h => hp ?_⟩
        have h3 : p.1.1 0 = 1 := (key p).symm.trans h
        simpa using eq_smul_pole p.1.2.1 (c := 1) (by simp) h3

end Gauge
