/-
The complex structure of two independent vectors of a four-dimensional inner product space.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Trace

/-!
# The complex structure of two independent vectors

For a positive definite form `B` on `ℝ⁴` and independent vectors `T`, `v` there are two complex
structures with `T ↦ v ↦ -T` that keep the `B`-orthogonal plane and are antisymmetric there.  They
are the combination of the projection to the span and of `B⁻¹` applied to the determinant with
first two entries `T`, `v`, scaled to square to minus one.  They depend continuously on `B`, `T`,
`v` and are carried to one another by linear isomorphisms.

## Main definitions

* `FloerTheory.NegativeDefinite.SpinC.pairStructure σ B T v`: the structure for the sign `σ`.

## Main results

* `FloerTheory.NegativeDefinite.SpinC.exists_pairStructure_basis`: its basis `(T, v, q, σ J q)`.
* `FloerTheory.NegativeDefinite.SpinC.pairStructure_conj`: naturality.
* `FloerTheory.NegativeDefinite.SpinC.continuousAt_pairStructure`: continuity.
-/

open Module Set
open scoped Topology Matrix

noncomputable section

namespace FloerTheory.NegativeDefinite.SpinC

/-- The model of the tangent spaces of a four-manifold. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A bilinear form on the model space, as a map to the dual space. -/
abbrev Form := E4 →L[ℝ] (E4 →L[ℝ] ℝ)

/-- The determinant of four vectors of the model space. -/
def det₄ : E4 [⋀^Fin 4]→ₗ[ℝ] ℝ :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det

/-- Replacing the third of four entries. -/
theorem update_two (T v a b c : E4) : Function.update ![T, v, a, b] 2 c = ![T, v, c, b] := by
  funext i
  fin_cases i <;> rfl

/-- Replacing the last of four entries. -/
theorem update_three (T v a b c : E4) : Function.update ![T, v, a, b] 3 c = ![T, v, a, c] := by
  funext i
  fin_cases i <;> rfl

/-- The form `(y, z) ↦ det (T, v, y, z)`. -/
def planeForm (T v : E4) : Form :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun y z => det₄ ![T, v, y, z])
        (fun y y' z => by
          simpa [update_two] using det₄.map_update_add ![T, v, 0, z] 2 y y')
        (fun c y z => by
          simpa [update_two] using det₄.map_update_smul ![T, v, 0, z] 2 c y)
        (fun y z z' => by
          simpa [update_three] using det₄.map_update_add ![T, v, y, 0] 3 z z')
        fun c y z => by
          simpa [update_three] using det₄.map_update_smul ![T, v, y, 0] 3 c z)

/-- The value of the plane form. -/
@[simp]
theorem planeForm_apply (T v y z : E4) : planeForm T v y z = det₄ ![T, v, y, z] := rfl

/-- The map which `B` turns into the plane form. -/
def planeTurn (B : Form) (T v : E4) : E4 →L[ℝ] E4 :=
  B.inverse.comp (planeForm T v)

/-- The map with `T ↦ v`, `v ↦ -T` which vanishes on the `B`-orthogonal plane. -/
def spanPart (B : Form) (T v : E4) : E4 →L[ℝ] E4 :=
  (B T T * B v v - B T v * B v T)⁻¹ •
    ((B v v • B T - B v T • B v).smulRight v - (B T T • B v - B T v • B T).smulRight T)

/-- The complex structure of the independent vectors `T`, `v` for the form `B` and the sign
`σ`. -/
def pairStructure (σ : ℝ) (B : Form) (T v : E4) : E4 →L[ℝ] E4 :=
  spanPart B T v +
    (σ / Real.sqrt (-(LinearMap.trace ℝ E4 ((planeTurn B T v).comp (planeTurn B T v)).toLinearMap) /
      2)) • planeTurn B T v

/-- A positive symmetric form on the model space. -/
def IsInnerForm (B : Form) : Prop :=
  (∀ y z, B y z = B z y) ∧ ∀ y, y ≠ 0 → 0 < B y y

variable {B : Form} {T v : E4} {σ : ℝ}

/-- A positive form identifies the space with its dual. -/
theorem IsInnerForm.isInvertible (hB : IsInnerForm B) : B.IsInvertible := by
  have hinj : Function.Injective B := (injective_iff_map_eq_zero B).2 fun y hy => by
    by_contra h
    exact (hB.2 y h).ne' (by rw [hy]; rfl)
  have hd : finrank ℝ E4 = finrank ℝ (E4 →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E4 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E4)).symm
  refine ⟨(LinearEquiv.ofBijective B.toLinearMap
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hinj⟩)
      |>.toContinuousLinearEquiv, rfl⟩

/-- The defining property of the turn. -/
theorem IsInnerForm.planeTurn_spec (hB : IsInnerForm B) (y z : E4) :
    B (planeTurn B T v y) z = det₄ ![T, v, y, z] := by
  rw [planeTurn, ContinuousLinearMap.comp_apply, hB.isInvertible.self_apply_inverse]
  rfl

/-- The turn vanishes on the span. -/
theorem IsInnerForm.planeTurn_eq_zero (hB : IsInnerForm B) :
    planeTurn B T v T = 0 ∧ planeTurn B T v v = 0 := by
  refine ⟨hB.isInvertible.injective ?_, hB.isInvertible.injective ?_⟩ <;>
    refine ContinuousLinearMap.ext fun z => ?_ <;>
    rw [hB.planeTurn_spec, map_zero]
  · exact det₄.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  · exact det₄.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)

/-- The Gram determinant of independent vectors is positive. -/
theorem IsInnerForm.gram_pos (hB : IsInnerForm B) (h : LinearIndependent ℝ ![T, v]) :
    0 < B T T * B v v - B T v * B v T := by
  have hT : T ≠ 0 := h.ne_zero 0
  have hw : B T T • v - B T v • T ≠ 0 := fun h0 => by
    have := LinearIndependent.pair_iff.1 h (-(B T v)) (B T T)
      (by rw [neg_smul, add_comm, ← sub_eq_add_neg]; exact h0)
    exact (hB.2 T hT).ne' this.2
  have := hB.2 _ hw
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hB.1 v T] at this
  rw [hB.1 v T]
  nlinarith [hB.2 T hT]

/-- The values of the span part. -/
theorem IsInnerForm.spanPart_apply (hB : IsInnerForm B) (h : LinearIndependent ℝ ![T, v]) :
    spanPart B T v T = v ∧ spanPart B T v v = -T := by
  have hg := (hB.gram_pos h).ne'
  have hs := hB.1 v T
  constructor
  · simp only [spanPart, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    rw [smul_sub, smul_smul, smul_smul, hs, mul_comm (B T v) (B T T), sub_self, mul_zero, zero_smul,
      sub_zero]
    rw [hs] at hg
    rw [mul_comm (B v v) (B T T), inv_mul_cancel₀ hg, one_smul]
  · simp only [spanPart, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    rw [smul_sub, smul_smul, smul_smul, hs, mul_comm (B v v) (B T v), sub_self, mul_zero, zero_smul,
      zero_sub]
    rw [hs] at hg
    rw [inv_mul_cancel₀ hg, one_smul]

/-- The span part vanishes on the orthogonal plane. -/
theorem spanPart_of_orth {y : E4} (hT : B T y = 0) (hv : B v y = 0) :
    spanPart B T v y = 0 := by
  simp [spanPart, hT, hv]

/-- **The basis of the structure.**  Some vector `q` makes `(T, v, q, K)` a basis, `K` a positive
multiple of the turn of `q`; the structure is `T ↦ v ↦ -T`, `q ↦ σ K ↦ -q`. -/
theorem exists_pairStructure_basis (hB : IsInnerForm B) (h : LinearIndependent ℝ ![T, v]) :
    ∃ b : Basis (Fin 4) ℝ E4, b 0 = T ∧ b 1 = v ∧ ∀ σ : ℝ, pairStructure σ B T v (b 0) = b 1 ∧
      pairStructure σ B T v (b 1) = -b 0 ∧ pairStructure σ B T v (b 2) = σ • b 3 ∧
      pairStructure σ B T v (b 3) = -σ • b 2 := by
  obtain ⟨q₁, hq, hq0⟩ : ∃ q ∈ LinearMap.ker (LinearMap.prod (B T).toLinearMap (B v).toLinearMap),
      q ≠ (0 : E4) := by
    refine (Submodule.ne_bot_iff _).1 fun hbot => ?_
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 hbot)
    simp at this
  obtain ⟨hq1, hq1'⟩ : B T q₁ = 0 ∧ B v q₁ = 0 := by simpa using hq
  set K := planeTurn B T v with hKdef
  set q₂ := K q₁ with hq₂
  have hspec : ∀ y z, B (K y) z = det₄ ![T, v, y, z] := fun y z => hB.planeTurn_spec y z
  have hq2 : B T q₂ = 0 ∧ B v q₂ = 0 := by
    rw [hB.1, hB.1 v, hspec, hspec]
    exact ⟨det₄.map_eq_zero_of_eq _ (i := 0) (j := 3) rfl (by decide),
      det₄.map_eq_zero_of_eq _ (i := 1) (j := 3) rfl (by decide)⟩
  have h12 : B q₁ q₂ = 0 := by
    rw [hB.1, hspec]
    exact det₄.map_eq_zero_of_eq _ (i := 2) (j := 3) rfl (by decide)
  have hli₃ : LinearIndependent ℝ ![T, v, q₁] := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val] at hg
    have h2 : g 2 = 0 := by
      have := congrArg (B q₁) hg
      simp only [map_add, map_smul, map_zero, smul_eq_mul, hB.1 q₁ T, hq1, hB.1 q₁ v, hq1',
        mul_zero, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right (hB.2 _ hq0).ne'
    rw [h2, zero_smul, add_zero] at hg
    obtain ⟨h0, h1⟩ := LinearIndependent.pair_iff.1 h _ _ hg
    intro i
    fin_cases i <;> assumption
  have hq20 : q₂ ≠ 0 := fun h0 => by
    obtain ⟨z, hz⟩ : ∃ z, z ∉ Submodule.span ℝ (range ![T, v, q₁]) := by
      by_contra! hall
      have h3 := finrank_range_le_card (R := ℝ) ![T, v, q₁]
      rw [Set.finrank, Submodule.eq_top_iff'.2 hall] at h3
      simp at h3
    have hli : LinearIndependent ℝ ![T, v, q₁, z] := by
      have e : ![T, v, q₁, z] = Fin.snoc ![T, v, q₁] z := by
        funext i
        fin_cases i <;> rfl
      rw [e]
      exact hli₃.finSnoc hz
    have hne := ((Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (v := ![T, v, q₁, z])).1 ⟨hli, ?_⟩).ne_zero
    · refine hne ?_
      show det₄ ![T, v, q₁, z] = 0
      rw [← show B q₂ z = det₄ ![T, v, q₁, z] from hspec q₁ z, h0, map_zero]
      rfl
    · exact hli.span_eq_top_of_card_eq_finrank (by simp)
  have hli : LinearIndependent ℝ ![T, v, q₁, q₂] := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp only [Fin.sum_univ_four, Matrix.cons_val] at hg
    have h2 : g 2 = 0 := by
      have := congrArg (B q₁) hg
      simp only [map_add, map_smul, map_zero, smul_eq_mul, hB.1 q₁ T, hq1, hB.1 q₁ v, hq1', h12,
        mul_zero, zero_add, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right (hB.2 _ hq0).ne'
    have h3 : g 3 = 0 := by
      have := congrArg (B q₂) hg
      simp only [map_add, map_smul, map_zero, smul_eq_mul, hB.1 q₂ T, hq2.1, hB.1 q₂ v, hq2.2,
        hB.1 q₂ q₁, h12, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right (hB.2 _ hq20).ne'
    rw [h2, h3, zero_smul, zero_smul, add_zero, add_zero] at hg
    obtain ⟨h0, h1⟩ := LinearIndependent.pair_iff.1 h _ _ hg
    intro i
    fin_cases i <;> assumption
  set b₀ := basisOfLinearIndependentOfCardEqFinrank hli (by simp) with hb₀
  have hb₀a : ∀ i, b₀ i = ![T, v, q₁, q₂] i := fun i => by
    rw [hb₀, coe_basisOfLinearIndependentOfCardEqFinrank]
  set k := B q₂ q₂ / B q₁ q₁ with hkdef
  have hk : 0 < k := div_pos (hB.2 _ hq20) (hB.2 _ hq0)
  have h42 : det₄ ![T, v, q₂, q₁] = -B q₂ q₂ := by
    rw [show B q₂ q₂ = det₄ ![T, v, q₁, q₂] from hspec q₁ q₂,
      ← det₄.map_swap ![T, v, q₁, q₂] (show (2 : Fin 4) ≠ 3 by decide)]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hKq2 : K q₂ = -k • q₁ := by
    refine hB.isInvertible.injective (ContinuousLinearMap.coe_injective (b₀.ext fun i => ?_))
    show B (K q₂) (b₀ i) = B (-k • q₁) (b₀ i)
    rw [hspec, map_smul, smul_apply, smul_eq_mul, hb₀a i]
    fin_cases i
    · simp [hB.1 q₁ T, hq1, det₄.map_eq_zero_of_eq ![T, v, q₂, T] (i := 0) (j := 3) rfl (by decide)]
    · simp [hB.1 q₁ v, hq1', det₄.map_eq_zero_of_eq ![T, v, q₂, v] (i := 1) (j := 3) rfl (by decide)]
    · have := (hB.2 _ hq0).ne'
      simp [h42, hkdef]
      field_simp
    · simp [h12, det₄.map_eq_zero_of_eq ![T, v, q₂, q₂] (i := 2) (j := 3) rfl (by decide)]
  have hK : K T = 0 ∧ K v = 0 := hB.planeTurn_eq_zero
  have htr : LinearMap.trace ℝ E4 (K.comp K).toLinearMap = -2 * k := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b₀, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Fin.sum_univ_four,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hb₀a, Matrix.cons_val]
    have e2 : b₀.repr q₁ 2 = 1 := by simpa [hb₀a] using congrArg (· 2) (b₀.repr_self 2)
    have e3 : b₀.repr q₂ 3 = 1 := by simpa [hb₀a] using congrArg (· 3) (b₀.repr_self 3)
    simp only [hK.1, hK.2, map_zero, ← hq₂, hKq2, map_smul, Finsupp.coe_zero, Pi.zero_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, e2, e3]
    ring
  set c := Real.sqrt k with hcdef
  have hc : 0 < c := Real.sqrt_pos.2 hk
  have hcc : c * c = k := Real.mul_self_sqrt hk.le
  refine ⟨b₀.unitsSMul ![1, 1, 1, (Units.mk0 c hc.ne')⁻¹], ?_, ?_, fun σ => ?_⟩
  · simp [Basis.unitsSMul_apply, hb₀a]
  · simp [Basis.unitsSMul_apply, hb₀a]
  have hJ : ∀ y, pairStructure σ B T v y = spanPart B T v y + (σ / c) • K y := fun y => by
    simp only [pairStructure, ← hKdef, add_apply, smul_apply, htr]
    rw [show -(-2 * k) / 2 = k by ring]
  obtain ⟨s0, s1⟩ := hB.spanPart_apply h
  have s2 := spanPart_of_orth (B := B) (T := T) (v := v) hq1 hq1'
  have s3 := spanPart_of_orth (B := B) (T := T) (v := v) hq2.1 hq2.2
  simp only [Basis.unitsSMul_apply, hb₀a, Matrix.cons_val, one_smul, Units.smul_def,
    Units.val_inv_eq_inv_val, Units.val_mk0, hJ, map_smul, s0, s1, s2, s3, hK.1, hK.2, ← hq₂,
    hKq2, smul_zero, add_zero, zero_add, smul_smul, true_and]
  refine ⟨by rw [div_eq_mul_inv], ?_⟩
  congr 1
  field_simp
  rw [← hcc]
  ring

/-- A linear isomorphism multiplies determinants by one factor, its own. -/
theorem det₄_map (C : E4 →ₗ[ℝ] E4) (u : Fin 4 → E4) :
    det₄ (fun i => C (u i)) = LinearMap.det C * det₄ u :=
  Basis.det_comp _ C u

/-- **Naturality.**  A linear isomorphism carries the structure to that of the images, the sign
multiplied by that of its determinant. -/
theorem pairStructure_conj (hB : IsInnerForm B) (C : E4 ≃L[ℝ] E4) (σ : ℝ) (y : E4) :
    pairStructure σ (B.bilinearComp (C.symm : E4 →L[ℝ] E4) (C.symm : E4 →L[ℝ] E4)) (C T) (C v)
        (C y) =
      C (pairStructure (σ * (LinearMap.det (C : E4 →ₗ[ℝ] E4) /
        |LinearMap.det (C : E4 →ₗ[ℝ] E4)|)) B T v y) := by
  set B' := B.bilinearComp (C.symm : E4 →L[ℝ] E4) (C.symm : E4 →L[ℝ] E4) with hB'def
  set D := LinearMap.det (C : E4 →ₗ[ℝ] E4) with hDdef
  have hB'a : ∀ p q, B' (C p) (C q) = B p q := fun p q => by
    simp [hB'def, ContinuousLinearMap.bilinearComp_apply]
  have hB' : IsInnerForm B' := ⟨fun p q => by
      simp only [hB'def, ContinuousLinearMap.bilinearComp_apply]; exact hB.1 _ _,
    fun p hp => by
      simp only [hB'def, ContinuousLinearMap.bilinearComp_apply]
      exact hB.2 _ (by simpa using hp)⟩
  have hK : ∀ y, planeTurn B' (C T) (C v) (C y) = D • C (planeTurn B T v y) := fun y => by
    refine hB'.isInvertible.injective (ContinuousLinearMap.ext fun z => ?_)
    obtain ⟨z, rfl⟩ := C.surjective z
    rw [hB'.planeTurn_spec, map_smul, smul_apply, hB'a, hB.planeTurn_spec, smul_eq_mul,
      hDdef, ← det₄_map]
    congr 1
    funext i
    fin_cases i <;> rfl
  have htr : LinearMap.trace ℝ E4
      ((planeTurn B' (C T) (C v)).comp (planeTurn B' (C T) (C v))).toLinearMap =
        D ^ 2 * LinearMap.trace ℝ E4 ((planeTurn B T v).comp (planeTurn B T v)).toLinearMap := by
    rw [← LinearMap.trace_conj' ((planeTurn B T v).comp (planeTurn B T v)).toLinearMap
      C.toLinearEquiv, ← smul_eq_mul, ← map_smul]
    congr 1
    refine LinearMap.ext fun p => ?_
    obtain ⟨p, rfl⟩ := C.surjective p
    simp [hK, smul_smul, pow_two, LinearEquiv.conj_apply]
  have hspan : spanPart B' (C T) (C v) (C y) = C (spanPart B T v y) := by
    simp [spanPart, hB'a, map_sub, map_smul]
  rw [pairStructure, pairStructure, add_apply, smul_apply, hspan, hK, htr, add_apply, smul_apply,
    map_add, map_smul, smul_smul]
  congr 2
  rw [neg_mul_eq_mul_neg, mul_div_assoc, Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq_eq_abs]
  ring

/-- **Continuity.** -/
theorem continuousAt_pairStructure {Z : Type*} [TopologicalSpace Z] {B : Z → Form}
    {T v : Z → E4} {z₀ : Z} (σ : ℝ) (hB : ContinuousAt B z₀) (hT : ContinuousAt T z₀)
    (hv : ContinuousAt v z₀) (hB₀ : IsInnerForm (B z₀))
    (h₀ : LinearIndependent ℝ ![T z₀, v z₀]) :
    ContinuousAt (fun z => pairStructure σ (B z) (T z) (v z)) z₀ := by
  have hBap : ∀ {f g : Z → E4}, ContinuousAt f z₀ → ContinuousAt g z₀ →
      ContinuousAt (fun z => B z (f z) (g z)) z₀ := fun hf hg => (hB.clm_apply hf).clm_apply hg
  have hspan : ContinuousAt (fun z => spanPart (B z) (T z) (v z)) z₀ := by
    refine (((hBap hT hT).mul (hBap hv hv)).sub ((hBap hT hv).mul (hBap hv hT))).inv₀
      (hB₀.gram_pos h₀).ne' |>.smul ?_
    have hsr : ∀ {f : Z → E4 →L[ℝ] ℝ} {g : Z → E4}, ContinuousAt f z₀ → ContinuousAt g z₀ →
        ContinuousAt (fun z => (f z).smulRight (g z)) z₀ := fun {f g} hf hg =>
      continuousAt_clm_apply.2 fun p => (hf.clm_apply continuousAt_const).smul hg
    exact (hsr (((hBap hv hv).smul (hB.clm_apply hT)).sub
      ((hBap hv hT).smul (hB.clm_apply hv))) hv).sub
      (hsr (((hBap hT hT).smul (hB.clm_apply hv)).sub ((hBap hT hv).smul (hB.clm_apply hT))) hT)
  have hK : ContinuousAt (fun z => planeTurn (B z) (T z) (v z)) z₀ := by
    obtain ⟨e, he⟩ := hB₀.isInvertible
    refine ContinuousAt.clm_comp (ContinuousAt.comp (g := ContinuousLinearMap.inverse) ?_ hB) ?_
    · rw [← he]
      exact (contDiffAt_map_inverse (n := 0) e).continuousAt
    · refine continuousAt_clm_apply.2 fun p => continuousAt_clm_apply.2 fun q => ?_
      simp only [planeForm_apply, det₄]
      refine (Manifold.continuous_basis_det _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
      fin_cases i
      exacts [hT, hv, continuousAt_const, continuousAt_const]
  have htr : ContinuousAt (fun z => LinearMap.trace ℝ E4
      ((planeTurn (B z) (T z) (v z)).comp (planeTurn (B z) (T z) (v z))).toLinearMap) z₀ := by
    let τ : (E4 →L[ℝ] E4) →ₗ[ℝ] ℝ :=
      { toFun := fun A => LinearMap.trace ℝ E4 A.toLinearMap
        map_add' := fun A A' => by rw [ContinuousLinearMap.toLinearMap_add, map_add]
        map_smul' := fun c A => by rw [ContinuousLinearMap.toLinearMap_smul, map_smul, RingHom.id_apply] }
    exact τ.continuous_of_finiteDimensional.continuousAt.comp (hK.clm_comp hK)
  refine hspan.add ((continuousAt_const.div (htr.neg.div_const 2).sqrt ?_).smul hK)
  obtain ⟨b, -, -, hb⟩ := exists_pairStructure_basis hB₀ h₀
  intro h0
  simp only [Pi.neg_apply] at h0
  have hp := (hb 1).2.2.1
  have hn := (hb (-1)).2.2.1
  simp only [pairStructure, h0, div_zero, one_smul, neg_smul] at hp hn
  have h3 : (2 : ℝ) • b 3 = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 (hp ▸ hn)
  exact b.ne_zero 3 ((smul_eq_zero.1 h3).resolve_left two_ne_zero)

end FloerTheory.NegativeDefinite.SpinC

end
