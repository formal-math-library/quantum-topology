/-
Changes of frame of the half plane: homotopies to the identity, and moving boundary conditions.
-/
import Canon.KnotContact.InsertedOperator
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.PlaneHomotopy
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# Homotopies of changes of frame

A smooth field of invertible complex linear maps of the half plane that is the identity on the real
line and far out is joined to the identity by such fields, because this holds for fields on the
whole plane.  A smooth family of totally real boundary conditions is carried by a family of changes
of frame.

## Main results

* `KnotContact.exists_homotopy_id`: changes of frame are homotopic to the identity.
* `KnotContact.exists_gauge_of_family`: moving boundary conditions.
-/

open Set
open scoped ContDiff
open FloerAnalysis.Orientation

noncomputable section

namespace KnotContact

/-- The complex linear map of a matrix. -/
def matrixMap (A : Matrix (Fin 3) (Fin 3) ℂ) : Vec →L[ℂ] Vec :=
  (Matrix.toLin' A).toContinuousLinearMap

/-- The matrix of a complex linear map. -/
def mapMatrix (T : Vec →L[ℂ] Vec) : Matrix (Fin 3) (Fin 3) ℂ :=
  .of fun i j => T (Pi.single j 1) i

theorem matrixMap_apply (A : Matrix (Fin 3) (Fin 3) ℂ) (v : Vec) : matrixMap A v = A.mulVec v :=
  rfl

theorem matrixMap_mapMatrix (T : Vec →L[ℂ] Vec) : matrixMap (mapMatrix T) = T :=
  ContinuousLinearMap.coe_injective (Matrix.toLin'_toMatrix' T.toLinearMap)

theorem matrixMap_mul (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    matrixMap (A * B) = (matrixMap A).comp (matrixMap B) :=
  ContinuousLinearMap.coe_injective (Matrix.toLin'_mul A B)

theorem matrixMap_one : matrixMap 1 = .id ℂ Vec :=
  ContinuousLinearMap.coe_injective Matrix.toLin'_one

theorem mapMatrix_id : mapMatrix (.id ℂ Vec) = 1 := by
  ext i j
  simp [mapMatrix, Matrix.one_apply, Pi.single_apply]

theorem bijective_matrixMap {A : Matrix (Fin 3) (Fin 3) ℂ} (h : A.det ≠ 0) :
    Function.Bijective (matrixMap A) :=
  Function.bijective_iff_has_inverse.2 ⟨matrixMap A⁻¹,
    fun v => congrArg (· v) ((matrixMap_mul _ _).symm.trans ((congrArg matrixMap
      (Matrix.nonsing_inv_mul A h.isUnit)).trans matrixMap_one)),
    fun v => congrArg (· v) ((matrixMap_mul _ _).symm.trans ((congrArg matrixMap
      (Matrix.mul_nonsing_inv A h.isUnit)).trans matrixMap_one))⟩

theorem det_mapMatrix_ne_zero {T : Vec →L[ℂ] Vec} (h : Function.Bijective T) :
    (mapMatrix T).det ≠ 0 := fun h0 => by
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [← matrixMap_apply, matrixMap_mapMatrix] at hv0
  exact hv (h.1 (hv0.trans (map_zero T).symm))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_matrixMap {A : E → Matrix (Fin 3) (Fin 3) ℂ}
    (hA : ∀ i j, ContDiff ℝ ∞ fun x => A x i j) : ContDiff ℝ ∞ fun x => matrixMap (A x) := by
  have h (x : E) : matrixMap (A x) = ∑ i, ∑ j, A x i j • matrixMap (Matrix.single i j 1) := by
    ext v k
    conv_lhs => rw [Matrix.matrix_eq_sum_single (A x)]
    simp [matrixMap_apply, Matrix.sum_mulVec, Matrix.single_mulVec, Function.update_apply]
  simp only [h]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hA i j).smul contDiff_const

theorem contDiff_mapMatrix {T : E → Vec →L[ℂ] Vec} (hT : ContDiff ℝ ∞ T) (i j : Fin 3) :
    ContDiff ℝ ∞ fun x => mapMatrix (T x) i j := by
  let l : (Vec →L[ℂ] Vec) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℂ Vec (Pi.single j 1))
  exact (l.restrictScalars ℝ).contDiff.comp hT

theorem contDiffOn_comp {f g : E → Vec →L[ℂ] Vec} {s : Set E} (hf : ContDiffOn ℝ ∞ f s)
    (hg : ContDiffOn ℝ ∞ g s) : ContDiffOn ℝ ∞ (fun x => (f x).comp (g x)) s :=
  ((isBoundedBilinearMap_comp (𝕜 := ℂ) (E := Vec) (F := Vec) (G := Vec)).contDiff.restrict_scalars
    ℝ).comp_contDiffOn (hf.prodMk hg)

theorem contDiff_point {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => (f x + g x * Complex.I : ℂ) :=
  (Complex.ofRealCLM.contDiff.comp hf).add
    ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)

/-- **Changes of frame are homotopic.**  A smooth field of invertible complex linear maps of the
half plane that is the identity on the real line and far out is joined to the identity by such
fields. -/
theorem exists_homotopy_id {M : ℂ → Vec →L[ℂ] Vec} (hM : ContDiffOn ℝ ∞ M upperHalf)
    (hb : ∀ z ∈ upperHalf, Function.Bijective (M z)) (hreal : ∀ s : ℝ, M s = .id ℂ Vec)
    (hfar : IsIdFarOut M) :
    ∃ N : ℝ × ℂ → Vec →L[ℂ] Vec, ContDiffOn ℝ ∞ N (univ ×ˢ upperHalf) ∧
      (∀ t, ∀ z ∈ upperHalf, Function.Bijective (N (t, z))) ∧
      (∀ z ∈ upperHalf, N (0, z) = .id ℂ Vec ∧ N (1, z) = M z) ∧
      (∀ t (s : ℝ), N (t, (s : ℂ)) = .id ℂ Vec) ∧
      ∃ R : ℝ, ∀ t, ∀ z ∈ upperHalf, R ≤ ‖z‖ → N (t, z) = .id ℂ Vec := by
  obtain ⟨R, hR⟩ := hfar
  have hM1 {x y : ℝ} (hy : 0 ≤ y) (h : y = 0 ∨ R ≤ |x| ∨ R ≤ y) :
      M (x + y * Complex.I) = .id ℂ Vec := by
    rcases eq_or_ne y 0 with rfl | h0
    · simpa using hreal x
    refine hR _ (by simpa [upperHalf] using hy) ?_
    rcases h.resolve_left h0 with h | h
    · exact h.trans (by simpa using Complex.abs_re_le_norm (x + y * Complex.I))
    · exact (h.trans (le_abs_self y)).trans
        (by simpa using Complex.abs_im_le_norm (x + y * Complex.I))
  set φ : ℝ → ℝ := fun y => y * Real.smoothTransition (2 * y - 1) with hφdef
  have hφ : ContDiff ℝ ∞ φ :=
    contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hφ0 {y : ℝ} (hy : y ≤ 1 / 2) : φ y = 0 := by
    simp [φ, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * y - 1 ≤ 0)]
  have hφ1 {y : ℝ} (hy : 1 ≤ y) : φ y = y := by
    simp [φ, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * y - 1)]
  have hφn (y : ℝ) : 0 ≤ φ y := by
    rcases le_total y (1 / 2) with hy | hy
    · exact (hφ0 hy).ge
    · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
  have hmem {x y : ℝ} (hy : 0 ≤ y) : (x + y * Complex.I : ℂ) ∈ upperHalf := by
    simpa [upperHalf] using hy
  set r := |R| + 1 with hr
  have hr1 : 1 ≤ r := by linarith [abs_nonneg R]
  have hrR : R ≤ r := by linarith [le_abs_self R]
  have hoff {x : ℝ × ℝ} (hx : x ∈ offBox (-r, 1 / 2) (r, r)) :
      M (x.1 + φ x.2 * Complex.I) = .id ℂ Vec := by
    refine hM1 (hφn _) ?_
    simp only [offBox, mem_compl_iff, mem_prod, mem_Ioo, not_and_or, not_lt] at hx
    rcases hx with (hx | hx) | hx | hx
    · exact .inr (.inl (hrR.trans (le_abs.2 (.inr (by linarith)))))
    · exact .inr (.inl (hrR.trans (le_abs.2 (.inl hx))))
    · exact .inl (hφ0 hx)
    · exact .inr (.inr (hrR.trans (hx.trans (hφ1 (hr1.trans hx)).ge)))
  obtain ⟨P, hP, hPd, hP0, hP1, hPoff⟩ := exists_planeHomotopy (-r, 1 / 2) (r, r) 3
    (fun x => mapMatrix (M (x.1 + φ x.2 * Complex.I)))
    (contDiff_mapMatrix (hM.comp_contDiff (contDiff_point contDiff_fst (hφ.comp contDiff_snd))
      fun x => hmem (hφn _))) (fun x => det_mapMatrix_ne_zero (hb _ (hmem (hφn _))))
    fun x hx => by rw [hoff hx, mapMatrix_id]
  let σ := Real.smoothTransition
  let q (z : ℂ) : ℝ × ℝ := (z.re, z.im)
  let y (t : ℝ) (z : ℂ) : ℝ := (1 - σ t) * φ z.im + σ t * z.im
  have hy (t : ℝ) {z : ℂ} (hz : z ∈ upperHalf) : 0 ≤ y t z :=
    add_nonneg (mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one t)) (hφn _))
      (mul_nonneg (Real.smoothTransition.nonneg t) hz)
  have hid {t : ℝ} {z : ℂ} (hz : z ∈ upperHalf) (hq : q z ∈ offBox (-r, 1 / 2) (r, r))
      (h : y t z = 0 ∨ R ≤ |z.re| ∨ R ≤ y t z) : (M (z.re + y t z * Complex.I)).comp
        (matrixMap ((P (1, q z))⁻¹ * P (t, q z))) = .id ℂ Vec := by
    rw [hM1 (hy t hz) h, hPoff _ _ hq, hPoff _ _ hq, inv_one, mul_one, matrixMap_one]
    rfl
  refine ⟨fun a => (M (a.2.re + y a.1 a.2 * Complex.I)).comp
    (matrixMap ((P (1, q a.2))⁻¹ * P (a.1, q a.2))), ?_, fun t z hz => ?_, fun z hz => ⟨?_, ?_⟩,
    fun t s => hid (by simp [upperHalf]) ?_ (.inl ?_), 2 * r + 1, fun t z hz h => hid hz ?_ ?_⟩
  · have hre : ContDiff ℝ ∞ fun a : ℝ × ℂ => a.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have him : ContDiff ℝ ∞ fun a : ℝ × ℂ => a.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    have hσ : ContDiff ℝ ∞ fun a : ℝ × ℂ => σ a.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    refine contDiffOn_comp (hM.comp (contDiff_point hre
      (((contDiff_const.sub hσ).mul (hφ.comp him)).add (hσ.mul him))).contDiffOn
      fun a ha => hmem (hy _ ha.2)) (contDiff_matrixMap fun i j => ?_).contDiffOn
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun k _ => (FloerAnalysis.CR.contDiff_matrix_inv
      (A := fun a : ℝ × ℂ => P (1, q a.2)) (fun i j => (hP i j).comp
        (contDiff_const.prodMk (hre.prodMk him))) (fun _ => hPd _) i k).mul
        ((hP k j).comp (contDiff_fst.prodMk (hre.prodMk him)))
  · refine (hb _ (hmem (hy t hz))).comp (bijective_matrixMap ?_)
    rw [Matrix.det_mul]
    exact mul_ne_zero (Matrix.det_ne_zero_of_right_inverse (Matrix.nonsing_inv_mul _
      (hPd _).isUnit)) (hPd _)
  · have h0 : y 0 z = φ z.im := by simp [y, σ]
    have h1 : M (z.re + φ z.im * Complex.I) = matrixMap (P (1, q z)) := by
      rw [hP1, matrixMap_mapMatrix]
    simp only [h0, hP0, mul_one, h1]
    rw [← matrixMap_mul, Matrix.mul_nonsing_inv _ (hPd _).isUnit, matrixMap_one]
  · have h0 : y 1 z = z.im := by simp [y, σ]
    simp only [h0, Matrix.nonsing_inv_mul _ (hPd _).isUnit, matrixMap_one, Complex.re_add_im]
    rfl
  · exact fun h => absurd h.2.1 (by norm_num [q])
  · simp [y, hφ0]
  · intro hq
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg (a := z.im) hz] at h1
    have h2 := abs_lt.2 hq.1
    have h3 := hq.2.2
    simp only [q] at h2 h3
    linarith
  · have h1 := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg (a := z.im) hz] at h1
    rcases le_total R |z.re| with h2 | h2
    · exact .inr (.inl h2)
    · have h3 : 1 ≤ z.im := by linarith
      have h4 : y t z = z.im := by
        simp only [y, hφ1 h3]
        ring
      exact .inr (.inr (by linarith))

/-- **Moving boundary conditions.**  A smooth family of totally real frames that is constant far out
is carried by a smooth family of changes of frame of the half plane that starts at the identity. -/
theorem exists_gauge_of_family {F : ℝ → ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {ρ : ℝ}
    (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 x.2)
    (hr : ∀ t s, LinearIndependent ℂ fun i => F t s (Pi.single i 1))
    (hfar : ∀ t s, ρ ≤ |s| → F t s = F 0 s) :
    ∃ N : ℝ × ℂ → Vec →L[ℂ] Vec, ContDiffOn ℝ ∞ N (univ ×ˢ upperHalf) ∧
      (∀ t, ∀ z ∈ upperHalf, Function.Bijective (N (t, z))) ∧
      (∀ z ∈ upperHalf, N (0, z) = .id ℂ Vec) ∧
      (∀ t (s : ℝ) v, N (t, (s : ℂ)) (F 0 s v) = F t s v) ∧
      ∃ R : ℝ, ∀ t, ∀ z ∈ upperHalf, R ≤ ‖z‖ → N (t, z) = .id ℂ Vec := by
  let G (t s : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := .of fun i j => F t s (Pi.single j 1) i
  have hG (t s : ℝ) : IsUnit (G t s).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 (hr t s))
  have hGF (t s : ℝ) (v : Fin 3 → ℝ) : F t s v = (G t s).mulVec fun i => (v i : ℂ) := by
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
    funext i
    simp [Matrix.mulVec, dotProduct, G, mul_comm]
  have hGs (i j : Fin 3) : ContDiff ℝ ∞ fun x : ℝ × ℝ => G x.1 x.2 i j :=
    contDiff_pi.1 (hF.clm_apply contDiff_const) i
  let σ := Real.smoothTransition
  have hid {t : ℝ} {z : ℂ} (h : G (t * σ (1 - z.im)) z.re = G 0 z.re) :
      matrixMap (G (t * σ (1 - z.im)) z.re * (G 0 z.re)⁻¹) = .id ℂ Vec := by
    rw [h, Matrix.mul_nonsing_inv _ (hG _ _), matrixMap_one]
  refine ⟨fun a => matrixMap (G (a.1 * σ (1 - a.2.im)) a.2.re * (G 0 a.2.re)⁻¹), ?_,
    fun t z _ => bijective_matrixMap ?_, fun z _ => hid (by simp), fun t s v => ?_, |ρ| + 1,
    fun t z hz h => hid ?_⟩
  · have hre : ContDiff ℝ ∞ fun a : ℝ × ℂ => a.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have him : ContDiff ℝ ∞ fun a : ℝ × ℂ => a.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    refine (contDiff_matrixMap fun i j => ?_).contDiffOn
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun k _ => ((hGs i k).comp ((contDiff_fst.mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub him))).prodMk hre)).mul
        (FloerAnalysis.CR.contDiff_matrix_inv (A := fun a : ℝ × ℂ => G 0 a.2.re)
          (fun i j => (hGs i j).comp (contDiff_const.prodMk hre)) (fun _ => (hG _ _).ne_zero) k j)
  · rw [Matrix.det_mul]
    exact mul_ne_zero (hG _ _).ne_zero (Matrix.det_ne_zero_of_right_inverse
      (Matrix.nonsing_inv_mul _ (hG _ _)))
  · have h1 : t * σ (1 - (s : ℂ).im) = t := by simp [σ]
    simp only [h1, Complex.ofReal_re]
    rw [matrixMap_apply, hGF, hGF, Matrix.mulVec_mulVec, mul_assoc,
      Matrix.nonsing_inv_mul _ (hG _ _), mul_one]
  · have h1 := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg (a := z.im) hz] at h1
    rcases le_total ρ |z.re| with h2 | h2
    · simp only [G, hfar _ _ h2]
    · have h3 : σ (1 - z.im) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith [le_abs_self ρ])
      rw [h3, mul_zero]

end KnotContact
