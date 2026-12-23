/-
The frame of the product of the plane without two points and a surface on its ends.
-/
import Canon.AlgebraicTopology.InstantonFloer.Moduli.Cylinder
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.PlaneEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.ProductFrame
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The frame on the ends of a product

A surface `R` with a stable frame gives a frame of the product of the circle and `R`, and one of the
product of the plane without two points and `R`.  In the coordinates of an end of the second product
the two differ by a rotation in the plane of the first vector and the normal of `R`, by the angle of
the end.

## Main definitions

* `FurtherProofs.PropertyP.circleSliceFrame`: the frame of the product of the circle and the
  surface.
* `FurtherProofs.PropertyP.normalRotation`: the rotations.
* `FurtherProofs.PropertyP.productEnd`: the coordinates of an end.

## Main results

* `FurtherProofs.PropertyP.isLocalFrameOn_circleSliceFrame`
* `FurtherProofs.PropertyP.mfderiv_productEnd`
-/

open scoped Manifold ContDiff
open Set Real
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {R : Type*} [TopologicalSpace R] [ChartedSpace H R]
  {n : Fin 3 → R → ℝ} {u : Fin 3 → (r : R) → TangentSpace J r}

/-- The frame of the product of the circle and a surface with a stable frame. -/
def circleSliceFrame (n : Fin 3 → R → ℝ) (u : Fin 3 → (r : R) → TangentSpace J r) (i : Fin 3)
    (y : Circle × R) : TangentSpace ((𝓡 1).prod J) y :=
  ((n i y.2 • turnField y.1, u i y.2) : EuclideanSpace ℝ (Fin 1) × E)

theorem turnField_ne_zero (x : Circle) : turnField x ≠ 0 :=
  smul_ne_zero two_pi_pos.ne' (Surface.circleTangent_ne_zero x)

/-- Combinations of the fields. -/
theorem sum_smul_circleSliceFrame (c : Fin 3 → ℝ) (y : Circle × R) :
    ∑ i, c i • circleSliceFrame n u i y =
      (((∑ i, c i * n i y.2) • turnField y.1, ∑ i, c i • u i y.2) :
        EuclideanSpace ℝ (Fin 1) × E) := by
  have h : ∀ (x : EuclideanSpace ℝ (Fin 1)) (v : Fin 3 → E) (a : Fin 3 → ℝ),
      ∑ i, c i • ((a i • x, v i) : EuclideanSpace ℝ (Fin 1) × E) =
        ((∑ i, c i * a i) • x, ∑ i, c i • v i) := fun x v a =>
    Prod.ext (by simp [Prod.fst_sum, Finset.sum_smul, mul_smul]) (by simp [Prod.snd_sum])
  exact h (turnField y.1) (fun i => u i y.2) fun i => n i y.2

variable [IsManifold J ∞ R]

/-- **The frame of the product of the circle and the surface.** -/
theorem isLocalFrameOn_circleSliceFrame (hn : IsStableFrame J n u) :
    IsLocalFrameOn ((𝓡 1).prod J) (EuclideanSpace ℝ (Fin 1) × E) ∞ (circleSliceFrame n u) univ where
  linearIndependent {y} _ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 := (sum_smul_circleSliceFrame (n := n) (u := u) c y).symm.trans hc
    have h2 : (∑ i, c i * n i y.2) • turnField y.1 = 0 := congrArg Prod.fst h1
    exact congrFun (hn.eq_zero y.2 c ((smul_eq_zero.1 h2).resolve_right (turnField_ne_zero _))
      (congrArg Prod.snd h1))
  generating {y} _ := by
    rintro ⟨v, w⟩ -
    obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one
      (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 from finrank_euclideanSpace_fin)
      (turnField_ne_zero y.1) v
    obtain ⟨c, hc⟩ := hn.exists_eq y.2 w
    set t := a - ∑ i, c i * n i y.2
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2
      ⟨fun i => c i + t * n i y.2, (sum_smul_circleSliceFrame _ y).trans ?_⟩
    refine Prod.ext ?_ ?_
    · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hn.sum_mul_self,
        mul_one, t, add_sub_cancel]
      exact ha
    · have h : ∀ v : Fin 3 → E, ∑ i, n i y.2 • v i = 0 →
          ∑ i, (c i + t * n i y.2) • v i = ∑ i, c i • v i := fun v hv => by
        simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hv, smul_zero,
          add_zero]
      exact (h _ (hn.sum_smul y.2)).trans hc
  contMDiffOn i := by
    rw [contMDiffOn_univ]
    have h1 : ContMDiff ((𝓡 1).prod J) ((𝓡 1).prod J).tangent ∞ fun y : Circle × R =>
        (⟨y, ((turnField y.1, 0) : EuclideanSpace ℝ (Fin 1) × E)⟩ :
          TangentBundle ((𝓡 1).prod J) (Circle × R)) :=
      contMDiff_equivTangentBundleProd_symm.comp ((contMDiff_turnField.comp contMDiff_fst).prodMk
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace J (M := R))).comp contMDiff_snd))
    have h2 : ContMDiff ((𝓡 1).prod J) ((𝓡 1).prod J).tangent ∞ fun y : Circle × R =>
        (⟨y, ((0, u i y.2) : EuclideanSpace ℝ (Fin 1) × E)⟩ :
          TangentBundle ((𝓡 1).prod J) (Circle × R)) :=
      contMDiff_equivTangentBundleProd_symm.comp
        (((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 1) (M := Circle))).comp
          contMDiff_fst).prodMk ((hn.contMDiff_tangent i).comp contMDiff_snd))
    refine (((hn.contMDiff_normal i).comp contMDiff_snd).smul_section h1).add_section h2 |>.congr
      fun y => ?_
    refine congrArg (Bundle.TotalSpace.mk y) ?_
    exact Prod.ext (add_zero _).symm
      ((congrArg (· + u i y.2) (smul_zero _)).trans (zero_add _)).symm

end Frame

/-! ### The rotation of the frame -/

/-- The rotation by the angle of `d` in the plane of the first vector and the normal `n`. -/
def normalRotation (d : ℂ) (n : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![d.re, d.im * n 0, d.im * n 1, d.im * n 2;
    -(d.im * n 0), 1 + (d.re - 1) * n 0 * n 0, (d.re - 1) * n 0 * n 1, (d.re - 1) * n 0 * n 2;
    -(d.im * n 1), (d.re - 1) * n 1 * n 0, 1 + (d.re - 1) * n 1 * n 1, (d.re - 1) * n 1 * n 2;
    -(d.im * n 2), (d.re - 1) * n 2 * n 0, (d.re - 1) * n 2 * n 1, 1 + (d.re - 1) * n 2 * n 2]

/-- It is a rotation if `n` has length one. -/
theorem normalRotation_mem {d : ℂ} (hd : d.re ^ 2 + d.im ^ 2 = 1) {n : Fin 3 → ℝ}
    (hn : ∑ i, n i * n i = 1) : normalRotation d n ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  rw [Fin.sum_univ_three] at hn
  constructor
  · ext i k
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases k <;> simp [normalRotation]
    · linear_combination d.im ^ 2 * hn + hd
    · linear_combination d.im * (d.re - 1) * n 0 * hn
    · linear_combination d.im * (d.re - 1) * n 1 * hn
    · linear_combination d.im * (d.re - 1) * n 2 * hn
    · linear_combination d.im * (d.re - 1) * n 0 * hn
    · linear_combination n 0 * n 0 * hd + (d.re - 1) ^ 2 * n 0 * n 0 * hn
    · linear_combination n 0 * n 1 * hd + (d.re - 1) ^ 2 * n 0 * n 1 * hn
    · linear_combination n 0 * n 2 * hd + (d.re - 1) ^ 2 * n 0 * n 2 * hn
    · linear_combination d.im * (d.re - 1) * n 1 * hn
    · linear_combination n 1 * n 0 * hd + (d.re - 1) ^ 2 * n 1 * n 0 * hn
    · linear_combination n 1 * n 1 * hd + (d.re - 1) ^ 2 * n 1 * n 1 * hn
    · linear_combination n 1 * n 2 * hd + (d.re - 1) ^ 2 * n 1 * n 2 * hn
    · linear_combination d.im * (d.re - 1) * n 2 * hn
    · linear_combination n 2 * n 0 * hd + (d.re - 1) ^ 2 * n 2 * n 0 * hn
    · linear_combination n 2 * n 1 * hd + (d.re - 1) ^ 2 * n 2 * n 1 * hn
    · linear_combination n 2 * n 2 * hd + (d.re - 1) ^ 2 * n 2 * n 2 * hn
  · rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, normalRotation]
    linear_combination (n 0 * n 0 + n 1 * n 1 + n 2 * n 2) * hd + (1 - d.re) * hn

theorem normalRotation_zero_succ (d : ℂ) (n : Fin 3 → ℝ) (j : Fin 3) :
    normalRotation d n 0 j.succ = d.im * n j := by
  fin_cases j <;> rfl

theorem normalRotation_succ_zero (d : ℂ) (n : Fin 3 → ℝ) (i : Fin 3) :
    normalRotation d n i.succ 0 = -(d.im * n i) := by
  fin_cases i <;> rfl

theorem normalRotation_succ_succ (d : ℂ) (n : Fin 3 → ℝ) (i j : Fin 3) :
    normalRotation d n i.succ j.succ = (if i = j then 1 else 0) + (d.re - 1) * n i * n j := by
  fin_cases i <;> fin_cases j <;> simp [normalRotation]

section Rotation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {R : Type*} [TopologicalSpace R] [ChartedSpace H' R]
  [IsManifold J ∞ R] {p c : Fin 2 → (z : P) → TangentSpace I z} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace J r}

/-- A rotation of the frame of the first factor rotates the frame of the product. -/
theorem IsStableFrame.stableFrame_eq (hn : IsStableFrame J n u) {d : ℂ} {w : P × R}
    (h0 : c 0 w.1 = d.re • p 0 w.1 + d.im • p 1 w.1)
    (h1 : c 1 w.1 = -d.im • p 0 w.1 + d.re • p 1 w.1) (i : Fin 4) :
    stableFrame c n u i w =
      ∑ j, normalRotation d (fun i => n i w.2) i j • stableFrame p n u j w := by
  have h := hn.sum_mul_self w.2
  have h2 : ∀ (c : ℝ) (v : Fin 3 → E'), ∑ i, n i w.2 • v i = 0 → ∑ i, (c * n i w.2) • v i = 0 :=
    fun c v hv => by simp only [mul_smul, ← Finset.smul_sum, hv, smul_zero]
  rw [sum_smul_stableFrame]
  refine Fin.cases (Prod.ext ?_ ?_) (fun i => Prod.ext ?_ ?_) i
  · have h3 : ∑ j : Fin 3, normalRotation d (fun i => n i w.2) 0 j.succ * n j w.2 = d.im := by
      simp only [normalRotation_zero_succ, mul_assoc, ← Finset.mul_sum]
      rw [h, mul_one]
    exact h0.trans (congrArg (fun x : ℝ => (d.re • p 0 w.1 + x • p 1 w.1 : E)) h3.symm)
  · simp only [normalRotation_zero_succ]
    exact (h2 _ _ (hn.sum_smul w.2)).symm
  · have h3 : ∑ j : Fin 3, normalRotation d (fun i => n i w.2) i.succ j.succ * n j w.2 =
        d.re * n i w.2 := by
      simp only [normalRotation_succ_succ, add_mul, Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum]
      rw [h]
      simp
      ring
    refine Eq.trans (congrArg (fun v : E => n i w.2 • v) h1) (Eq.trans ?_ (congrArg₂
      (fun x y : ℝ => (x • p 0 w.1 + y • p 1 w.1 : E))
        (normalRotation_succ_zero d (fun i => n i w.2) i) h3).symm)
    have h4 : ∀ a b : E, n i w.2 • (-d.im • a + d.re • b) =
      -(d.im * n i w.2) • a + (d.re * n i w.2) • b := fun a b => by module
    exact h4 _ _
  · have h3 : ∀ v : Fin 3 → E', ∑ i, n i w.2 • v i = 0 →
        ∑ j : Fin 3, normalRotation d (fun i => n i w.2) i.succ j.succ • v j = v i := fun v hv => by
      simp only [normalRotation_succ_succ, add_smul, Finset.sum_add_distrib, h2 _ v hv]
      simp
    exact (h3 _ (hn.sum_smul w.2)).symm

end Rotation

/-! ### The ends of the product -/

section Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {R : Type*} [TopologicalSpace R] [ChartedSpace H R]
  {n : Fin 3 → R → ℝ} {u : Fin 3 → (r : R) → TangentSpace J r}

/-- The coordinates of one end of the product. -/
def productEnd (k : Fin 3) (p : ℝ × Circle × R) : pants × R := (pantsEnd k (p.1, p.2.1), p.2.2)

theorem contMDiffAt_productEnd (k : Fin 3) {p : ℝ × Circle × R} (hp : 0 < p.1) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod J)) (𝓘(ℝ, ℂ).prod J) ∞ (productEnd k) p :=
  ((contMDiffAt_pantsEnd k (p := (p.1, p.2.1)) hp).comp p
    (contMDiffAt_fst.prodMk (contMDiffAt_fst.comp p contMDiffAt_snd))).prodMk
      (contMDiffAt_snd.comp p contMDiffAt_snd)

variable [IsManifold J ∞ R]

/-- **The frame in the coordinates.** -/
theorem mfderiv_productEnd (hn : IsStableFrame J n u) (k : Fin 3) {p : ℝ × Circle × R}
    (hp : 0 < p.1) (i : Fin 4) :
    mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 1).prod J)) (𝓘(ℝ, ℂ).prod J) (productEnd k) p
        (cylinderFrame (circleSliceFrame n u) i p) =
      ∑ j, normalRotation (endDirection k p.2.1) (fun i => n i p.2.2) i j •
        stableFrame pantsFrame n u j (productEnd k p) := by
  have key : ∀ (a b : ℝ) (w : E), (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 1).prod J)) (𝓘(ℝ, ℂ).prod J)
      (productEnd k) p ((a, (b • turnField p.2.1, w)) : ℝ × EuclideanSpace ℝ (Fin 1) × E) : ℂ × E) =
        ((pantsScale (pantsEnd k (p.1, p.2.1)) *
          (endDirection k p.2.1 * (a + b * Complex.I)) : ℂ), w) := fun a b w => by
    have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod J)) (𝓘(ℝ, ℝ).prod (𝓡 1))
        (fun p : ℝ × Circle × R => (p.1, p.2.1)) p _ :=
      (hasMFDerivAt_fst p).prodMk ((hasMFDerivAt_fst p.2).comp p (hasMFDerivAt_snd p))
    have h2 := ((contMDiffAt_pantsEnd k (p := (p.1, p.2.1)) hp).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp p h1
    have h3 : HasMFDerivAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod J)) (𝓘(ℝ, ℂ).prod J) (productEnd k) p _ :=
      h2.prodMk ((hasMFDerivAt_snd p.2).comp p (hasMFDerivAt_snd p))
    rw [h3.mfderiv]
    exact Prod.ext (mfderiv_pantsEnd k (p := (p.1, p.2.1)) hp a b) rfl
  set d := endDirection k p.2.1
  set s := pantsScale (pantsEnd k (p.1, p.2.1))
  let c : Fin 2 → (z : pants) → TangentSpace 𝓘(ℝ, ℂ) z := fun i _ =>
    (s * (d * ![1, Complex.I] i) : ℂ)
  have h1 : ∀ x y : ℝ, x • s • (![1, Complex.I] 0 : ℂ) + y • s • (![1, Complex.I] 1 : ℂ) =
      s * (x + y * Complex.I) := fun x y => by
    simp only [Complex.real_smul]
    simp
    ring
  have h2 : (s * (d * ![1, Complex.I] 0) : ℂ) = s * (d.re + d.im * Complex.I) := by simp
  have h3 : (s * (d * ![1, Complex.I] 1) : ℂ) = s * ((-d.im : ℝ) + d.re * Complex.I) :=
    congrArg _ (by apply Complex.ext <;> simp)
  refine Eq.trans ?_ (hn.stableFrame_eq (c := c) (p := pantsFrame) (w := productEnd k p)
    (h2.trans (h1 _ _).symm) (h3.trans (h1 _ _).symm) i)
  refine Fin.cases ?_ (fun i => ?_) i
  · refine (Eq.trans ?_ (key 1 0 0)).trans (Prod.ext ?_ rfl)
    · exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 1).prod J)) (𝓘(ℝ, ℂ).prod J) (productEnd k) p)
        (Prod.ext rfl (Prod.ext (zero_smul ℝ _).symm rfl))
    · have h4 : (s * (d * ((1 : ℝ) + (0 : ℝ) * Complex.I)) : ℂ) = s * (d * ![1, Complex.I] 0) := by
        simp
      exact h4
  · refine (key 0 (n i p.2.2) (u i p.2.2)).trans (Prod.ext ?_ rfl)
    have h4 : (s * (d * ((0 : ℝ) + n i p.2.2 * Complex.I)) : ℂ) =
        n i p.2.2 • (s * (d * ![1, Complex.I] 1) : ℂ) := by
      simp
      ring
    exact h4

end Tube

end FurtherProofs.PropertyP
