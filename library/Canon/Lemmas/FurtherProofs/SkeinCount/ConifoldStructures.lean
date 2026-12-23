/-
Almost complex structures on embedded copies of the resolved conifold.
-/
import Canon.Geometry.Manifold.AlmostComplex
import Canon.Lemmas.Geometry.Conifold.ChartForms
import Canon.Lemmas.Geometry.Conifold.StandardForm
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldManifold
import Canon.Lemmas.FurtherProofs.SkeinCount.EmbeddedField

/-!
# Almost complex structures on the resolved conifold

Besides the complex structure there are two families of almost complex structures: those stretched
along the complex lines through the zero section, which are compatible with the Kähler form, and
those sheared in the fibres, which are tamed but not compatible.

## Main results

* `SkeinCount.exists_isAlmostComplexStructure`: families of complex structures on the tangent
  spaces of the resolved conifold give almost complex structures on its copies.
* `SkeinCount.exists_stretched`, `SkeinCount.stretch_symplectic`, `SkeinCount.stretch_pos`.
* `SkeinCount.exists_sheared`, `SkeinCount.shear_pos`.
-/

open Set Function
open scoped Manifold ContDiff Topology Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace SkeinCount

open ConifoldTransition

section Linear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (b : V →L[ℝ] V →L[ℝ] ℝ)
  (C : V →L[ℝ] V) (R S : V) (p : ℝ)

/-- The complex structure `C`, stretched by the factor `1 + p * b R (C R)` on the plane of `R`. -/
def stretch : V →L[ℝ] V :=
  C + p • ((b R).comp C).smulRight (C R) +
    (p * (1 + p * b R (C R))⁻¹) • (b R).smulRight R

/-- The complex structure `C`, conjugated by the transvection in the direction `R` that the
covector of `S` gives. -/
def shear : V →L[ℝ] V :=
  C + p • ((b S).comp C).smulRight R - p • (b S).smulRight (C R)

/-- The part of `W` that is Hermitian orthogonal to `R`, times the square of the length of `R`. -/
def normalPart (W : V) : V :=
  b R (C R) • W - b R (C W) • R - b R W • C R

/-- The values of the stretched structure. -/
theorem stretch_apply (v : V) : stretch b C R p v = C v + (p * b R (C v)) • C R +
    (p * (1 + p * b R (C R))⁻¹ * b R v) • R := by
  simp [stretch, smul_smul]

/-- The values of the sheared structure. -/
theorem shear_apply (v : V) :
    shear b C R S p v = C v + (p * b S (C v)) • R - (p * b S v) • C R := by
  simp [shear, smul_smul]

variable {b C R S p} {T : Set V} (hR : R ∈ T) (hT : ∀ v ∈ T, C v ∈ T) (hC : ∀ v ∈ T, C (C v) = -v)
  (hb : ∀ v ∈ T, ∀ w ∈ T, b (C v) (C w) = b v w) (halt : ∀ v w, b v w = -b w v)
  (hadd : ∀ v ∈ T, ∀ w ∈ T, ∀ a : ℝ, v + a • w ∈ T) (hpos : ∀ v ∈ T, v ≠ 0 → 0 < b v (C v))

include hR hC halt in
/-- The normal part of `W` is orthogonal to `R` and to `C R`. -/
theorem apply_normalPart (W : V) :
    b R (normalPart b C R W) = 0 ∧ b R (C (normalPart b C R W)) = 0 := by
  have h0 : b R R = 0 := by linarith [halt R R]
  constructor <;> simp only [normalPart, map_sub, map_smul, hC R hR, map_neg, h0, smul_eq_mul] <;>
    ring

include hR hT hC hb halt hadd hpos in
/-- The inequality of Cauchy and Schwarz for a Hermitian form. -/
theorem sq_add_sq_le {v : V} (hv : v ∈ T) :
    b R v ^ 2 + b R (C v) ^ 2 ≤ b R (C R) * b v (C v) := by
  rcases eq_or_ne R 0 with rfl | hR0
  · simp
  have hh := hpos R hR hR0
  have h0 : b R R = 0 := by linarith [halt R R]
  have h1 : b (C R) (C R) = 0 := by linarith [halt (C R) (C R)]
  have hvR : b v (C R) = b R (C v) := by
    rw [← hb v hv (C R) (hT R hR), hC R hR, map_neg, halt, neg_neg]
  set u := v + (-(b R v / b R (C R))) • C R + (-(b R (C v) / b R (C R))) • R with hu
  have huT : u ∈ T := hadd _ (hadd v hv _ (hT R hR) _) R hR _
  have h2 : 0 ≤ b u (C u) := by
    rcases eq_or_ne u 0 with h | h
    · simp [h]
    · exact (hpos u huT h).le
  simp only [hu, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hC R hR, map_neg,
    hb R hR v hv, halt v R, halt (C R) R, h0, h1, hvR] at h2
  field_simp at h2
  nlinarith

include hR hC halt in
/-- The stretched structure has the square `-1`. -/
theorem stretch_stretch (hp : 1 + p * b R (C R) ≠ 0) {v : V} (hv : v ∈ T) :
    stretch b C R p (stretch b C R p v) = -v := by
  have h0 : b R R = 0 := by linarith [halt R R]
  have hk := mul_inv_cancel₀ hp
  simp only [stretch_apply, map_add, map_smul, hC v hv, hC R hR, map_neg, h0]
  set h := b R (C R)
  set k := (1 + p * h)⁻¹
  match_scalars
  · ring
  · linear_combination p * b R v * hk
  · linear_combination p * b R (C v) * hk

include hR hb halt in
/-- The stretched structure preserves the form. -/
theorem stretch_symplectic (hp : 1 + p * b R (C R) ≠ 0) {v w : V} (hv : v ∈ T) (hw : w ∈ T) :
    b (stretch b C R p v) (stretch b C R p w) = b v w := by
  have h0 : b R R = 0 := by linarith [halt R R]
  have h1 : b (C R) (C R) = 0 := by linarith [halt (C R) (C R)]
  have hk := mul_inv_cancel₀ hp
  simp only [stretch_apply, map_add, map_smul, smul_eq_mul, add_apply, smul_apply,
    hb v hv w hw, hb v hv R hR, hb R hR w hw, h0, h1, halt (C v) R, halt (C R) R, halt v R]
  set h := b R (C R)
  set k := (1 + p * h)⁻¹
  linear_combination p * (b R (C w) * b R v - b R (C v) * b R w) * hk

include hR hT hC hb halt hadd hpos in
/-- The stretched structure is tame. -/
theorem stretch_pos (hp : 0 ≤ p) {v : V} (hv : v ∈ T) (hv0 : v ≠ 0) :
    0 < b v (stretch b C R p v) := by
  have hN := hpos v hv hv0
  have hvR : b v (C R) = b R (C v) := by
    rw [← hb v hv (C R) (hT R hR), hC R hR, map_neg, halt, neg_neg]
  have hh : 0 ≤ b R (C R) := by
    rcases eq_or_ne R 0 with rfl | h
    · simp
    · exact (hpos R hR h).le
  have hcs := sq_add_sq_le hR hT hC hb halt hadd hpos hv
  rw [stretch_apply, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hvR, halt v R]
  have hk : 0 < 1 + p * b R (C R) := by positivity
  have h2 : p * (1 + p * b R (C R))⁻¹ * b R v * b R v < b v (C v) := by
    rw [mul_assoc, mul_assoc, mul_left_comm, inv_mul_lt_iff₀ hk]
    nlinarith [sq_nonneg (b R (C v))]
  nlinarith [mul_nonneg hp (sq_nonneg (b R (C v)))]

include hR hC in
/-- The sheared structure has the square `-1`. -/
theorem shear_shear (h0 : b S R = 0) (h1 : b S (C R) = 0) {v : V} (hv : v ∈ T) :
    shear b C R S p (shear b C R S p v) = -v := by
  simp only [shear_apply, map_add, map_sub, map_smul, hC v hv, hC R hR, map_neg, h0, h1]
  module

include hR hT hC hb halt hadd hpos in
/-- A structure that is not sheared too much is tame. -/
theorem shear_pos (hS : S ∈ T) (hp : p ^ 2 * (b S (C S) * b R (C R)) < 1) {v : V} (hv : v ∈ T)
    (hv0 : v ≠ 0) : 0 < b v (shear b C R S p v) := by
  have hN := hpos v hv hv0
  have hvR : b v (C R) = b R (C v) := by
    rw [← hb v hv (C R) (hT R hR), hC R hR, map_neg, halt, neg_neg]
  have h1 := sq_add_sq_le hR hT hC hb halt hadd hpos hv
  have h2 := sq_add_sq_le hS hT hC hb halt hadd hpos hv
  rw [shear_apply, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hvR, halt v R]
  set Y := b S (C v) * b R v + b S v * b R (C v) with hY
  have h3 : Y ^ 2 ≤ (b S v ^ 2 + b S (C v) ^ 2) * (b R v ^ 2 + b R (C v) ^ 2) := by
    nlinarith [sq_nonneg (b S v * b R v - b S (C v) * b R (C v))]
  have h4 : Y ^ 2 ≤ (b S (C S) * b R (C R)) * b v (C v) ^ 2 :=
    h3.trans ((mul_le_mul h2 h1 (by positivity) (le_trans (by positivity) h2)).trans_eq (by ring))
  have h5 : (p * Y) ^ 2 < b v (C v) ^ 2 := by
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg p), pow_pos hN 2]
  have h6 := abs_lt_of_sq_lt_sq h5 hN.le
  nlinarith [abs_lt.1 h6]

end Linear

/-- The vector space of the coordinates of the resolved conifold. -/
abbrev Coord : Type := (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)

/-- The complex structure at a point, as a linear map. -/
def complexLinear (y : Coord) : Coord →L[ℝ] Coord :=
  LinearMap.toContinuousLinearMap
    { toFun := complexStructure y
      map_add' := fun u v => by simp [complexStructure]
      map_smul' := fun c v => by simp [complexStructure, smul_comm Complex.I c] }

/-- The values of the complex structure. -/
theorem complexLinear_apply (y v : Coord) : complexLinear y v = complexStructure y v := rfl

/-- The complex structure is smooth. -/
theorem contDiff_complexLinear : ContDiff ℝ ∞ complexLinear := by
  refine contDiff_clm_apply_iff.2 fun v => ?_
  simp only [complexLinear_apply, complexStructure, cross_apply]
  refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) contDiff_const
  fin_cases i <;> simp <;> fun_prop

/-- A two-form at a point, as a bilinear map. -/
def pairing (η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ) (y : Coord) : Coord →L[ℝ] Coord →L[ℝ] ℝ :=
  pullbackBilinear (ContinuousLinearMap.id ℝ Coord) (η y)

/-- The bilinear map of a two-form. -/
theorem pairing_apply (η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ) (y v w : Coord) :
    pairing η y v w = η y ![v, w] :=
  pullbackBilinear_apply _ _ _ _

/-- The bilinear map of a smooth two-form is smooth. -/
theorem contDiff_pairing {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (pairing η) :=
  (pullbackBilinear (ContinuousLinearMap.id ℝ Coord)).contDiff.comp hη

/-- The radial vector of the fibre. -/
def radial : Coord →L[ℝ] Coord :=
  (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The radial vector in coordinates. -/
theorem radial_apply (y : Coord) : radial y = (0, y.2) := rfl

/-- The vector of the fibre whose columns are those of the point in the other order. -/
def exchanged : Coord →L[ℝ] Coord :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => (0, fun i j => y.2 i (1 - j))
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp }

/-- A point over the north pole. -/
theorem north_mem (s : ℂ) : ((![0, 0, 1], ![![s, 0], ![0, 0]]) : Coord) ∈ resolvedConifold := by
  rw [mem_resolvedConifold_iff]
  refine ⟨by simp, fun j => ?_⟩
  fin_cases j <;> simp

/-- A point over the north pole that is not on the zero section. -/
theorem north_notMem_zeroSection {s : ℂ} (hs : s ≠ 0) :
    ((![0, 0, 1], ![![s, 0], ![0, 0]]) : Coord) ∉ zeroSection := fun h =>
  hs (congrFun (congrFun h.2 0) 0)

/-- The vectors of the fibre are tangent to the resolved conifold. -/
theorem vertical_mem_tangent {y : Coord} (hy : y ∈ resolvedConifold) {W : Fin 2 → Fin 2 → ℂ}
    (hW : lineProjection y.1 * Matrix.of W = Matrix.of W) :
    ((0, W) : Coord) ∈ resolvedConifoldTangent y := by
  refine ⟨hy, by simp, ?_⟩
  rw [show lineProjectionDeriv 0 = 0 by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lineProjectionDeriv],
    Matrix.zero_mul, zero_add, hW]

/-- The radial vector is tangent to the resolved conifold. -/
theorem radial_mem_tangent {y : Coord} (hy : y ∈ resolvedConifold) :
    radial y ∈ resolvedConifoldTangent y :=
  vertical_mem_tangent hy hy.2

/-- The point with its columns exchanged is a tangent vector of the fibre. -/
theorem exchanged_mem_tangent {y : Coord} (hy : y ∈ resolvedConifold) :
    exchanged y ∈ resolvedConifoldTangent y := by
  refine vertical_mem_tangent hy (Matrix.ext fun i j => ?_)
  simpa [Matrix.mul_apply] using congrFun (congrFun hy.2 i) (1 - j)

section Kahler

variable {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsKahlerForm η) {ψ : Coord → ℝ} {y v w : Coord}

/-- The bilinear map of a two-form is alternating. -/
theorem pairing_swap (η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ) (y v w : Coord) :
    pairing η y v w = -pairing η y w v :=
  pullbackBilinear_antisymm _ _ _ _

/-- On tangent vectors the complex structure has the square `-1`. -/
theorem complexLinear_complexLinear (hv : v ∈ resolvedConifoldTangent y) :
    complexLinear y (complexLinear y v) = -v := by
  refine Prod.ext ?_ (funext fun i => funext fun j => ?_)
  · refine (cross_cross_eq_smul_sub_smul' _ _ _).trans ?_
    rw [hv.2.1, hv.1.1, zero_smul, one_smul, zero_sub]
    rfl
  · simp [complexLinear_apply, complexStructure, ← mul_assoc]

include hη

/-- A Kähler form is preserved by the complex structure. -/
theorem pairing_complexLinear (hv : v ∈ resolvedConifoldTangent y)
    (hw : w ∈ resolvedConifoldTangent y) :
    pairing η y (complexLinear y v) (complexLinear y w) = pairing η y v w := by
  simp only [pairing_apply]
  exact (hη.2 y hv.1).2.1 v hv w hw

/-- A Kähler form is positive on complex lines. -/
theorem pairing_pos (hv : v ∈ resolvedConifoldTangent y) (h0 : v ≠ 0) :
    0 < pairing η y v (complexLinear y v) := by
  rw [pairing_apply]
  exact (hη.2 y hv.1).2.2 v hv h0

/-- A Kähler form is not negative on complex lines. -/
theorem pairing_nonneg (hv : v ∈ resolvedConifoldTangent y) :
    0 ≤ pairing η y v (complexLinear y v) := by
  rcases eq_or_ne v 0 with h | h
  · simp [h]
  · exact (pairing_pos hη hv h).le

omit hη in
/-- The complex structure, stretched by a factor along the complex lines through the zero
section. -/
def stretched (η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ) (ψ : Coord → ℝ) (y : Coord) :
    Coord →L[ℝ] Coord :=
  stretch (pairing η y) (complexLinear y) (radial y) (ψ y)

/-- The stretched structure is tame at every point. -/
theorem stretched_pos (h0 : 0 ≤ ψ y) (hv : v ∈ resolvedConifoldTangent y) (hv0 : v ≠ 0) :
    0 < pairing η y v (stretched η ψ y v) :=
  stretch_pos (radial_mem_tangent hv.1) (fun _ h => complexStructure_mem_tangent h)
    (fun _ h => complexLinear_complexLinear h) (fun _ h _ h' => pairing_complexLinear hη h h')
    (pairing_swap η y) (fun _ h _ h' => add_smul_mem_tangent h h') (fun _ h => pairing_pos hη h)
    h0 hv hv0

/-- The factor by which the structure is stretched is not zero. -/
theorem stretched_factor_ne_zero (h0 : 0 ≤ ψ y) (hy : y ∈ resolvedConifold) :
    1 + ψ y * pairing η y (radial y) (complexLinear y (radial y)) ≠ 0 := by
  have := mul_nonneg h0 (pairing_nonneg hη (radial_mem_tangent hy))
  positivity

/-- The stretched structure preserves the Kähler form. -/
theorem pairing_stretched (h0 : 0 ≤ ψ y) (hv : v ∈ resolvedConifoldTangent y)
    (hw : w ∈ resolvedConifoldTangent y) :
    pairing η y (stretched η ψ y v) (stretched η ψ y w) = pairing η y v w :=
  stretch_symplectic (radial_mem_tangent hv.1) (fun _ h _ h' => pairing_complexLinear hη h h')
    (pairing_swap η y) (stretched_factor_ne_zero hη h0 hv.1) hv hw

/-- The stretched structure is smooth where the factor is. -/
theorem contDiffAt_stretched (hψ : ContDiffAt ℝ ∞ ψ y) (h0 : 0 ≤ ψ y) (hy : y ∈ resolvedConifold) :
    ContDiffAt ℝ ∞ (stretched η ψ) y := by
  have hb := (contDiff_pairing hη.1).contDiffAt (x := y)
  have hC := contDiff_complexLinear.contDiffAt (x := y)
  have hR := radial.contDiff.contDiffAt (x := y) (n := ∞)
  have hbR := hb.clm_apply hR
  have hCR := hC.clm_apply hR
  exact (hC.add (hψ.smul ((hbR.clm_comp hC).smulRight hCR))).add (((hψ.mul ((contDiffAt_const.add
    (hψ.mul (hbR.clm_apply hCR))).inv (stretched_factor_ne_zero hη h0 hy)))).smul
      (hbR.smulRight hR))

omit hη in
/-- The direction in which the sheared structures are sheared: the point with its columns in the
other order, made orthogonal to the point. -/
def normal (η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ) (y : Coord) : Coord :=
  normalPart (pairing η y) (complexLinear y) (radial y) (exchanged y)

omit hη in
/-- The complex structure, sheared in the fibres. -/
def sheared (η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ) (ψ : Coord → ℝ) (y : Coord) : Coord →L[ℝ] Coord :=
  shear (pairing η y) (complexLinear y) (radial y) (normal η y) (ψ y *
    (1 + pairing η y (normal η y) (complexLinear y (normal η y)) *
      pairing η y (radial y) (complexLinear y (radial y)))⁻¹)

omit hη in
/-- The direction of the shear is a tangent vector. -/
theorem normal_mem_tangent (η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ) (hy : y ∈ resolvedConifold) :
    normal η y ∈ resolvedConifoldTangent y := by
  have hR := radial_mem_tangent hy
  have h := add_smul_mem_tangent (add_smul_mem_tangent (add_smul_mem_tangent hR
    (exchanged_mem_tangent hy) (pairing η y (radial y) (complexLinear y (radial y)))) hR
    (-1 - pairing η y (radial y) (complexLinear y (exchanged y)))) (complexStructure_mem_tangent hR)
    (-pairing η y (radial y) (exchanged y))
  convert h using 1
  simp only [normal, normalPart, complexLinear_apply]
  module

/-- The direction of the shear is orthogonal to the complex line of the radial vector. -/
theorem pairing_normal (hy : y ∈ resolvedConifold) : pairing η y (normal η y) (radial y) = 0 ∧
    pairing η y (normal η y) (complexLinear y (radial y)) = 0 := by
  have hR := radial_mem_tangent hy
  obtain ⟨h0, h1⟩ := apply_normalPart hR (fun _ h => complexLinear_complexLinear h)
    (pairing_swap η y) (exchanged y)
  refine ⟨(pairing_swap η y _ _).trans (by rw [normal, h0, neg_zero]), ?_⟩
  have h2 := pairing_complexLinear hη (complexStructure_mem_tangent hR) (normal_mem_tangent η hy)
  rw [← complexLinear_apply, complexLinear_complexLinear hR, map_neg, neg_apply, normal, h1,
    neg_zero] at h2
  rw [pairing_swap, normal, ← h2, neg_zero]

/-- The sheared structure is tame at every point. -/
theorem sheared_pos (h0 : 0 ≤ ψ y) (h1 : ψ y ≤ 1) (hv : v ∈ resolvedConifoldTangent y)
    (hv0 : v ≠ 0) : 0 < pairing η y v (sheared η ψ y v) := by
  refine shear_pos (radial_mem_tangent hv.1) (fun _ h => complexStructure_mem_tangent h)
    (fun _ h => complexLinear_complexLinear h) (fun _ h _ h' => pairing_complexLinear hη h h')
    (pairing_swap η y) (fun _ h _ h' => add_smul_mem_tangent h h') (fun _ h => pairing_pos hη h)
    (normal_mem_tangent η hv.1) ?_ hv hv0
  have hs := mul_nonneg (pairing_nonneg hη (normal_mem_tangent η hv.1))
    (pairing_nonneg hη (radial_mem_tangent hv.1))
  set a := pairing η y (normal η y) (complexLinear y (normal η y)) *
    pairing η y (radial y) (complexLinear y (radial y))
  rw [mul_pow, inv_pow, mul_right_comm, mul_inv_lt_iff₀ (by positivity)]
  nlinarith [mul_le_one₀ h1 h0 h1, mul_nonneg hs (sub_nonneg.2 (mul_le_one₀ h1 h0 h1))]

/-- The sheared structure is smooth where the factor is. -/
theorem contDiffAt_sheared (hψ : ContDiffAt ℝ ∞ ψ y) (hy : y ∈ resolvedConifold) :
    ContDiffAt ℝ ∞ (sheared η ψ) y := by
  have hb := (contDiff_pairing hη.1).contDiffAt (x := y)
  have hC := contDiff_complexLinear.contDiffAt (x := y)
  have hR := radial.contDiff.contDiffAt (x := y) (n := ∞)
  have hW := exchanged.contDiff.contDiffAt (x := y) (n := ∞)
  have hbR := hb.clm_apply hR
  have hCR := hC.clm_apply hR
  have hS : ContDiffAt ℝ ∞ (normal η) y := (((hbR.clm_apply hCR).smul hW).sub
    ((hbR.clm_apply (hC.clm_apply hW)).smul hR)).sub ((hbR.clm_apply hW).smul hCR)
  have hbS := hb.clm_apply hS
  have h0 := mul_nonneg (pairing_nonneg hη (normal_mem_tangent η hy))
    (pairing_nonneg hη (radial_mem_tangent hy))
  have hp := hψ.mul ((contDiffAt_const.add ((hbS.clm_apply (hC.clm_apply hS)).mul
    (hbR.clm_apply hCR))).inv (by positivity : (1 : ℝ) + _ ≠ 0))
  exact (hC.add (hp.smul ((hbS.clm_comp hC).smulRight hR))).sub (hp.smul (hbS.smulRight hCR))

end Kahler

section Radial

variable {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} {ψ : Coord → ℝ}

/-- The factor by which the stretched structure turns the radial vector. -/
theorem stretched_radial (η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ) (ψ : Coord → ℝ) (y : Coord) :
    stretched η ψ y (radial y) = (1 + ψ y * pairing η y (radial y) (complexLinear y (radial y))) •
      complexLinear y (radial y) := by
  have h0 : pairing η y (radial y) (radial y) = 0 := by
    linarith [pairing_swap η y (radial y) (radial y)]
  rw [stretched, stretch_apply, h0, mul_zero, zero_smul, add_zero, add_smul, one_smul]

/-- Where the factor vanishes nothing is stretched. -/
theorem stretched_of_eq_zero {y : Coord} (h : ψ y = 0) (v : Coord) :
    stretched η ψ y v = complexStructure y v := by
  rw [stretched, stretch_apply, h]
  simp [complexLinear_apply]

/-- Where the factor vanishes nothing is sheared. -/
theorem sheared_of_eq_zero {y : Coord} (h : ψ y = 0) (v : Coord) :
    sheared η ψ y v = complexStructure y v := by
  rw [sheared, shear_apply, h]
  simp [complexLinear_apply]

/-- Off the zero section the radial vector is not zero. -/
theorem radial_ne_zero {y : Coord} (hy : y ∈ resolvedConifold) (h0 : y ∉ zeroSection) :
    radial y ≠ 0 := fun h => h0 ⟨hy, congrArg Prod.snd h⟩

/-- Off the zero section the stretched structure differs from the complex structure. -/
theorem stretched_ne (hη : IsKahlerForm η) {y : Coord} (hψ : 0 < ψ y) (hy : y ∈ resolvedConifold)
    (h0 : y ∉ zeroSection) :
    stretched η ψ y (radial y) ≠ complexStructure y (radial y) := fun h => by
  have hp := pairing_pos hη (radial_mem_tangent hy) (radial_ne_zero hy h0)
  rw [stretched_radial, add_smul, one_smul, ← complexLinear_apply, add_eq_left] at h
  rw [(smul_eq_zero.1 h).resolve_left (by positivity), map_zero] at hp
  exact hp.false

/-- Where the shear is not trivial the sheared structure is not compatible with the Kähler form. -/
theorem pairing_sheared_ne (hη : IsKahlerForm η) {y : Coord} (hψ : 0 < ψ y)
    (hy : y ∈ resolvedConifold) (h0 : radial y ≠ 0) (h1 : normal η y ≠ 0) :
    pairing η y (sheared η ψ y (radial y)) (sheared η ψ y (normal η y)) ≠
      pairing η y (radial y) (normal η y) := by
  have hR := radial_mem_tangent hy
  have hN := normal_mem_tangent η hy
  have h2 := pairing_pos hη hR h0
  have h3 := pairing_pos hη hN h1
  have h4 : pairing η y (normal η y) (normal η y) = 0 := by
    linarith [pairing_swap η y (normal η y) (normal η y)]
  rw [sheared, shear_apply, shear_apply, (pairing_normal hη hy).1, (pairing_normal hη hy).2, h4]
  simp only [mul_zero, zero_smul, add_zero, sub_zero, map_add, map_smul, smul_eq_mul,
    pairing_complexLinear hη hR hN, pairing_swap η y (complexLinear y (radial y)) (radial y)]
  rw [ne_eq, add_eq_left, mul_neg, neg_eq_zero]
  positivity

/-- At a point of the first column the shear is not trivial. -/
theorem normal_ne_zero (hη : IsKahlerForm η) :
    normal η ((![0, 0, 1], ![![1, 0], ![0, 0]]) : Coord) ≠ 0 := fun h => by
  have hy := north_mem 1
  have h2 := pairing_pos hη (radial_mem_tangent hy)
    (radial_ne_zero hy (north_notMem_zeroSection one_ne_zero))
  have h3 := congrFun (congrFun (congrArg Prod.snd h) 0) 1
  have e1 : (exchanged ((![0, 0, 1], ![![1, 0], ![0, 0]]) : Coord)).2 0 1 = 1 := by simp [exchanged]
  have e2 : (radial ((![0, 0, 1], ![![1, 0], ![0, 0]]) : Coord)).2 0 1 = 0 := rfl
  have e3 : (complexLinear ((![0, 0, 1], ![![1, 0], ![0, 0]]) : Coord)
      (radial (![0, 0, 1], ![![1, 0], ![0, 0]]))).2 0 1 = 0 := mul_zero _
  simp only [normal, normalPart, Prod.snd_sub, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, e1, e2,
    e3, smul_zero, sub_zero, Prod.snd_zero, Pi.zero_apply, Complex.real_smul, mul_one] at h3
  exact h2.ne' (Complex.ofReal_eq_zero.1 h3)

/-- The radial flow is complex linear. -/
theorem complexLinear_flow (s : ℝ) (y v : Coord) :
    complexLinear (conifoldFlow s y) (conifoldFlow s v) = conifoldFlow s (complexLinear y v) :=
  Prod.ext rfl (smul_comm _ _ _)

/-- Half of the square of the length of the matrix. -/
def level (y : Coord) : ℝ :=
  1 / 2 * ∑ i, ∑ j, Complex.normSq (y.2 i j)

open ResolvedConifoldTest in
/-- The standard form on the radial vector and another one. -/
theorem pairing_standardForm (c : ℝ) (y v : Coord) :
    pairing (standardForm c) y (radial y) v =
      1 / 2 * ∑ i, ∑ j, ((y.2 i j).re * (v.2 i j).im - (v.2 i j).re * (y.2 i j).im) := by
  rw [pairing_apply, standardForm, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, coneForm_apply, areaForm_apply]
  simp [radial_apply]

open ResolvedConifoldTest in
/-- The area of the radial vector and its multiple by `i` is the level. -/
theorem pairing_radial (c : ℝ) (y : Coord) :
    pairing (standardForm c) y (radial y) (complexLinear y (radial y)) = level y := by
  rw [pairing_standardForm]
  simp [level, complexLinear_apply, complexStructure, radial_apply, Complex.normSq_apply]

open ResolvedConifoldTest in
/-- The radial flow multiplies the form with the radial vector by `e ^ s`. -/
theorem pairing_flow (c s : ℝ) (y v : Coord) :
    pairing (standardForm c) (conifoldFlow s y) (radial (conifoldFlow s y)) (conifoldFlow s v) =
      Real.exp s * pairing (standardForm c) y (radial y) v := by
  have h : Real.exp s = Real.exp (s / 2) * Real.exp (s / 2) := by
    rw [← Real.exp_add, add_halves]
  rw [pairing_standardForm, pairing_standardForm, h]
  simp only [conifoldFlow]
  generalize Real.exp (s / 2) = r
  simp [Fin.sum_univ_two]
  ring

open ResolvedConifoldTest in
/-- A stretched structure commutes with the radial flow where the length of the stretched plane
stays constant. -/
theorem stretched_flow (c : ℝ) {s : ℝ} {y : Coord} (hψ : ψ (conifoldFlow s y) = Real.exp (-s) * ψ y)
    (v : Coord) : stretched (standardForm c) ψ (conifoldFlow s y) (conifoldFlow s v) =
      conifoldFlow s (stretched (standardForm c) ψ y v) := by
  have hadd : ∀ u w : Coord, conifoldFlow s (u + w) = conifoldFlow s u + conifoldFlow s w :=
    fun u w => Prod.ext rfl (smul_add _ _ _)
  have hsmul : ∀ (a : ℝ) (u : Coord), conifoldFlow s (a • u) = a • conifoldFlow s u := fun a u =>
    Prod.ext rfl (smul_comm _ _ _)
  have hR : radial (conifoldFlow s y) = conifoldFlow s (radial y) := rfl
  have he : ∀ a, Real.exp (-s) * ψ y * (Real.exp s * a) = ψ y * a := fun a => by
    rw [mul_mul_mul_comm, mul_comm (ψ y), ← mul_assoc, ← Real.exp_add]
    simp [mul_comm]
  rw [stretched, stretched, stretch_apply, stretch_apply, complexLinear_flow, pairing_flow, hψ, he,
    hR, complexLinear_flow, ← hR, pairing_flow, he, hadd, hadd, hsmul, hsmul, pairing_flow, ← hR]
  congr 2
  rw [Real.exp_neg]
  field_simp

/-- The level is smooth. -/
theorem contDiff_level : ContDiff ℝ ∞ level := by
  have h : ∀ i j, ContDiff ℝ ∞ fun y : Coord => Complex.normSq (y.2 i j) := fun i j => by
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.comp (by fun_prop)).mul (Complex.reCLM.contDiff.comp
      (by fun_prop))).add ((Complex.imCLM.contDiff.comp (by fun_prop)).mul
      (Complex.imCLM.contDiff.comp (by fun_prop)))
  exact contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ => h i j)

/-- The level is not negative. -/
theorem level_nonneg (y : Coord) : 0 ≤ level y :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Complex.normSq_nonneg _)

/-- The radial flow multiplies the level by `e ^ s`. -/
theorem level_flow (s : ℝ) (y : Coord) : level (conifoldFlow s y) = Real.exp s * level y := by
  have h : Real.exp s = Real.exp (s / 2) * Real.exp (s / 2) := by
    rw [← Real.exp_add, add_halves]
  rw [h]
  simp only [level, conifoldFlow]
  generalize Real.exp (s / 2) = r
  simp [Fin.sum_univ_two, Complex.normSq_apply]
  ring

open ResolvedConifoldTest in
/-- The structure that stretches by a constant multiple of the level is not cylindrical. -/
theorem stretched_one_flow_ne {c : ℝ} (hη : IsKahlerForm (standardForm c)) {y : Coord}
    (hy : y ∈ resolvedConifold) (h0 : y ∉ zeroSection) {s : ℝ} (hs : 0 < s) :
    stretched (standardForm c) 1 (conifoldFlow s y) (radial (conifoldFlow s y)) ≠
      conifoldFlow s (stretched (standardForm c) 1 y (radial y)) := fun h => by
  have h1 := pairing_pos hη (radial_mem_tangent hy) (radial_ne_zero hy h0)
  have hsmul : ∀ (a : ℝ) (u : Coord), conifoldFlow s (a • u) = a • conifoldFlow s u := fun a u =>
    Prod.ext rfl (smul_comm _ _ _)
  rw [stretched_radial, stretched_radial, hsmul, ← complexLinear_flow, pairing_radial,
    pairing_radial, level_flow] at h
  rw [pairing_radial] at h1
  have h2 := congrArg (pairing (standardForm c) (conifoldFlow s y) (radial (conifoldFlow s y))) h
  have hR : conifoldFlow s (radial y) = radial (conifoldFlow s y) := rfl
  rw [hR, map_smul, map_smul, pairing_radial, level_flow] at h2
  have h3 := Real.one_lt_exp_iff.2 hs
  have h4 := mul_right_cancel₀ (by positivity) h2
  simp only [Pi.one_apply, one_mul, add_right_inj] at h4
  nlinarith

/-- The first component of a point has norm at most one. -/
theorem norm_fst_le_one {y : Coord} (hy : y ∈ resolvedConifold) : ‖y.1‖ ≤ 1 := by
  have h1 := hy.1
  simp only [dotProduct, Fin.sum_univ_three] at h1
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one]
  fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (y.1 0), mul_self_nonneg (y.1 1),
    mul_self_nonneg (y.1 2)]

/-- The radial flow leads away from the large balls. -/
theorem flow_notMem_closedBall {r : ℝ} (hr : 1 ≤ r) {y : Coord} (hy : y ∈ resolvedConifold)
    (h : y ∉ Metric.closedBall 0 r) {s : ℝ} (hs : 0 ≤ s) :
    conifoldFlow s y ∉ Metric.closedBall 0 r := by
  simp only [mem_closedBall_zero_iff, not_le, Prod.norm_def, lt_max_iff] at h ⊢
  refine Or.inr ((h.resolve_left fun h1 =>
    absurd (h1.trans_le (norm_fst_le_one hy)) (not_lt.2 hr)).trans_le ?_)
  rw [conifoldFlow, norm_smul, Real.norm_eq_abs, Real.abs_exp]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))

/-- The radial flow preserves the resolved conifold. -/
theorem flow_mem {y : Coord} (hy : y ∈ resolvedConifold) (s : ℝ) :
    conifoldFlow s y ∈ resolvedConifold :=
  ⟨hy.1, (Matrix.mul_smul _ (Real.exp (s / 2)) _).trans (congrArg _ hy.2)⟩

/-- The radial flow for the time `-s` undoes the one for `s`. -/
theorem flow_neg_flow (s : ℝ) (y : Coord) : conifoldFlow (-s) (conifoldFlow s y) = y :=
  Prod.ext rfl (by simp [conifoldFlow, smul_smul, ← Real.exp_add, neg_div])

/-- The flow lines off the zero section leave every ball. -/
theorem exists_flow_notMem {y : Coord} (h0 : y.2 ≠ 0) (r : ℝ) :
    ∃ s ≥ 0, conifoldFlow s y ∉ Metric.closedBall 0 r := by
  have hy := norm_pos_iff.2 h0
  refine ⟨2 * (|r| / ‖y.2‖), by positivity, fun h => ?_⟩
  have h1 := (norm_snd_le _).trans (mem_closedBall_zero_iff.1 h)
  rw [conifoldFlow, norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_div_cancel_left₀ _ two_ne_zero]
    at h1
  have h2 := mul_lt_mul_of_pos_right
    ((lt_add_one _).trans_le (Real.add_one_le_exp (|r| / ‖y.2‖))) hy
  rw [div_mul_cancel₀ _ hy.ne'] at h2
  linarith [le_abs_self r]

/-- Far from the zero section the level is at least two. -/
theorem two_le_level {y : Coord} (hy : y ∈ resolvedConifold) (h : y ∉ Metric.closedBall 0 2) :
    2 ≤ level y := by
  by_contra! hl
  refine h (mem_closedBall_zero_iff.2 (max_le ((norm_fst_le_one hy).trans one_le_two)
    ((pi_norm_le_iff_of_nonneg two_pos.le).2 fun i => (pi_norm_le_iff_of_nonneg two_pos.le).2
      fun j => ?_)))
  have h1 : Complex.normSq (y.2 i j) ≤ ∑ i, ∑ j, Complex.normSq (y.2 i j) :=
    (Finset.single_le_sum (f := fun j => Complex.normSq (y.2 i j))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, Complex.normSq (y.2 i j))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i))
  rw [level] at hl
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (y.2 i j)]

/-- A factor that stretches the planes of the radial vectors to twice their size far from the zero
section, and not at all near it. -/
def outerFactor (y : Coord) : ℝ :=
  Real.smoothTransition (level y - 1) / level y

/-- The outer factor is smooth. -/
theorem contDiff_outerFactor : ContDiff ℝ ∞ outerFactor := contDiff_iff_contDiffAt.2 fun y => by
  rcases lt_or_ge (level y) 1 with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [contDiff_level.continuous.continuousAt.eventually_lt_const h] with z hz
    rw [outerFactor, Real.smoothTransition.zero_of_nonpos (by linarith), zero_div]
  · exact ((Real.smoothTransition.contDiff.comp
      (contDiff_level.sub contDiff_const)).contDiffAt.div contDiff_level.contDiffAt (by positivity))

/-- The outer factor is not negative. -/
theorem outerFactor_nonneg (y : Coord) : 0 ≤ outerFactor y :=
  div_nonneg (Real.smoothTransition.nonneg _) (level_nonneg y)

/-- Far from the zero section the radial flow divides the outer factor by `e ^ s`. -/
theorem outerFactor_flow {s : ℝ} (hs : 0 ≤ s) {y : Coord} (hy : 2 ≤ level y) :
    outerFactor (conifoldFlow s y) = Real.exp (-s) * outerFactor y := by
  have h : 2 ≤ Real.exp s * level y := by nlinarith [Real.one_le_exp hs]
  rw [outerFactor, outerFactor, level_flow, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), Real.exp_neg]
  field_simp

/-- A bump function at a point. -/
def bump (y : Coord) : ContDiffBump y :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- The bump function at a point is positive there. -/
theorem bump_pos (y : Coord) : 0 < bump y y :=
  (bump y).pos_of_mem_ball (Metric.mem_ball_self (bump y).rOut_pos)

/-- The bump function at a point vanishes outside a ball about the origin. -/
theorem bump_eq_zero {y z : Coord} (h : z ∉ Metric.closedBall 0 (‖y‖ + 2)) : bump y z = 0 :=
  (bump y).zero_of_le_dist (by
    rw [mem_closedBall_zero_iff, not_le] at h
    rw [dist_eq_norm]
    show (2 : ℝ) ≤ _
    linarith [norm_sub_norm_le z y])

end Radial

section Embedded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold)

include he hr

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A bounded part of an embedded copy is compact. -/
theorem isCompact_preimage_closedBall (r : ℝ) : IsCompact (e ⁻¹' Metric.closedBall 0 r) := by
  have hc : IsClosed (range e) := by
    rw [hr, show resolvedConifold = {y : Coord | (y.1, y.2) ∈ resolvedConifold} from rfl]
    simp only [mem_resolvedConifold_iff]
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_iInter fun j =>
      (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  exact (Topology.IsClosedEmbedding.mk he.isEmbedding hc).isCompact_preimage
    (isCompact_closedBall 0 r)

/-- There is a tangent vector that is not zero. -/
theorem exists_ne_zero : ∃ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 := by
  obtain ⟨x, hx⟩ := hr.ge (north_mem 1)
  obtain ⟨v, hv⟩ := (range_mfderiv_eq he hr x).ge (radial_mem_tangent (hx ▸ north_mem 1))
  refine ⟨x, v, fun h0 => ?_⟩
  rw [h0, map_zero, hx] at hv
  exact radial_ne_zero (north_mem 1) (north_notMem_zeroSection one_ne_zero) hv.symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The radial flow preserves an endomorphism field outside a compact set if it preserves the field
in the coordinates outside a ball. -/
theorem exists_isCompact_of {A : Coord → Coord →L[ℝ] Coord}
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {K : Set X}
    (hK : IsCompact K) (hA : ∀ x ∉ K, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v) =
      A (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v)) {r : ℝ}
    (h : ∀ y ∈ resolvedConifold, y ∉ Metric.closedBall 0 r → ∀ s ≥ 0, ∀ v,
      A (conifoldFlow s y) (conifoldFlow s v) = conifoldFlow s (A y v)) :
    ∃ K, IsCompact K ∧ ∀ x ∉ K, ∀ s ≥ 0, ∀ y, e y = conifoldFlow s (e x) → ∀ v w,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e y w =
          conifoldFlow s (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v) →
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e y (J y w) =
          conifoldFlow s (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v)) := by
  obtain ⟨q, hq⟩ := (hK.image he.isEmbedding.continuous).isBounded.subset_closedBall 0
  refine ⟨_, isCompact_preimage_closedBall he hr (max (max r q) 1), fun x hx s hs y hy v w hw => ?_⟩
  have hm := hr.le (mem_range_self x)
  have hout : ∀ z, e z ∉ Metric.closedBall 0 (max (max r q) 1) → z ∉ K := fun z hz hzK =>
    hz (Metric.closedBall_subset_closedBall ((le_max_right r q).trans (le_max_left _ 1))
      (hq (mem_image_of_mem e hzK)))
  have hxr : e x ∉ Metric.closedBall 0 r := fun h1 =>
    hx (Metric.closedBall_subset_closedBall ((le_max_left r q).trans (le_max_left _ 1)) h1)
  exact (hA y (hout y (hy ▸ flow_notMem_closedBall (le_max_right _ 1) hm hx hs)) w).trans
    (((congrArg₂ (fun a => A a) hy hw).trans (h _ hm hxr s hs _)).trans
      (congrArg (conifoldFlow s) (hA x (hout x hx) v)).symm)

/-- A smooth family of complex structures on the tangent spaces of the resolved conifold gives an
almost complex structure on each embedded copy. -/
theorem exists_isAlmostComplexStructure {A : Coord → Coord →L[ℝ] Coord}
    (hA : ∀ y ∈ resolvedConifold, ContDiffAt ℝ ∞ A y)
    (hT : ∀ y, ∀ v ∈ resolvedConifoldTangent y, A y v ∈ resolvedConifoldTangent y)
    (h2 : ∀ y, ∀ v ∈ resolvedConifoldTangent y, A y (A y v) = -v) :
    ∃ J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      IsAlmostComplexStructure J ∧ ∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v) =
        A (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v) := by
  have hd := he.isImmersion.injective_mfderiv (by simp)
  have hm : ∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v ∈ resolvedConifoldTangent (e x) := fun x v =>
    (range_mfderiv_eq he hr x).le (mem_range_self v)
  obtain ⟨J, hJ⟩ := exists_endomorphismField hd (fun x => A (e x)) fun x v =>
    (range_mfderiv_eq he hr x).ge (hT _ _ (hm x v))
  refine ⟨J, ⟨fun x => ContinuousLinearMap.ext fun v => hd x ?_,
    contMDiff_endomorphismField he.contMDiff hd (fun x => ?_) hJ⟩, hJ⟩
  · exact (hJ x (J x v)).trans ((congrArg (A (e x)) (hJ x v)).trans ((h2 _ _ (hm x v)).trans
      (map_neg _ _).symm))
  · exact ContMDiffAt.comp x (hA _ (hr ▸ mem_range_self x)).contMDiffAt (he.contMDiff x)

variable {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsKahlerForm η) {σ : SymplecticForm 𝓘(ℝ, E) X}
  (hσ : ∀ x v w, σ.toFun x ![v, w] = η (e x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v,
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x w])
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {A : Coord → Coord →L[ℝ] Coord}

include hσ

/-- A structure that is tame in the coordinates is tame. -/
theorem pos_of (hA : ∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v) =
      A (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v))
    (hpos : ∀ y, ∀ v ∈ resolvedConifoldTangent y, v ≠ 0 → 0 < pairing η y v (A y v)) :
    ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < σ.toFun x ![v, J x v] := fun x v hv => by
  have hd := he.isImmersion.injective_mfderiv (by simp) x
  have hm := (range_mfderiv_eq he hr x).le (mem_range_self v)
  rw [hσ]
  refine (hpos _ _ hm fun h0 => hv (hd (h0.trans (map_zero _).symm))).trans_eq
    ((pairing_apply η (e x) _ _).trans ?_)
  exact congrArg (fun a => η (e x) ![_, a]) (hA x v).symm

/-- A structure that is compatible in the coordinates is compatible. -/
theorem apply_eq_of (hA : ∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v) =
      A (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v))
    (hinv : ∀ y, ∀ v ∈ resolvedConifoldTangent y, ∀ w ∈ resolvedConifoldTangent y,
      pairing η y (A y v) (A y w) = pairing η y v w) (x : X) (v w : TangentSpace 𝓘(ℝ, E) x) :
    σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w] := by
  have hm := fun v => (range_mfderiv_eq he hr x).le (mem_range_self v)
  rw [hσ, hσ]
  refine (congrArg₂ (fun a b => η (e x) ![a, b]) (hA x v) (hA x w)).trans
    ((pairing_apply η (e x) _ _).symm.trans ((hinv _ _ (hm v) _ (hm w)).trans ?_))
  exact pairing_apply η (e x) _ _

include hη

/-- The complex structure of the resolved conifold, on an embedded copy. -/
theorem exists_complexStructure :
    ∃ J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      IsAlmostComplexStructure J ∧ σ.IsTamed J ∧
        (∀ x v w, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w]) ∧
        ∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v) =
          complexStructure (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v) := by
  obtain ⟨J, hJ, hA⟩ := exists_isAlmostComplexStructure he hr (A := complexLinear)
    (fun y _ => contDiff_complexLinear.contDiffAt) (fun y v hv => complexStructure_mem_tangent hv)
    fun y v hv => complexLinear_complexLinear hv
  exact ⟨J, hJ, ⟨hJ, pos_of he hr hσ hA fun y v hv => pairing_pos hη hv⟩,
    apply_eq_of he hr hσ hA fun y v hv w hw => pairing_complexLinear hη hv hw, hA⟩

/-- The opposite of the symplectic form does not tame the complex structure. -/
theorem not_isTamed_neg {τ : SymplecticForm 𝓘(ℝ, E) X} (hτ : ∀ x, τ.toFun x = -σ.toFun x)
    (hJ : ∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v) =
      complexStructure (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v)) : ¬ τ.IsTamed J := fun h => by
  obtain ⟨x, v, hv⟩ := exists_ne_zero he hr
  have h1 := h x v hv
  have h2 := pos_of he hr hσ (A := complexLinear) hJ (fun y v hv => pairing_pos hη hv) x v hv
  rw [hτ] at h1
  exact h2.not_gt (neg_pos.1 h1)

/-- **Stretched structures** are compatible with the symplectic form. -/
theorem exists_stretched {ψ : Coord → ℝ} (hψ : ∀ y ∈ resolvedConifold, ContDiffAt ℝ ∞ ψ y)
    (h0 : ∀ y ∈ resolvedConifold, 0 ≤ ψ y) :
    ∃ J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      IsAlmostComplexStructure J ∧ σ.IsTamed J ∧
        (∀ x v w, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w]) ∧
        ∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v) =
          stretched η ψ (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v) := by
  obtain ⟨J, hJ, hA⟩ := exists_isAlmostComplexStructure he hr (A := stretched η ψ)
    (fun y hy => contDiffAt_stretched hη (hψ y hy) (h0 y hy) hy) (fun y v hv => by
      rw [stretched, stretch_apply]
      exact add_smul_mem_tangent (add_smul_mem_tangent (complexStructure_mem_tangent hv)
        (complexStructure_mem_tangent (radial_mem_tangent hv.1)) _) (radial_mem_tangent hv.1) _)
    fun y v hv => stretch_stretch (radial_mem_tangent hv.1)
      (fun _ h => complexLinear_complexLinear h) (pairing_swap η y)
      (stretched_factor_ne_zero hη (h0 y hv.1) hv.1) hv
  exact ⟨J, hJ, ⟨hJ, pos_of he hr hσ hA fun y v hv => stretched_pos hη (h0 y hv.1) hv⟩,
    apply_eq_of he hr hσ hA fun y v hv w hw => pairing_stretched hη (h0 y hv.1) hv hw, hA⟩

/-- **Sheared structures** are tamed by the symplectic form. -/
theorem exists_sheared {ψ : Coord → ℝ} (hψ : ∀ y ∈ resolvedConifold, ContDiffAt ℝ ∞ ψ y)
    (h0 : ∀ y ∈ resolvedConifold, 0 ≤ ψ y) (h1 : ∀ y ∈ resolvedConifold, ψ y ≤ 1) :
    ∃ J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      IsAlmostComplexStructure J ∧ σ.IsTamed J ∧
        ∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v) =
          sheared η ψ (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v) := by
  obtain ⟨J, hJ, hA⟩ := exists_isAlmostComplexStructure he hr (A := sheared η ψ)
    (fun y hy => contDiffAt_sheared hη (hψ y hy) hy) (fun y v hv => by
      rw [sheared, shear_apply, sub_eq_add_neg, ← neg_smul]
      exact add_smul_mem_tangent (add_smul_mem_tangent (complexStructure_mem_tangent hv)
        (radial_mem_tangent hv.1) _) (complexStructure_mem_tangent (radial_mem_tangent hv.1)) _)
    fun y v hv => shear_shear (radial_mem_tangent hv.1) (fun _ h => complexLinear_complexLinear h)
      (pairing_normal hη hv.1).1 (pairing_normal hη hv.1).2 hv
  exact ⟨J, hJ, ⟨hJ, pos_of he hr hσ hA fun y v hv =>
    sheared_pos hη (h0 y hv.1) (h1 y hv.1) hv⟩, hA⟩

end Embedded

end SkeinCount
