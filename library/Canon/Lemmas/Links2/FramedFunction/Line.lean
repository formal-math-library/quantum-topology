import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.Links2.FramedFunction.Coordinates
import Canon.Lemmas.Links2.FramedFunction.Frame
import Canon.Lemmas.Links2.Morse.NormalForm

/-!
# Framed critical points on the line

The frames of the critical points of a function of one variable are conditions on its derivatives.
Such a function may be read on the Euclidean space of dimension one.
-/

open HigherBord
open scoped ContDiff Manifold Topology

namespace Published2.FramedFunction

section Frame

variable {h : ℝ → ℝ} {t : ℝ}

/-- Frames of non-degenerate critical points on the line. -/
theorem isFramedMorsePoint_real_iff (hd : DifferentiableAt ℝ h t) {j : ℕ} (u : Fin j → ℝ) :
    IsFramedMorsePoint 𝓘(ℝ, ℝ) h t u ↔ deriv h t = 0 ∧
      (0 < deriv (deriv h) t ∧ j = 0 ∨ deriv (deriv h) t < 0 ∧ j = 1 ∧
        ∀ i, u i ^ 2 * deriv (deriv h) t = -2) := by
  have hH (a b : ℝ) : Manifold.chartHessianB 𝓘(ℝ, ℝ) h t a b = a * b * deriv (deriv h) t :=
    Morse.chartHessian_real h t a b
  unfold IsFramedMorsePoint
  rw [Morse.isNondegenerateCriticalPointB_real_iff, and_iff_right hd, and_assoc]
  refine and_congr_right fun _ => ?_
  rcases lt_trichotomy (deriv (deriv h) t) 0 with h2 | h2 | h2
  · have h3 : Manifold.morseIndexB 𝓘(ℝ, ℝ) h t = 1 := by
      rw [Manifold.morseIndex_eq_finrank_of_neg BoundarylessManifold.isInteriorPoint fun u hu => ?_]
      · exact Module.finrank_self ℝ
      · rw [hH]
        exact mul_neg_of_pos_of_neg (mul_self_pos.2 hu) h2
    rw [h3, and_iff_right h2.ne, or_iff_right fun h => h.1.not_gt h2, and_iff_right h2, eq_comm]
    refine and_congr_right fun hj => ?_
    subst hj
    simp [Fin.forall_fin_one, hH, sq]
  · simp [h2]
  · have h3 : Manifold.morseIndexB 𝓘(ℝ, ℝ) h t = 0 :=
      Manifold.morseIndex_eq_zero_of_nonneg fun u => by
        rw [hH]
        exact mul_nonneg (mul_self_nonneg u) h2.le
    rw [h3, and_iff_right h2.ne', or_iff_left fun h => h.1.not_gt h2, and_iff_right h2, eq_comm]
    refine and_iff_left_of_imp fun hj i => ?_
    subst hj
    exact i.elim0

/-- Frames of birth–death singularities on the line. -/
theorem isFramedBirthDeathPoint_real_iff (hh : ContDiff ℝ ∞ h) {j : ℕ} (u : Fin (j + 1) → ℝ) :
    IsFramedBirthDeathPoint 𝓘(ℝ, ℝ) h t u ↔ j = 0 ∧ deriv h t = 0 ∧ deriv (deriv h) t = 0 ∧
      0 < u 0 * deriv (deriv (deriv h)) t := by
  have h3 (w : ℝ) : thirdDerivative 𝓘(ℝ, ℝ) h t w = w ^ 3 * deriv (deriv (deriv h)) t := by
    rw [thirdDerivative_real (hh.of_le (by norm_cast)), iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one]
  have h4 (w : ℝ) :
      w ^ 3 * deriv (deriv (deriv h)) t = w ^ 2 * (w * deriv (deriv (deriv h)) t) := by
    ring
  constructor
  · intro hu
    obtain rfl : j = 0 := by simpa using hu.linearIndependent.fintype_card_le_finrank
    obtain ⟨h1, w, hw, hk, -⟩ := hu.1.exists_ker_eq_span
    refine ⟨rfl, (Morse.isCriticalPoint_real_iff.1 h1).2,
      (Morse.ker_chartHessian_real_eq_span_iff h t hw).1 hk, ?_⟩
    have h5 := hu.2.2.2
    rw [h3, h4] at h5
    exact pos_of_mul_pos_right h5 (sq_nonneg _)
  · rintro ⟨rfl, h1, h2, h5⟩
    have hu : u 0 ≠ 0 := left_ne_zero_of_mul h5.ne'
    have hH (a b : ℝ) : Manifold.chartHessianB 𝓘(ℝ, ℝ) h t a b = 0 := by
      rw [Morse.chartHessian_real, h2, mul_zero]
    have h6 : 0 < thirdDerivative 𝓘(ℝ, ℝ) h t (u 0) := by
      rw [h3, h4]
      positivity
    exact ⟨(BirthDeath.isSingularity_iff (.of_forall fun y => hh.contMDiff y)
      BoundarylessManifold.isInteriorPoint).2
        ⟨Morse.isCriticalPoint_real_iff.2 ⟨hh.contDiffAt.differentiableAt (by simp), h1⟩,
          Manifold.morseIndex_eq_zero_of_nonneg fun a => (hH a a).ge, u 0, hu,
          (Morse.ker_chartHessian_real_eq_span_iff h t hu).2 h2, h6.ne'⟩,
      fun i => i.elim0, fun w => hH _ w, h6⟩

end Frame

section Coordinate

/-- The coordinate of the Euclidean line. -/
noncomputable def lineCoordinate : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

variable {g : EuclideanSpace ℝ (Fin 1) → ℝ} {h : ℝ → ℝ}

/-- The critical points on the Euclidean line are those of the function of the coordinate. -/
theorem fderiv_eq_zero_iff_lineCoordinate (hh : ContDiff ℝ ∞ h)
    (hg : ∀ y, g y = h (lineCoordinate y)) : fderiv ℝ g 0 = 0 ↔ deriv h 0 = 0 := by
  have h1 : HasFDerivAt h (fderiv ℝ h 0) (lineCoordinate 0) :=
    (hh.differentiable (by simp) 0).hasFDerivAt
  rw [show g = h ∘ lineCoordinate from funext hg, (h1.comp 0 lineCoordinate.hasFDerivAt).fderiv,
    ← fderiv_apply_one_eq_deriv]
  refine ⟨fun h2 => by simpa using DFunLike.congr_fun h2 (lineCoordinate.symm 1), fun h2 => ?_⟩
  ext u
  have h3 : fderiv ℝ h 0 (lineCoordinate u • 1) = 0 := by rw [map_smul, h2, smul_zero]
  simpa using h3

/-- Frames of non-degenerate critical points on the Euclidean line. -/
theorem isFramedMorsePoint_lineCoordinate_iff (hh : ContDiff ℝ ∞ h)
    (hg : ∀ y, g y = h (lineCoordinate y)) {j : ℕ} (u : Fin j → EuclideanSpace ℝ (Fin 1)) :
    IsFramedMorsePoint 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) g 0 u ↔ deriv h 0 = 0 ∧
      (0 < deriv (deriv h) 0 ∧ j = 0 ∨ deriv (deriv h) 0 < 0 ∧ j = 1 ∧
        ∀ i, lineCoordinate (u i) ^ 2 * deriv (deriv h) 0 = -2) := by
  refine (isFramedMorsePoint_coord_iff (p := 0)
    (φ := lineCoordinate.toDiffeomorph.toPartialDiffeomorph) (Set.mem_univ _) (fun y _ => hg y)
    hh.contDiffAt u).trans ?_
  rw [mfderiv_eq_fderiv]
  refine (iff_of_eq (congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ =>
    IsFramedMorsePoint 𝓘(ℝ, ℝ) h 0 fun i => L (u i)) lineCoordinate.fderiv)).trans ?_
  exact isFramedMorsePoint_real_iff (hh.differentiable (by simp) 0) _

/-- Frames of birth–death singularities on the Euclidean line. -/
theorem isFramedBirthDeathPoint_lineCoordinate_iff (hh : ContDiff ℝ ∞ h)
    (hg : ∀ y, g y = h (lineCoordinate y)) {j : ℕ} (u : Fin (j + 1) → EuclideanSpace ℝ (Fin 1)) :
    IsFramedBirthDeathPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) g 0 u ↔ j = 0 ∧ deriv h 0 = 0 ∧
      deriv (deriv h) 0 = 0 ∧ 0 < lineCoordinate (u 0) * deriv (deriv (deriv h)) 0 := by
  refine (isFramedBirthDeathPoint_coord_iff (p := 0)
    (φ := lineCoordinate.toDiffeomorph.toPartialDiffeomorph) (Set.mem_univ _) (fun y _ => hg y)
    hh.contDiffAt u).trans ?_
  rw [mfderiv_eq_fderiv]
  refine (iff_of_eq (congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ =>
    IsFramedBirthDeathPoint 𝓘(ℝ, ℝ) h 0 fun i => L (u i)) lineCoordinate.fderiv)).trans ?_
  exact isFramedBirthDeathPoint_real_iff hh _

end Coordinate

section Chart

variable {r d l : ℕ}

/-- The whole space is a family of submanifolds. -/
theorem isSubmersiveOnAt_univ (x : Total r d l) :
    IsSubmersiveOnAt (r + d + l) (Total.toAmbient '' Set.univ) (simplexProj r d l)
      (simplexDirection l) x.toAmbient := by
  have h1 : IsLocalEquation (Total.toAmbient '' Set.univ) x.toAmbient
      fun e => Ambient.simplexSum r d l e - fun _ => 1 := by
    refine isLocalEquation_affine _ _ (Ambient.simplexSum_surjective r d l) isOpen_univ trivial ?_
    rw [Set.image_univ, Total.range_toAmbient]
  refine ⟨⟨x, trivial, rfl⟩, 1, _, ?_, h1, fun e he => h1.simplexProj_mem (Set.mem_univ x) he,
    fun w hw => ⟨(0, 0, w), ?_, rfl⟩⟩
  · rw [finrank_ambient]
    omega
  · rw [fderiv_simplexSum_sub]
    exact (Ambient.simplexSum_eq_zero_iff _).2 hw

/-- The chart of the line at a point. -/
noncomputable def lineChart (x : Total 0 1 l) (y : EuclideanSpace ℝ (Fin 1)) :
    (Fin 0 → ℝ) × (Fin 1 → ℝ) :=
  (0, fun _ => x.2.1 0 + lineCoordinate y)

/-- The chart is smooth. -/
theorem contDiff_lineChart (x : Total 0 1 l) : ContDiff ℝ ∞ (lineChart x) :=
  contDiff_const.prodMk (contDiff_pi.2 fun _ => contDiff_const.add lineCoordinate.contDiff)

/-- The chart begins at the point. -/
theorem lineChart_zero (x : Total 0 1 l) : lineChart x 0 = (x.1, x.2.1) :=
  Prod.ext (Subsingleton.elim _ _) (funext fun i => by simp [lineChart, Fin.fin_one_eq_zero i])

/-- The differential of the chart. -/
theorem fderiv_lineChart (x : Total 0 1 l) (u : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (lineChart x) 0 u = lineCoordinate u • (0, fun _ => 1) := by
  have h1 : HasFDerivAt (lineChart x) ((0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] Fin 0 → ℝ).prod
      (ContinuousLinearMap.pi fun _ => lineCoordinate)) 0 :=
    (hasFDerivAt_const _ _).prodMk
      (hasFDerivAt_pi.2 fun _ => lineCoordinate.hasFDerivAt.const_add (x.2.1 0))
  rw [h1.fderiv]
  exact Prod.ext (smul_zero _).symm (funext fun _ => (mul_one _).symm)

/-- The differential of the chart is injective. -/
theorem injective_fderiv_lineChart (x : Total 0 1 l) :
    Function.Injective (fderiv ℝ (lineChart x) 0) := fun u w h => by
  rw [fderiv_lineChart, fderiv_lineChart] at h
  exact lineCoordinate.injective (by simpa using congrFun (congrArg Prod.snd h) 0)

end Chart

section Example

variable {l : ℕ}

/-- Frames with at most one vector on the line, with the component `a`. -/
noncomputable def lineFrame (a : Total 0 1 l → ℝ) (x : Total 0 1 l) :
    ℕ → (Fin 0 → ℝ) × (Fin 1 → ℝ) :=
  Pi.single 0 (a x • (0, fun _ => 1))

/-- The vectors of a frame with at most one vector. -/
theorem lineFrame_eq_zero_iff {a : Total 0 1 l → ℝ} {x : Total 0 1 l} {i : ℕ} :
    lineFrame a x i = 0 ↔ i = 0 → a x = 0 := by
  unfold lineFrame
  rcases eq_or_ne i 0 with rfl | hi
  · rw [Pi.single_eq_same, smul_eq_zero_iff_left fun h => ?_]
    · simp
    · exact one_ne_zero (congrFun (congrArg Prod.snd h) 0)
  · simp [hi]

/-- The family `x³ - 3 q² x` with the parameter `q`. -/
def cubicFamily (x : Total 0 1 1) : ℝ :=
  x.2.1 0 ^ 3 - 3 * x.2.2.1 0 ^ 2 * x.2.1 0

end Example

end Published2.FramedFunction
