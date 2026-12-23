/-
The three-sphere glued from two framed solid tori.
-/
import Canon.Lemmas.FurtherTheory.BorderedPairing.Framings
import Canon.Lemmas.FurtherTheory.BorderedPairing.Frames
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# The three-sphere from two solid tori

The three-sphere is the union of the solid tori `‖a‖ ≤ ‖b‖` and `‖b‖ ≤ ‖a‖` of its points
`(a, b)`.  They are glued along the torus by exchanging the two angles and changing their signs.

## Main results

* `BorderedFloer.SolidModel.isBorderedGluing_sphere_iff`: the framings of two solid tori for which
  these inclusions glue the three-sphere.
* `BorderedFloer.SolidModel.not_isBorderedGluing_neg_sphere`: with the other orientation of the
  sphere they glue for no framing.
-/

open scoped Manifold ContDiff Real Topology
open Set Complex ComplexConjugate Module BorderedFloer.PlanarBand
open BorderedFloer.PointedMatchedCircle

noncomputable section

namespace BorderedFloer.SolidModel

/-! ### Reflection of the polygon -/

/-- The exchange of the two angles. -/
def exchange : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- It is a reflection of the plane. -/
theorem plane_exchange (w : ℂ) : plane exchange w = I * conj w := by
  apply Complex.ext <;> simp [plane, exchange]

/-- Conjugation of the polygon exchanges the two angles. -/
theorem toAngles_conj (z : ℂ) : toAngles (conj z) = plane exchange (toAngles z) := by
  have hd : squareDir (conj z) = I * conj (squareDir z) := by
    rw [squareDir, squareDir, map_mul, conj_conj, ← exp_conj, map_mul, conj_ofReal, conj_I,
      mul_left_comm]
    congr 1
    refine (congrArg (· * exp (((π / 4 : ℝ) : ℂ) * -I)) exp_pi_div_two_mul_I).symm.trans ?_ |>.symm
    rw [← exp_add]
    congr 1
    push_cast
    ring
  have hn : ∀ w : ℂ, ‖I * conj w‖ = ‖w‖ := fun w => by rw [norm_mul, norm_I, one_mul, norm_conj]
  have hs : ∀ w : ℂ, side (I * conj w) = side w := fun w => by simp [side, max_comm]
  have hr : ∀ (c : ℝ) (w : ℂ), I * conj ((c : ℂ) * w) = (c : ℂ) * (I * conj w) := fun c w => by
    rw [map_mul, conj_ofReal]
    ring
  rw [plane_exchange, toAngles, toAngles, norm_conj, hd]
  split_ifs
  · rw [hr]
  · rw [place, place, hr, hn, reach, reach, hn, hs]

/-- Conjugation of the surface exchanges the two angles of the parametrisation. -/
theorem framed_conj (Z : PointedMatchedCircle 1) (A : Matrix (Fin 2) (Fin 2) ℤ) (x : Z.Surface) :
    framed Z.reverse A (Surface.conj Z x) = framed Z (A * exchange) x := by
  induction x using Quot.ind with
  | mk x =>
    change atAngles 1 (plane A (toAngles (conj (x : ℂ)))) = atAngles 1 (plane _ (toAngles x))
    rw [toAngles_conj, plane_mul]

/-! ### The two solid tori in the sphere -/

/-- The vector with the coordinates of `a` and `b`, depending linearly on a pair. -/
def vector (a b : ℂ × ℂ →L[ℝ] ℂ) : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ((EuclideanSpace.equiv (Fin 4) ℝ).symm : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4)) ∘L
    ContinuousLinearMap.pi ![reCLM ∘L a, imCLM ∘L a, reCLM ∘L b, imCLM ∘L b]

/-- Its coordinates. -/
theorem vector_apply (a b : ℂ × ℂ →L[ℝ] ℂ) (p : ℂ × ℂ) :
    vector a b p = !₂[(a p).re, (a p).im, (b p).re, (b p).im] := by
  ext i
  fin_cases i <;> simp [vector]

/-- The disc coordinate, conjugated. -/
def discPart : ℂ × ℂ →L[ℝ] ℂ := (conjCLE : ℂ →L[ℝ] ℂ) ∘L ContinuousLinearMap.fst ℝ ℂ ℂ

/-- The circle coordinate. -/
def circlePart : ℂ × ℂ →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℂ ℂ

/-- The norm of a vector. -/
theorem norm_vector_sq (a b : ℂ × ℂ →L[ℝ] ℂ) (p : ℂ × ℂ) :
    ‖vector a b p‖ ^ 2 = ‖a p‖ ^ 2 + ‖b p‖ ^ 2 := by
  rw [vector_apply, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp [Fin.sum_univ_four]
  ring

/-- A determinant of four vectors, written out. -/
theorem det_cons (v : EuclideanSpace ℝ (Fin 4)) (w : Fin 3 → EuclideanSpace ℝ (Fin 4)) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (Fin.cons v w) =
      v 0 * (w 0 1 * (w 1 2 * w 2 3 - w 1 3 * w 2 2) - w 0 2 * (w 1 1 * w 2 3 - w 1 3 * w 2 1) +
        w 0 3 * (w 1 1 * w 2 2 - w 1 2 * w 2 1)) -
      v 1 * (w 0 0 * (w 1 2 * w 2 3 - w 1 3 * w 2 2) - w 0 2 * (w 1 0 * w 2 3 - w 1 3 * w 2 0) +
        w 0 3 * (w 1 0 * w 2 2 - w 1 2 * w 2 0)) +
      v 2 * (w 0 0 * (w 1 1 * w 2 3 - w 1 3 * w 2 1) - w 0 1 * (w 1 0 * w 2 3 - w 1 3 * w 2 0) +
        w 0 3 * (w 1 0 * w 2 1 - w 1 1 * w 2 0)) -
      v 3 * (w 0 0 * (w 1 1 * w 2 2 - w 1 2 * w 2 1) - w 0 1 * (w 1 0 * w 2 2 - w 1 2 * w 2 0) +
        w 0 2 * (w 1 0 * w 2 1 - w 1 1 * w 2 0)) := by
  have h : (Fin.cons v w : Fin 4 → EuclideanSpace ℝ (Fin 4)) = ![v, w 0, w 1, w 2] := by
    funext i
    fin_cases i <;> rfl
  rw [h, Basis.det_apply, ← Matrix.det_transpose]
  have hM : ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix ![v, w 0, w 1, w 2]).transpose =
      !![v 0, v 1, v 2, v 3; w 0 0, w 0 1, w 0 2, w 0 3; w 1 0, w 1 1, w 1 2, w 1 3;
        w 2 0, w 2 1, w 2 2, w 2 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  rw [hM, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  ring

section Normalised

variable {L : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)} (hL : ∀ y : SolidModel, L (coe y) ≠ 0)

/-- The map of the solid torus to the sphere given by a linear map without zeros on it. -/
def normalised (y : SolidModel) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨‖L (coe y)‖⁻¹ • L (coe y), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hL y))]⟩

/-- Two such maps agree at points where the vectors have the same direction. -/
theorem normalised_eq_iff {L' : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hL' : ∀ y : SolidModel, L' (coe y) ≠ 0) (y y' : SolidModel) :
    normalised hL y = normalised hL' y' ↔ ∃ c : ℝ, 0 < c ∧ L (coe y) = c • L' (coe y') := by
  have h := norm_pos_iff.2 (hL y)
  have h' := norm_pos_iff.2 (hL' y')
  rw [Subtype.ext_iff]
  change ‖L (coe y)‖⁻¹ • L (coe y) = ‖L' (coe y')‖⁻¹ • L' (coe y') ↔ _
  constructor
  · intro e
    refine ⟨‖L (coe y)‖ * ‖L' (coe y')‖⁻¹, by positivity, ?_⟩
    rw [mul_smul, ← e, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
  · rintro ⟨c, hc, e⟩
    rw [e, norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_right_comm,
      inv_mul_cancel₀ hc.ne', one_mul]

/-- The value in the direction of a vector of the sphere. -/
theorem normalised_eq {y : SolidModel} {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {c : ℝ}
    (hc : 0 < c) (h : L (coe y) = c • (x : EuclideanSpace ℝ (Fin 4))) : normalised hL y = x := by
  refine Subtype.ext ?_
  change ‖L (coe y)‖⁻¹ • L (coe y) = _
  rw [h, norm_smul, Real.norm_of_nonneg hc.le, mem_sphere_zero_iff_norm.1 x.2, mul_one, smul_smul,
    inv_mul_cancel₀ hc.ne', one_smul]

/-- They are smooth. -/
theorem contMDiff_normalised : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (normalised hL) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  refine ContMDiff.codRestrict_sphere (f := fun y => ‖L (coe y)‖⁻¹ • L (coe y)) (fun y => ?_) _
  have h : ContDiffAt ℝ ∞ (fun p => ‖L p‖⁻¹ • L p) (coe y) :=
    ((L.contDiff.contDiffAt.norm ℝ (hL y)).inv (norm_ne_zero_iff.2 (hL y))).smul
      L.contDiff.contDiffAt
  exact h.contMDiffAt.comp y (hasMFDerivAt_coe y).2

/-- They preserve orientation where the vector and the images of the positive frame of the solid
torus are positive. -/
theorem preservesAt_normalised (y : SolidModel)
    (hdet : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons (L (coe y)) fun i =>
        L ((![(I, 0), (1, 0), (0, I * (coe y).2)] : Fin 3 → ℂ × ℂ) i))) :
    orientation.PreservesAt (Manifold.sphereOrientation 3) (normalised hL) y := by
  obtain ⟨b, hb, hbv⟩ := exists_frame y
  refine (Manifold.Orientation.preservesAt_sphere_iff_det_pos finrank_euclideanSpace_fin
    ((contMDiff_normalised hL).mdifferentiableAt (by simp)) _ hb.symm).2 ?_
  have hc := norm_pos_iff.2 (hL y)
  have hn : DifferentiableAt ℝ (fun p => ‖L p‖⁻¹) (coe y) :=
    (L.differentiableAt.norm ℝ (hL y)).inv hc.ne'
  have hd : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun z : SolidModel => ‖L (coe z)‖⁻¹ • L (coe z)) y _ :=
    ((hn.fun_smul L.differentiableAt).hasFDerivAt.hasMFDerivAt).comp y
      (hasMFDerivAt_coe y).1.mdifferentiableAt.hasMFDerivAt
  have hv : ∀ q : ℂ × ℂ, fderiv ℝ (fun p => ‖L p‖⁻¹ • L p) (coe y) q =
      fderiv ℝ (fun p => ‖L p‖⁻¹) (coe y) q • L (coe y) + ‖L (coe y)‖⁻¹ • L q := fun q => by
    rw [fderiv_fun_smul hn L.differentiableAt]
    simp [add_comm]
  refine lt_of_lt_of_eq (mul_pos (pow_pos (inv_pos.2 hc) 4) hdet) ?_
  have hw : (fun j : Fin 3 => (mfderiv (𝓡∂ 3) (𝓡 (3 + 1))
      (fun z => (normalised hL z : EuclideanSpace ℝ (Fin 4))) y
        ((b.reindex (finCongr finrank_euclideanSpace_fin.symm))
          (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm j)) : EuclideanSpace ℝ (Fin 4))) =
      fun j => fderiv ℝ (fun p => ‖L p‖⁻¹) (coe y)
          ((![(I, 0), (1, 0), (0, I * (coe y).2)] : Fin 3 → ℂ × ℂ) j) • L (coe y) +
        ‖L (coe y)‖⁻¹ • L ((![(I, 0), (1, 0), (0, I * (coe y).2)] : Fin 3 → ℂ × ℂ) j) := by
    funext j
    rw [← hv, ← congrFun hbv j]
    change mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun z : SolidModel => ‖L (coe z)‖⁻¹ • L (coe z)) y _ = _
    rw [hd.mfderiv, show Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm j =
      finCongr finrank_euclideanSpace_fin.symm j from rfl, Basis.reindex_apply,
      Equiv.symm_apply_apply]
    rfl
  rw [hw]
  change _ = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
    (Fin.cons (‖L (coe y)‖⁻¹ • L (coe y)) _)
  rw [det_cons, det_cons]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

end Normalised

/-- Positive multiples of vectors, by their complex coordinates. -/
theorem vector_eq_smul_iff (a b a' b' : ℂ × ℂ →L[ℝ] ℂ) (p p' : ℂ × ℂ) (c : ℝ) :
    vector a b p = c • vector a' b' p' ↔ a p = (c : ℂ) * a' p' ∧ b p = (c : ℂ) * b' p' := by
  rw [vector_apply, vector_apply]
  constructor
  · intro h
    have hi := fun i => congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) h
    refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩
    · simpa using hi 0
    · simpa using hi 1
    · simpa using hi 2
    · simpa using hi 3
  · rintro ⟨h, h'⟩
    ext i
    fin_cases i <;> simp [h, h']

/-- The vectors of the first inclusion are not zero. -/
theorem left_ne_zero (y : SolidModel) : vector discPart circlePart (coe y) ≠ 0 := fun h => by
  have := norm_vector_sq discPart circlePart (coe y)
  rw [h, norm_zero, show ‖circlePart (coe y)‖ = 1 from norm_snd y] at this
  nlinarith [sq_nonneg ‖discPart (coe y)‖]

/-- The vectors of the second inclusion are not zero. -/
theorem right_ne_zero (y : SolidModel) : vector circlePart discPart (coe y) ≠ 0 := fun h => by
  have := norm_vector_sq circlePart discPart (coe y)
  rw [h, norm_zero, show ‖circlePart (coe y)‖ = 1 from norm_snd y] at this
  nlinarith [sq_nonneg ‖discPart (coe y)‖]

/-- The solid torus `‖a‖ ≤ ‖b‖` of the sphere: `(w, v)` goes to the direction of `(w̄, v)`. -/
def leftHalf : SolidModel → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  normalised left_ne_zero

/-- The solid torus `‖b‖ ≤ ‖a‖` of the sphere: `(w, v)` goes to the direction of `(v, w̄)`. -/
def rightHalf : SolidModel → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  normalised right_ne_zero

/-- The pair of a point of the solid torus determines it. -/
theorem eq_of_parts {y y' : SolidModel} {c : ℝ} (hc : 0 < c)
    (h : discPart (coe y) = (c : ℂ) * discPart (coe y'))
    (h' : circlePart (coe y) = (c : ℂ) * circlePart (coe y')) : y = y' := by
  have hc1 : c = 1 := by
    have := congrArg norm h'
    rw [norm_mul, norm_real, Real.norm_of_nonneg hc.le,
      show ‖circlePart (coe y)‖ = 1 from norm_snd y,
      show ‖circlePart (coe y')‖ = 1 from norm_snd y', mul_one] at this
    exact this.symm
  rw [hc1, ofReal_one, one_mul] at h h'
  exact isEmbedding_coe.injective (Prod.ext ((starRingEnd ℂ).injective h) h')

/-- The first inclusion is an embedding. -/
theorem isEmbedding_leftHalf : Topology.IsEmbedding leftHalf := by
  refine ((contMDiff_normalised left_ne_zero).continuous.isClosedEmbedding
    fun y y' e => ?_).isEmbedding
  obtain ⟨c, hc, h⟩ := (normalised_eq_iff left_ne_zero left_ne_zero y y').1 e
  obtain ⟨h1, h2⟩ := (vector_eq_smul_iff _ _ _ _ _ _ _).1 h
  exact eq_of_parts hc h1 h2

/-- The second inclusion is an embedding. -/
theorem isEmbedding_rightHalf : Topology.IsEmbedding rightHalf := by
  refine ((contMDiff_normalised right_ne_zero).continuous.isClosedEmbedding fun y y' e =>
    ?_).isEmbedding
  obtain ⟨c, hc, h⟩ := (normalised_eq_iff right_ne_zero right_ne_zero y y').1 e
  obtain ⟨h1, h2⟩ := (vector_eq_smul_iff _ _ _ _ _ _ _).1 h
  exact eq_of_parts hc h2 h1

/-- The two solid tori meet in their boundaries. -/
theorem leftHalf_eq_rightHalf_iff (y y' : SolidModel) : leftHalf y = rightHalf y' ↔
    conj (coe y).1 = (coe y').2 ∧ (coe y).2 = conj (coe y').1 := by
  refine (normalised_eq_iff left_ne_zero right_ne_zero y y').trans ⟨?_, fun ⟨h1, h2⟩ =>
    ⟨1, one_pos, (vector_eq_smul_iff _ _ _ _ _ _ _).2 ⟨?_, ?_⟩⟩⟩
  · rintro ⟨c, hc, h⟩
    obtain ⟨h1, h2⟩ := (vector_eq_smul_iff _ _ _ _ _ _ _).1 h
    change conj (coe y).1 = c * (coe y').2 at h1
    change (coe y).2 = c * conj (coe y').1 at h2
    have e1 := congrArg norm h1
    have e2 := congrArg norm h2
    rw [norm_conj, norm_mul, norm_snd, mul_one, norm_real, Real.norm_of_nonneg hc.le] at e1
    rw [norm_mul, norm_snd, norm_conj, norm_real, Real.norm_of_nonneg hc.le] at e2
    have hc1 : c = 1 := le_antisymm (e1 ▸ norm_fst y) (by nlinarith [norm_fst y'])
    rw [hc1, ofReal_one, one_mul] at h1 h2
    exact ⟨h1, h2⟩
  · rw [ofReal_one, one_mul]
    exact h1
  · rw [ofReal_one, one_mul]
    exact h2

/-- The two solid tori cover the sphere. -/
theorem range_halves : range leftHalf ∪ range rightHalf = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨a, ha⟩ : ∃ a : ℂ,
      a = ⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℂ,
      b = ⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩ := ⟨_, rfl⟩
  have hx : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.1 x.2
    rw [← one_pow 2, ← h, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply, ha, hb]
    simp [Fin.sum_univ_four]
    ring
  have key : ∀ p q : ℂ, ‖p‖ ≤ ‖q‖ → 0 < ‖q‖ → ∃ y : SolidModel,
      discPart (coe y) = ((‖q‖⁻¹ : ℝ) : ℂ) * p ∧ circlePart (coe y) = ((‖q‖⁻¹ : ℝ) : ℂ) * q := by
    intro p q hpq hq
    refine ⟨point (conj (((‖q‖⁻¹ : ℝ) : ℂ) * p), ((‖q‖⁻¹ : ℝ) : ℂ) * q), ?_⟩
    rw [coe_point]
    · exact ⟨conj_conj _, rfl⟩
    · rw [norm_conj, norm_mul, norm_mul, norm_real, norm_inv, norm_norm, inv_mul_le_one₀ hq]
      exact ⟨hpq, inv_mul_cancel₀ hq.ne'⟩
  rcases le_total ‖a‖ ‖b‖ with h | h
  · have hq : 0 < ‖b‖ := (norm_nonneg b).lt_of_ne fun e => by
      rw [← e] at h hx
      nlinarith [norm_nonneg a]
    obtain ⟨y, h1, h2⟩ := key a b h hq
    refine Or.inl ⟨y, normalised_eq _ (inv_pos.2 hq) ?_⟩
    rw [vector_apply, h1, h2]
    ext i
    fin_cases i <;> simp [ha, hb]
  · have hq : 0 < ‖a‖ := (norm_nonneg a).lt_of_ne fun e => by
      rw [← e] at h hx
      nlinarith [norm_nonneg b]
    obtain ⟨y, h1, h2⟩ := key b a h hq
    refine Or.inr ⟨y, normalised_eq _ (inv_pos.2 hq) ?_⟩
    rw [vector_apply, h1, h2]
    ext i
    fin_cases i <;> simp [ha, hb]

/-- Both inclusions preserve orientation. -/
theorem preservesAt_halves (y : SolidModel) :
    orientation.PreservesAt (Manifold.sphereOrientation 3) leftHalf y ∧
      orientation.PreservesAt (Manifold.sphereOrientation 3) rightHalf y := by
  have hv : (coe y).2.re * (coe y).2.re + (coe y).2.im * (coe y).2.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, norm_snd, one_pow]
  constructor
  · refine preservesAt_normalised left_ne_zero y ?_
    rw [det_cons]
    simp [vector_apply, discPart, circlePart]
    linarith
  · refine preservesAt_normalised right_ne_zero y ?_
    rw [det_cons]
    simp [vector_apply, discPart, circlePart]
    linarith

/-- On the boundary the identification exchanges the two angles and changes their signs. -/
theorem leftHalf_atAngles_eq_iff (z z' : ℂ) :
    leftHalf (atAngles 1 z) = rightHalf (atAngles 1 z') ↔
      atAngles 1 z = atAngles 1 (-plane exchange z') := by
  have hc : ∀ x : ℝ, conj (exp ((x : ℂ) * I)) = exp (((-x : ℝ) : ℂ) * I) := fun x => by
    rw [← exp_conj]
    simp
  have hre : (-plane exchange z').re = -z'.im := by simp [plane, exchange]
  have him : (-plane exchange z').im = -z'.re := by simp [plane, exchange]
  rw [leftHalf_eq_rightHalf_iff, coe_atAngles (by norm_num), coe_atAngles (by norm_num),
    atAngles_eq_iff one_pos le_rfl one_pos le_rfl, hre, him]
  simp only [ofReal_one, one_mul, true_and]
  refine and_congr ?_ (by rw [hc])
  rw [← (starRingEnd ℂ).injective.eq_iff, conj_conj, hc]

/-- Integer matrices with the same action on the boundary are equal. -/
theorem eq_of_atAngles_plane {C D : Matrix (Fin 2) (Fin 2) ℤ}
    (h : ∀ w, side w ≤ π → atAngles 1 (plane C w) = atAngles 1 (plane D w)) : C = D := by
  have hu : ∀ u v m : ℤ, (u : ℝ) = v + m * (2 * π) → u = v := fun u v m e => by
    rcases eq_or_ne m 0 with rfl | hm
    · simpa using e
    · refine absurd ⟨(u - v) / (2 * m), ?_⟩ irrational_pi
      push_cast
      field_simp
      linarith
  have hπ := Real.pi_gt_three
  obtain ⟨m, n, h1, h2⟩ := (atAngles_one_eq_iff _ _).1 (h 1 (by simp [side]; linarith))
  obtain ⟨m', n', h3, h4⟩ := (atAngles_one_eq_iff _ _).1 (h I (by simp [side]; linarith))
  simp only [plane, one_re, one_im, I_re, I_im, mul_one, mul_zero, add_zero, zero_add]
    at h1 h2 h3 h4
  ext i j
  fin_cases i <;> fin_cases j
  · exact hu _ _ _ h1
  · exact hu _ _ _ h3
  · exact hu _ _ _ h2
  · exact hu _ _ _ h4

/-- **The three-sphere glued from two framed solid tori**, for the framings that correspond under
the identification of the boundaries, and for no others. -/
theorem isBorderedGluing_sphere_iff (Z : PointedMatchedCircle 1) {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A.det = 1) (hB : B.det = 1) :
    IsBorderedGluing (Z := Z) orientation (framed Z.reverse A) orientation (framed Z B)
      (Manifold.sphereOrientation 3) leftHalf rightHalf ↔ A * exchange = -(exchange * B) := by
  have hneg : ∀ z : ℂ, plane (-(exchange * B)) z = -plane exchange (plane B z) := fun z => by
    rw [← plane_mul]
    apply Complex.ext <;> simp [plane] <;> ring
  constructor
  · intro h
    refine eq_of_atAngles_plane fun w hw => ?_
    obtain ⟨z, hz, rfl⟩ := exists_toAngles hw
    have h' := (h.eq_iff _ _).2 ⟨Surface.mk ⟨z, mem_closedBall_zero_iff.2 hz⟩, rfl, rfl⟩
    rw [framed_conj] at h'
    rw [hneg]
    exact (leftHalf_atAngles_eq_iff _ _).1 h'
  · intro h
    refine ⟨⟨(isBorderedManifold_framed_iff _ (hA ▸ isUnit_one)).2 hA,
      (isBorderedManifold_framed_iff _ (hB ▸ isUnit_one)).2 hB⟩, inferInstance, inferInstance,
      isEmbedding_leftHalf, isEmbedding_rightHalf, range_halves, fun a b => ⟨fun e => ?_, ?_⟩,
      fun a _ => ⟨contMDiff_normalised left_ne_zero a, (preservesAt_halves a).1⟩,
      fun a _ => ⟨contMDiff_normalised right_ne_zero a, (preservesAt_halves a).2⟩⟩
    · obtain ⟨e1, e2⟩ := (leftHalf_eq_rightHalf_iff a b).1 e
      have hb : b ∈ range (framed Z B) := by
        rw [range_framed Z (hB ▸ isUnit_one), boundary_eq]
        change ‖(coe b).1‖ = 1
        rw [← norm_conj, ← e2, norm_snd]
      have ha : ‖(coe a).1‖ = 1 := by rw [← norm_conj, e1, norm_snd]
      obtain ⟨x, rfl⟩ := hb
      refine ⟨x, ?_, rfl⟩
      rw [framed_conj, h]
      induction x using Quot.ind with
      | mk x =>
        obtain ⟨-, h2⟩ := angles_spec a
        rw [ha] at h2
        change a = atAngles 1 (plane (-(exchange * B)) (toAngles x))
        rw [hneg, ← h2]
        rw [← h2] at e
        exact (leftHalf_atAngles_eq_iff _ _).1 e
    · rintro ⟨x, rfl, rfl⟩
      rw [framed_conj, h]
      induction x using Quot.ind with
      | mk x =>
        refine (leftHalf_atAngles_eq_iff _ _).2 ?_
        rw [hneg]

/-- With the other orientation of the sphere the two solid tori glue for no framing. -/
theorem not_isBorderedGluing_neg_sphere (Z : PointedMatchedCircle 1)
    (φ : Z.reverse.Surface → SolidModel) (φ' : Z.Surface → SolidModel) :
    ¬ IsBorderedGluing orientation φ orientation φ' (-Manifold.sphereOrientation 3)
      leftHalf rightHalf := fun h =>
  (preservesAt_halves (point (0, 1))).1.not_neg (h.left_interior _ ((isInteriorPoint_iff _).2 (by
    rw [coe_point (by simp)]
    simp))).2

end BorderedFloer.SolidModel
