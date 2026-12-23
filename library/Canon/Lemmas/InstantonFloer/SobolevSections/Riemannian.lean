/-
The norms of a Riemannian metric on a part of the cylinder on the 3-sphere.
-/
import Canon.InstantonFloer.CobordismOperator
import Canon.Lemmas.InstantonFloer.SobolevSections.Separation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# The norms of a Riemannian metric

The pointwise norms of 1-forms and of pairs of a function and a self-dual 2-form are positive
quadratic forms in the value at a point.  So for a Riemannian metric on an open part of `ℝ × S³` the
weighted spaces are vector spaces.

## Main results

* `SingularInstanton.SobolevData.IsRiemannian.isQuadratic_norm`,
  `SingularInstanton.SobolevData.IsRiemannian.isQuadratic_valueNorm`: the two norms.
* `SingularInstanton.posDef_productGram`: product metrics are positive definite.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open MeasureTheory Metric

noncomputable section

namespace SingularInstanton

/-- The four components of a value. -/
def valueComponent (v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) : Fin 4 → ℍ[ℝ] := Fin.cons v.1 v.2

/-- The quadratic form of a matrix on values. -/
def matrixForm (M : Matrix (Fin 4) (Fin 4) ℝ) (v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) : ℝ :=
  ∑ μ, ∑ ν, M μ ν * ⟪valueComponent v μ, valueComponent v ν⟫

/-- The form is positive on non-zero values when the matrix is positive definite. -/
theorem matrixForm_pos {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.PosDef)
    {v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])} (hv : v ≠ 0) : 0 < matrixForm M v := by
  have hsum : matrixForm M v =
      (fun μ => (valueComponent v μ).re) ⬝ᵥ M.mulVec (fun μ => (valueComponent v μ).re) +
        (fun μ => (valueComponent v μ).imI) ⬝ᵥ M.mulVec (fun μ => (valueComponent v μ).imI) +
        (fun μ => (valueComponent v μ).imJ) ⬝ᵥ M.mulVec (fun μ => (valueComponent v μ).imJ) +
        (fun μ => (valueComponent v μ).imK) ⬝ᵥ M.mulVec fun μ => (valueComponent v μ).imK := by
    simp only [matrixForm, inner_eq_components, dotProduct, Matrix.mulVec, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  have h0 : ∀ p : Fin 4 → ℝ, 0 ≤ p ⬝ᵥ M.mulVec p := fun p => by
    have h := hM.posSemidef.dotProduct_mulVec_nonneg p
    rwa [star_trivial] at h
  have h1 : ∀ p : Fin 4 → ℝ, p ≠ 0 → 0 < p ⬝ᵥ M.mulVec p := fun p hp => by
    have h := hM.dotProduct_mulVec_pos hp
    rwa [star_trivial] at h
  have h2 : ∃ μ, valueComponent v μ ≠ 0 := by
    by_contra! h
    exact hv (Prod.ext (h 0) (funext fun a => h a.succ))
  obtain ⟨μ, hμ⟩ := h2
  have a1 := h0 fun μ => (valueComponent v μ).re
  have a2 := h0 fun μ => (valueComponent v μ).imI
  have a3 := h0 fun μ => (valueComponent v μ).imJ
  have a4 := h0 fun μ => (valueComponent v μ).imK
  rw [hsum]
  by_contra! h
  have h3 : ∀ p : Fin 4 → ℝ, p ⬝ᵥ M.mulVec p ≤ 0 → p μ = 0 := fun p hp => by
    by_contra h4
    exact hp.not_gt (h1 p fun h => h4 (congrFun h μ))
  exact hμ (QuaternionAlgebra.ext (h3 (fun μ => (valueComponent v μ).re) (by linarith))
    (h3 (fun μ => (valueComponent v μ).imI) (by linarith))
    (h3 (fun μ => (valueComponent v μ).imJ) (by linarith))
    (h3 (fun μ => (valueComponent v μ).imK) (by linarith)))

theorem matrixForm_smul (M : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    matrixForm M (c • v) = c ^ 2 * matrixForm M v := by
  have h (μ) : valueComponent (c • v) μ = c • valueComponent v μ := by
    refine Fin.cases rfl (fun _ => rfl) μ
  simp only [matrixForm, h, inner_smul_left, inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem matrixForm_nonneg {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.PosDef)
    (v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) : 0 ≤ matrixForm M v := by
  rcases eq_or_ne v 0 with rfl | hv
  · have h := matrixForm_smul M 0 0
    rw [zero_smul] at h
    exact (h.trans (by simp)).ge
  · exact (matrixForm_pos hM hv).le

theorem matrixForm_add_add_sub (M : Matrix (Fin 4) (Fin 4) ℝ) (v w : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    matrixForm M (v + w) + matrixForm M (v - w) = 2 * matrixForm M v + 2 * matrixForm M w := by
  have h (μ) : valueComponent (v + w) μ = valueComponent v μ + valueComponent w μ ∧
      valueComponent (v - w) μ = valueComponent v μ - valueComponent w μ := by
    refine Fin.cases ⟨rfl, rfl⟩ (fun _ => ⟨rfl, rfl⟩) μ
  simp only [matrixForm, h, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The components of a value are continuous. -/
theorem continuous_valueComponent (μ : Fin 4) : Continuous fun v => valueComponent v μ :=
  Fin.cases continuous_fst (fun a => (continuous_apply a).comp continuous_snd) μ

/-- A continuous matrix gives a continuous form. -/
theorem continuousOn_matrixForm {X : Type*} [TopologicalSpace X] {s : Set X}
    {M : X → Matrix (Fin 4) (Fin 4) ℝ} {v : X → ℍ[ℝ] × (Fin 3 → ℍ[ℝ])}
    (hM : ∀ μ ν, ContinuousOn (fun x => M x μ ν) s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x => matrixForm (M x) (v x)) s :=
  continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ => (hM μ ν).mul
    (((continuous_valueComponent μ).comp_continuousOn hv).inner
      ((continuous_valueComponent ν).comp_continuousOn hv))

/-- The form of a matrix of a product. -/
theorem matrixForm_productGram (A : Matrix (Fin 3) (Fin 3) ℝ) (v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    matrixForm (productGram A) v = ‖v.1‖ ^ 2 + ∑ k, ∑ l, A k l * ⟪v.2 k, v.2 l⟫ := by
  simp [matrixForm, valueComponent, productGram, Fin.sum_univ_succ (n := 3)]

/-- **Product metrics** are positive definite. -/
theorem posDef_productGram {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) :
    (productGram A).PosDef := by
  refine .of_dotProduct_mulVec_pos (Matrix.ext fun μ ν => ?_) fun x hx => ?_
  · refine Fin.cases (Fin.cases rfl (fun l => rfl) ν) (fun k => Fin.cases rfl (fun l => ?_) ν) μ
    exact congrFun (congrFun hA.isHermitian k) l
  · have h : star x ⬝ᵥ (productGram A).mulVec x =
        x 0 ^ 2 + (fun k : Fin 3 => x k.succ) ⬝ᵥ A.mulVec fun k => x k.succ := by
      simp [dotProduct, Matrix.mulVec, productGram, Fin.sum_univ_succ (n := 3), sq]
    rw [h]
    by_cases h1 : (fun k : Fin 3 => x k.succ) = 0
    · have h2 : x 0 ≠ 0 := fun h2 => hx (funext fun μ => Fin.cases h2 (congrFun h1) μ)
      rw [h1]
      simpa using pow_pos (abs_pos.2 h2) 2
    · have h2 := hA.dotProduct_mulVec_pos h1
      rw [star_trivial] at h2
      positivity

namespace SobolevData

/-- The part of the cylinder is open, and on it the density and the two norms are those of the
smooth Riemannian metric with the Gram matrix `G`. -/
def IsRiemannian (S : SobolevData) (G : Gram4) : Prop :=
  IsOpen {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ S.slice q.1} ∧
  (∀ t, ∀ x ∈ S.slice t, ‖x‖ = 1 ∧ (G t x).PosDef) ∧
  (∀ μ ν, ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => G q.1 (‖q.2‖⁻¹ • q.2) μ ν)
    {q | ‖q.2‖⁻¹ • q.2 ∈ S.slice q.1}) ∧
  (∀ t x, S.density t x = Real.sqrt (G t x).det) ∧
  (∀ (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)), toQuaternion p.2 ∈ S.slice p.1 →
    S.norm u p.1 (toQuaternion p.2) =
      Real.sqrt (matrixForm (G p.1 (toQuaternion p.2))⁻¹ (valueAt u p))) ∧
  ∀ (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)), toQuaternion p.2 ∈ S.slice p.1 →
    S.valueNorm u p.1 (toQuaternion p.2) =
      Real.sqrt (matrixForm (productGram ((2 / G p.1 (toQuaternion p.2) 0 0) •
        (G p.1 (toQuaternion p.2))⁻¹.submatrix Fin.succ Fin.succ)) (valueAt u p))

variable {S : SobolevData} {N : PairPath → ℝ → ℍ[ℝ] → ℝ}

variable {G : Gram4} (hS : S.IsRiemannian G)
include hS

/-- The metric is continuous on the part. -/
theorem IsRiemannian.continuousOn_gram (μ ν : Fin 4) :
    ContinuousOn (fun q : ℝ × ℍ[ℝ] => G q.1 q.2 μ ν) {q | q.2 ∈ S.slice q.1} := by
  have h : ∀ q ∈ {q : ℝ × ℍ[ℝ] | q.2 ∈ S.slice q.1}, ‖q.2‖⁻¹ • q.2 = q.2 := fun q hq => by
    rw [(hS.2.1 _ _ hq).1, inv_one, one_smul]
  refine ((hS.2.2.1 μ ν).continuousOn.mono fun q hq => ?_).congr fun q hq => ?_
  · exact (congrArg (· ∈ S.slice q.1) (h q hq)).mpr hq
  · simp only [h q hq]

/-- The density of the volume is continuous and positive on the part. -/
theorem IsRiemannian.continuousOn_density :
    ContinuousOn (fun q : ℝ × ℍ[ℝ] => S.density q.1 q.2) {q | q.2 ∈ S.slice q.1} := by
  have hc : ContinuousOn (fun q : ℝ × ℍ[ℝ] => G q.1 q.2) {q | q.2 ∈ S.slice q.1} :=
    continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν => hS.continuousOn_gram μ ν
  exact (Continuous.comp_continuousOn (g := Matrix.det) (Continuous.matrix_det continuous_id)
    hc).sqrt.congr fun q _ => hS.2.2.2.1 q.1 q.2

/-- The inverse of the Gram matrix is continuous on the part. -/
theorem IsRiemannian.continuousOn_gram_inv (μ ν : Fin 4) :
    ContinuousOn (fun q : ℝ × ℍ[ℝ] => (G q.1 q.2)⁻¹ μ ν) {q | q.2 ∈ S.slice q.1} := by
  have hc : ContinuousOn (fun q : ℝ × ℍ[ℝ] => G q.1 q.2) {q | q.2 ∈ S.slice q.1} :=
    continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν => hS.continuousOn_gram μ ν
  have ha : ContinuousOn (fun q : ℝ × ℍ[ℝ] => (G q.1 q.2).adjugate μ ν)
      {q | q.2 ∈ S.slice q.1} :=
    Continuous.comp_continuousOn (g := fun M : Matrix (Fin 4) (Fin 4) ℝ => M.adjugate μ ν)
      ((continuous_apply ν).comp ((continuous_apply μ).comp
        (Continuous.matrix_adjugate continuous_id))) hc
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((Continuous.comp_continuousOn (g := Matrix.det) (Continuous.matrix_det continuous_id)
    hc).inv₀ fun q hq => (hS.2.1 _ _ hq).2.det_pos.ne').mul ha

/-- A pointwise norm that is given by a continuous positive definite matrix is a positive quadratic
form in the value. -/
theorem IsRiemannian.isQuadratic {M : Gram4} (hM : ∀ t, ∀ x ∈ S.slice t, (M t x).PosDef)
    (hc : ∀ μ ν, ContinuousOn (fun q : ℝ × ℍ[ℝ] => M q.1 q.2 μ ν) {q | q.2 ∈ S.slice q.1})
    (hN : ∀ {u w : PairPath} {p}, valueAt u p = valueAt w p →
      N u p.1 (toQuaternion p.2) = N w p.1 (toQuaternion p.2))
    (h0 : ∀ p : ℝ × EuclideanSpace ℝ (Fin 4), N 0 p.1 (toQuaternion p.2) = 0)
    (h : ∀ (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)), toQuaternion p.2 ∈ S.slice p.1 →
      N u p.1 (toQuaternion p.2) =
        Real.sqrt (matrixForm (M p.1 (toQuaternion p.2)) (valueAt u p))) : S.IsQuadratic N := by
  have he : ∀ (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)), toQuaternion p.2 ∈ S.slice p.1 →
      S.energy N u p = S.density p.1 (toQuaternion p.2) *
        matrixForm (M p.1 (toQuaternion p.2)) (valueAt u p) := fun u p hp => by
    rw [energy, h u p hp, Real.sq_sqrt (matrixForm_nonneg (hM _ _ hp) _)]
  have hd := hS.continuousOn_density
  have hd0 : ∀ t x, 0 ≤ S.density t x := fun t x =>
    (Real.sqrt_nonneg _).trans_eq (hS.2.2.2.1 t x).symm
  have hd1 : ∀ t, ∀ x ∈ S.slice t, 0 < S.density t x := fun t x hx =>
    (Real.sqrt_pos.2 (hS.2.1 t x hx).2.det_pos).trans_eq (hS.2.2.2.1 t x).symm
  refine { congr := fun h => by rw [energy, energy, hN h]
           zero := fun p => by rw [energy, h0, zero_pow two_ne_zero, mul_zero]
           nonneg := fun u p _ => mul_nonneg (hd0 _ _) (sq_nonneg _)
           add_le := fun u w p hp => ?_
           smul := fun c u p hp => ?_
           aemeasurable := fun u hu => ?_
           bounds := fun K hK hKV => ?_ }
  · rw [he _ _ hp, he _ _ hp, he _ _ hp, valueAt_add, Pi.add_apply]
    have h1 := matrixForm_add_add_sub (M p.1 (toQuaternion p.2)) (valueAt u p) (valueAt w p)
    have h2 := matrixForm_nonneg (hM _ _ hp) (valueAt u p - valueAt w p)
    have h3 : 0 ≤ S.density p.1 (toQuaternion p.2) := hd0 _ _
    nlinarith
  · rw [he _ _ hp, he _ _ hp, valueAt_smul, Pi.smul_apply, matrixForm_smul]
    ring
  · set V : Set (ℝ × EuclideanSpace ℝ (Fin 4)) := {p | toQuaternion p.2 ∈ S.slice p.1}
    have hq : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 4) => (p.1, toQuaternion p.2) :=
      continuous_fst.prodMk (continuous_toQuaternion.comp continuous_snd)
    have hm : MeasurableSet V := by
      have h1 : V = (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => (p.1, toQuaternion p.2)) ⁻¹'
          {q | ‖q.2‖⁻¹ • q.2 ∈ S.slice q.1} ∩ {p | ‖toQuaternion p.2‖ = 1} := by
        ext p
        have h1 (h : ‖toQuaternion p.2‖ = 1) : ‖toQuaternion p.2‖⁻¹ • toQuaternion p.2 =
          toQuaternion p.2 := by rw [h, inv_one, one_smul]
        constructor
        · intro hp
          have h2 := (hS.2.1 p.1 _ hp).1
          exact ⟨(congrArg (· ∈ S.slice p.1) (h1 h2)).mpr hp, h2⟩
        · exact fun hp => (congrArg (· ∈ S.slice p.1) (h1 hp.2)).mp hp.1
      rw [h1]
      exact (hS.1.preimage hq).measurableSet.inter
        (isClosed_eq hq.snd.norm continuous_const).measurableSet
    have hm' : ∀ {f : ℝ × ℍ[ℝ] → ℝ}, ContinuousOn f {q | q.2 ∈ S.slice q.1} → AEMeasurable
        (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => f (p.1, toQuaternion p.2))
        (cylinderMeasure.restrict V) := fun hf =>
      (hf.comp hq.continuousOn fun p hp => hp).aemeasurable hm
    have hu' : AEStronglyMeasurable u (cylinderMeasure.restrict V) :=
      u.aestronglyMeasurable.restrict
    have hi : AEMeasurable (fun p => S.density p.1 (toQuaternion p.2) *
        matrixForm (M p.1 (toQuaternion p.2)) (u p)) (cylinderMeasure.restrict V) :=
      (hm' hd).mul (Finset.aemeasurable_fun_sum _ fun μ _ =>
        Finset.aemeasurable_fun_sum _ fun ν _ => (hm' (hc μ ν)).mul
          (AEStronglyMeasurable.inner (𝕜 := ℝ)
            ((continuous_valueComponent μ).comp_aestronglyMeasurable hu')
            ((continuous_valueComponent ν).comp_aestronglyMeasurable hu')).aemeasurable)
    refine ((aemeasurable_indicator_iff hm).2 hi).congr ?_
    filter_upwards [hu] with p hp
    by_cases hpV : toQuaternion p.2 ∈ S.slice p.1
    · rw [Set.indicator_of_mem (show p ∈ V from hpV), he _ _ hpV, valueAt_ofClass]
    · rw [Set.indicator_of_notMem (show p ∉ V from hpV), energy,
        hN (w := 0) (by rw [valueAt_ofClass, hp hpV]; rfl), h0, zero_pow two_ne_zero, mul_zero]
  · have hc' : ContinuousOn (fun x : (ℝ × ℍ[ℝ]) × (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) =>
        S.density x.1.1 x.1.2 * matrixForm (M x.1.1 x.1.2) x.2)
        (K ×ˢ sphere (0 : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 1) :=
      (hd.comp continuousOn_fst fun x hx => hKV _ hx.1).mul (continuousOn_matrixForm
        (fun μ ν => (hc μ ν).comp continuousOn_fst fun x hx => hKV _ hx.1) continuousOn_snd)
    have hK' : IsCompact (K ×ˢ sphere (0 : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 1) :=
      hK.prod (isCompact_sphere 0 1)
    obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn hc'
    obtain ⟨c, hc0, hcm⟩ : ∃ c > 0, ∀ x ∈ K ×ˢ sphere (0 : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 1,
        c ≤ S.density x.1.1 x.1.2 * matrixForm (M x.1.1 x.1.2) x.2 := by
      rcases (K ×ˢ sphere (0 : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 1).eq_empty_or_nonempty with h1 | h1
      · exact ⟨1, one_pos, fun x hx => by simp [h1] at hx⟩
      · obtain ⟨x, hx, hmin⟩ := hK'.exists_isMinOn h1 hc'
        refine ⟨_, mul_pos (hd1 _ _ (hKV _ hx.1))
          (matrixForm_pos (hM _ _ (hKV _ hx.1)) ?_), fun y hy => hmin hy⟩
        rintro h2
        have := hx.2
        simp [h2] at this
    refine ⟨c, hc0, C, fun u p hp => ?_⟩
    rw [he _ _ (hKV _ hp)]
    rcases eq_or_ne (valueAt u p) 0 with h1 | h1
    · have h2 := matrixForm_smul (M p.1 (toQuaternion p.2)) 0 0
      rw [zero_smul] at h2
      rw [h1, h2]
      simp
    · have hn : 0 < ‖valueAt u p‖ := norm_pos_iff.2 h1
      have hm : ((p.1, toQuaternion p.2), ‖valueAt u p‖⁻¹ • valueAt u p) ∈
          K ×ˢ sphere (0 : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 1 := ⟨hp, by simp [norm_smul, hn.ne']⟩
      have e1 := hcm _ hm
      have e2 := (le_abs_self _).trans (hC _ hm)
      simp only [matrixForm_smul, inv_pow] at e1 e2
      have hs : 0 < ‖valueAt u p‖ ^ 2 := by positivity
      constructor
      · rw [← le_div_iff₀ hs]
        exact e1.trans_eq (by ring)
      · rw [← div_le_iff₀ hs]
        exact (Eq.le (by ring)).trans e2

omit hS in
private theorem isPointwiseNorm_laws {N : PairPath → ℝ → ℍ[ℝ] → ℝ} (h : IsPointwiseNorm N) :
    (∀ {u w : PairPath} {p}, valueAt u p = valueAt w p →
      N u p.1 (toQuaternion p.2) = N w p.1 (toQuaternion p.2)) ∧
    ∀ p : ℝ × EuclideanSpace ℝ (Fin 4), N 0 p.1 (toQuaternion p.2) = 0 := by
  obtain ⟨q, hq⟩ := h
  have h1 (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)) :
      N u p.1 (toQuaternion p.2) = Real.sqrt (q p.1 (toQuaternion p.2) (valueAt u p)) := hq _ _ _
  refine ⟨fun {u w p} h => by rw [h1, h1, h], fun p => ?_⟩
  rw [h1, show valueAt 0 p = 0 from rfl, QuadraticMap.map_zero, Real.sqrt_zero]

/-- The pointwise norm of 1-forms is a positive quadratic form in the value. -/
theorem IsRiemannian.isQuadratic_norm : S.IsQuadratic S.norm :=
  hS.isQuadratic (M := fun t x => (G t x)⁻¹) (fun t x hx => (hS.2.1 t x hx).2.inv)
    hS.continuousOn_gram_inv (isPointwiseNorm_laws S.isPointwiseNorm_norm).1
    (isPointwiseNorm_laws S.isPointwiseNorm_norm).2 hS.2.2.2.2.1

/-- The pointwise norm of pairs of a function and a self-dual 2-form is a positive quadratic form in
the value. -/
theorem IsRiemannian.isQuadratic_valueNorm : S.IsQuadratic S.valueNorm := by
  refine hS.isQuadratic (M := fun t x => productGram ((2 / G t x 0 0) •
    (G t x)⁻¹.submatrix Fin.succ Fin.succ)) (fun t x hx => ?_) (fun μ ν => ?_)
      (isPointwiseNorm_laws S.isPointwiseNorm_valueNorm).1
      (isPointwiseNorm_laws S.isPointwiseNorm_valueNorm).2 hS.2.2.2.2.2
  · have h1 := (hS.2.1 t x hx).2
    exact posDef_productGram (.smul (h1.inv.submatrix (Fin.succ_injective 3))
      (div_pos two_pos h1.diag_pos))
  · have h1 (k l : Fin 3) : ContinuousOn (fun q : ℝ × ℍ[ℝ] => 2 / G q.1 q.2 0 0 *
        (G q.1 q.2)⁻¹ k.succ l.succ) {q | q.2 ∈ S.slice q.1} :=
      (continuousOn_const.div (hS.continuousOn_gram 0 0)
        fun q hq => (hS.2.1 _ _ hq).2.diag_pos.ne').mul (hS.continuousOn_gram_inv _ _)
    exact Fin.cases (Fin.cases continuousOn_const (fun _ => continuousOn_const) ν)
      (fun k => Fin.cases continuousOn_const (fun l => h1 k l) ν) μ

end SobolevData

end SingularInstanton
