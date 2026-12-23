/-
The signed volume of the straight simplices of hyperbolic 3-space is a cocycle.
-/
import Canon.Lemmas.Hyperbolic.TetrahedronVolume
import Canon.Lemmas.Hyperbolic.VisualSphere.Estimates
import Canon.Lemmas.Links2.LorentzModel
import Canon.Lemmas.Links2.StraightSimplex.ConeSum
import Canon.Published2.StraightSimplex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The volume of the boundary of a straight 4-simplex

Five points of hyperbolic 3-space span five straight simplices.  The alternating sum of their signed
volumes is zero.

## Main result

* `Published2.StraightSimplex.sum_signedVolume_eq_zero`
-/

open MeasureTheory Hyperbolic UpperHalfSpace Published2.LorentzModel
open scoped Matrix

namespace Published2.StraightSimplex

/-- The zeros of a quadratic polynomial without linear term are a null set. -/
theorem volume_setOf_mul_sq_add_eq_zero {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    volume {t : ℝ | c * t ^ 2 + d = 0} = 0 := by
  refine Set.Finite.measure_zero (Set.Finite.subset (Set.toFinite {√(-d / c), -√(-d / c)}) ?_) _
  intro t ht
  have h : t ^ 2 = -d / c := by
    rw [eq_div_iff hc]
    linarith [show c * t ^ 2 + d = 0 from ht]
  rw [← h, Real.sqrt_sq_eq_abs]
  rcases abs_choice t with e | e
  · exact Or.inl e.symm
  · exact Or.inr (by rw [e]; exact (neg_neg t).symm)

/-- A line of the complex plane, given by an equation, is a null set. -/
theorem volume_setOf_line {a b c : ℝ} (h : ¬(a = 0 ∧ b = 0 ∧ c = 0)) :
    volume {z : ℂ | a * z.re + b * z.im + c = 0} = 0 := by
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    have hc : c ≠ 0 := fun h' => h ⟨rfl, rfl, h'⟩
    simp [hc]
  let f : ℂ →ₗ[ℝ] ℝ := a • Complex.reLm + b • Complex.imLm
  have hf : ∀ z, f z = a * z.re + b * z.im := fun z => rfl
  have hs : a * a + b * b ≠ 0 := fun h' => hab
    ⟨by nlinarith [mul_self_nonneg a, mul_self_nonneg b],
      by nlinarith [mul_self_nonneg a, mul_self_nonneg b]⟩
  let p : ℂ := ⟨-c / (a * a + b * b) * a, -c / (a * a + b * b) * b⟩
  have hp : f p = -c := by
    have h1 : a * p.re + b * p.im = -c / (a * a + b * b) * (a * a + b * b) := by
      simp only [p]
      ring
    rw [hf, h1, div_mul_cancel₀ _ hs]
  have hset : {z : ℂ | a * z.re + b * z.im + c = 0} =
      (AffineSubspace.mk' p (LinearMap.ker f) : Set ℂ) := by
    ext z
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub, hp,
      sub_neg_eq_add]
    rfl
  rw [hset]
  refine Measure.addHaar_affineSubspace _ _ fun ht => ?_
  have h1 := congrArg AffineSubspace.direction ht
  rw [AffineSubspace.direction_mk', AffineSubspace.direction_top, LinearMap.ker_eq_top] at h1
  exact hs (by simpa [f] using LinearMap.congr_fun h1 (⟨a, b⟩ : ℂ))

/-- A geodesic plane is a null set. -/
theorem volume_setOf_hyperboloidPoint_mem {W : Submodule ℝ (Fin 4 → ℝ)} (hW : W ≠ ⊤) :
    volume {p | hyperboloidPoint p ∈ W} = 0 := by
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top W hW.lt_top
  let a : Fin 4 → ℝ := fun i => f (Pi.single i 1)
  have ha : ∀ x, f x = ∑ i, x i * a i := fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  have hmem : ∀ p : UpperHalfSpace, hyperboloidPoint p ∈ W →
      (a 0 + a 3) * (Complex.normSq p.z + p.t ^ 2) + 2 * a 1 * p.z.re + 2 * a 2 * p.z.im +
        (a 0 - a 3) = 0 := by
    intro p hp
    have h : f (hyperboloidPoint p) = 0 := hle hp
    have ht := p.t_pos.ne'
    rw [ha, Fin.sum_univ_four] at h
    simp only [hyperboloidPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    field_simp at h
    linarith
  by_cases h3 : a 0 + a 3 = 0
  · refine measure_mono_null (fun p hp => ?_) (volume_setOf_z_mem_eq_zero
      (volume_setOf_line (a := 2 * a 1) (b := 2 * a 2) (c := a 0 - a 3) ?_))
    · have h := hmem p hp
      rwa [h3, zero_mul, zero_add] at h
    · rintro ⟨h1, h2, h0⟩
      refine hf (LinearMap.ext fun x => ?_)
      rw [ha, Fin.sum_univ_four, show a 0 = 0 by linarith, show a 1 = 0 by linarith,
        show a 2 = 0 by linarith, show a 3 = 0 by linarith]
      simp
  · have hS : MeasurableSet {q : ℂ × ℝ | (a 0 + a 3) * (Complex.normSq q.1 + q.2 ^ 2) +
        2 * a 1 * q.1.re + 2 * a 2 * q.1.im + (a 0 - a 3) = 0} := by
      refine measurableSet_eq_fun ?_ measurable_const
      have h1 : Measurable fun q : ℂ × ℝ => Complex.normSq q.1 :=
        Complex.continuous_normSq.measurable.comp measurable_fst
      fun_prop
    rw [volume_eq_withDensity]
    refine withDensity_absolutelyContinuous _ _ (measure_mono_null (t := {q : ℂ × ℝ |
      (a 0 + a 3) * (Complex.normSq q.1 + q.2 ^ 2) + 2 * a 1 * q.1.re + 2 * a 2 * q.1.im +
        (a 0 - a 3) = 0}) ?_ ?_)
    · rintro _ ⟨p, hp, rfl⟩
      exact hmem p hp
    · rw [Measure.volume_eq_prod, Measure.measure_prod_null hS]
      refine Filter.Eventually.of_forall fun z => ?_
      refine (congrArg _ ?_).trans (volume_setOf_mul_sq_add_eq_zero h3
        ((a 0 + a 3) * Complex.normSq z + 2 * a 1 * z.re + 2 * a 2 * z.im + (a 0 - a 3)))
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      constructor <;> intro h <;> linarith

/-! ### Simplices with vertices in hyperbolic space -/

/-- A nondegenerate straight simplex is closed. -/
theorem isClosed_simplex {v : Fin 4 → Fin 4 → ℝ} (hv : (Matrix.of v).det ≠ 0) :
    IsClosed (simplex v) := by
  have h : simplex v = {p | ∀ i, 0 ≤ (hyperboloidPoint p ᵥ* (Matrix.of v)⁻¹) i} := by
    ext p
    have hu : IsUnit (Matrix.of v).det := isUnit_iff_ne_zero.2 hv
    constructor
    · rintro ⟨c, hc, e⟩ i
      have e' : hyperboloidPoint p = c ᵥ* Matrix.of v := by
        rw [e, Matrix.vecMul_eq_sum]
        rfl
      rw [e', Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
      exact hc i
    · intro h
      refine ⟨_, h, ?_⟩
      have e : (hyperboloidPoint p ᵥ* (Matrix.of v)⁻¹) ᵥ* Matrix.of v = hyperboloidPoint p := by
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
      rw [Matrix.vecMul_eq_sum] at e
      exact e.symm
  rw [h, Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_le continuous_const ?_
  have hc : Continuous hyperboloidPoint := by
    rw [funext hyperboloidPoint_eq]
    exact continuous_toHyperboloid
  exact (continuous_apply i).comp (hc.matrix_vecMul continuous_const)

/-- A straight simplex with vertices in hyperbolic space is bounded. -/
theorem simplex_subset_closedBall (q : Fin 4 → UpperHalfSpace) :
    simplex (fun i => hyperboloidPoint (q i)) ⊆
      Metric.closedBall (mk 0 1 one_pos) (2 * ∑ i, hyperboloidPoint (q i) 0) := by
  rintro p ⟨c, hc, e⟩
  simp only [hyperboloidPoint_eq] at e ⊢
  have hsum : ∑ i, c i ≤ 1 := by
    have h1 := lorentz_toHyperboloid_self p
    nth_rw 1 [e] at h1
    rw [map_sum, LinearMap.sum_apply] at h1
    simp only [map_smul, LinearMap.smul_apply, lorentz_toHyperboloid, smul_eq_mul, mul_neg,
      Finset.sum_neg_distrib, neg_inj] at h1
    rw [← h1]
    exact Finset.sum_le_sum fun i _ => le_mul_of_one_le_right (hc i) (Real.one_le_cosh _)
  have h0 : Real.cosh (dist p (mk 0 1 one_pos)) = toHyperboloid p 0 := by
    have h1 := lorentz_toHyperboloid p (mk 0 1 one_pos)
    rw [lorentz_apply] at h1
    simp [toHyperboloid] at h1 ⊢
    linarith
  have h2 : toHyperboloid p 0 ≤ ∑ i, toHyperboloid (q i) 0 := by
    rw [e, Finset.sum_apply]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_of_le_one_left (toHyperboloid_zero_pos _).le
      ((Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)).trans hsum)
  rw [Metric.mem_closedBall]
  have h3 : dist p (mk 0 1 one_pos) ≤ 2 * Real.cosh (dist p (mk 0 1 one_pos)) := by
    rw [Real.cosh_eq]
    have := Real.add_one_le_exp (dist p (mk 0 1 one_pos))
    have := Real.exp_pos (-dist p (mk 0 1 one_pos))
    linarith
  linarith

/-- The signed volume of a straight simplex with vertices in hyperbolic space as an integral. -/
theorem integrable_and_signedVolume_eq (q : Fin 4 → UpperHalfSpace) :
    Integrable (fun p => (SignType.sign (Matrix.of fun i => hyperboloidPoint (q i)).det : ℝ) *
        (simplex fun i => hyperboloidPoint (q i)).indicator 1 p) ∧
      signedVolume (fun i => hyperboloidPoint (q i)) =
        ∫ p, (SignType.sign (Matrix.of fun i => hyperboloidPoint (q i)).det : ℝ) *
          (simplex fun i => hyperboloidPoint (q i)).indicator 1 p := by
  by_cases h : (Matrix.of fun i => hyperboloidPoint (q i)).det = 0
  · simp [signedVolume, h]
  have hS : MeasurableSet (simplex fun i => hyperboloidPoint (q i)) :=
    (isClosed_simplex h).measurableSet
  have hfin : volume (simplex fun i => hyperboloidPoint (q i)) ≠ ⊤ :=
    ((measure_mono (simplex_subset_closedBall q)).trans_lt
      (isCompact_closedBall _ _).measure_lt_top).ne
  constructor
  · exact ((integrable_indicator_iff hS).2 (integrableOn_const hfin)).const_mul _
  · rw [integral_const_mul, integral_indicator_one hS]
    rfl

/-- Three vectors do not span a space of dimension four. -/
theorem span_ne_top (v : Fin 5 → Fin 4 → ℝ) {i j : Fin 5} (hij : i ≠ j) :
    Submodule.span ℝ (v '' {i, j}ᶜ) ≠ ⊤ := by
  intro h
  have h1 := finrank_span_finset_le_card (R := ℝ) (({i, j}ᶜ : Finset (Fin 5)).image v)
  have h2 : ((({i, j}ᶜ : Finset (Fin 5)).image v : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)) =
      v '' {i, j}ᶜ := by push_cast; rfl
  have h3 : (({i, j}ᶜ : Finset (Fin 5)).image v).card ≤ 3 := by
    refine Finset.card_image_le.trans_eq ?_
    rw [Finset.card_compl, Finset.card_pair hij, Fintype.card_fin]
  rw [Set.finrank, h2, h, finrank_top, Module.finrank_fin_fun] at h1
  omega

/-- **The volume is a cocycle**: the alternating sum of the signed volumes of the five straight
simplices spanned by five points of hyperbolic 3-space is zero. -/
theorem sum_signedVolume_eq_zero (q : Fin 5 → UpperHalfSpace) :
    ∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) *
      signedVolume (fun j => hyperboloidPoint (q (i.succAbove j))) = 0 := by
  simp only [(integrable_and_signedVolume_eq _).2, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ =>
    (integrable_and_signedVolume_eq fun j => q (i.succAbove j)).1.const_mul _]
  refine integral_eq_zero_of_ae ?_
  have h : ∀ᵐ p : UpperHalfSpace, ∀ i j : Fin 5, i ≠ j → hyperboloidPoint p ∉
      Submodule.span ℝ ((fun k => hyperboloidPoint (q k)) '' {i, j}ᶜ) := by
    simp only [ae_all_iff]
    exact fun i j hij => (ae_iff.2 (by
      simpa using volume_setOf_hyperboloidPoint_mem (span_ne_top _ hij)))
  filter_upwards [h] with p hp
  have h1 := sum_sign_det_cone (v := fun k => hyperboloidPoint (q k)) (p := hyperboloidPoint p)
    (fun i => by rw [hyperboloidPoint_eq]; exact toHyperboloid_zero_pos _) hp
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
  classical
  rw [Set.indicator_apply]
  congr 3

end Published2.StraightSimplex
