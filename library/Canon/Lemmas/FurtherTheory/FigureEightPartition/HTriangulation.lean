import Canon.Lemmas.FurtherTheory.FigureEightPartition.Line
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Body
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.FourierFamily
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Fubini
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.SplitConstraint
import Canon.QuantumTeichmuller.KnotTriangulations

/-!
# The partition function of the H-triangulation of the figure-eight knot

Two positive tetrahedra with the sides `(z, z, x, p)` and `(y, x, u, v)` and a negative one with
the sides `(u, v, y, p)` have an oscillatory partition function: the damped integral over `z`
becomes a delta function of `p`.  Renormalised by the dilogarithm of the weight of the edge of the
knot, it tends to the state integral of the figure-eight knot as that weight tends to `0` and the
others to `2π`.

## Main results

* `FurtherTheory.FigureEight.hasPartitionValue_hTriangulation`
* `FurtherTheory.FigureEight.tendsto_renormalised_hValue`
-/

noncomputable section

open MeasureTheory Complex StateIntegral QuantumTeichmuller Filter QuantisationTheory.FiveTwo
open scoped Real Topology

namespace FurtherTheory.FigureEight

variable {b : ℂ} {a c a₁ c₁ a₂ c₂ : ℝ}

/-- The sides of the tetrahedra of the H-triangulation, the faces numbered in the order
`p`, `y`, `z`, `x`, `u`, `v`. -/
def hFaces : Fin 3 → Fin 4 → Fin 6 :=
  ![![2, 2, 3, 0], ![1, 3, 4, 5], ![4, 5, 1, 0]]

/-- The product of the weights of the positive and the negative tetrahedron that do not contain
the edge of the knot. -/
def pairIntegrand (b : ℂ) (a₁ c₁ a₂ c₂ p y : ℝ) : ℂ :=
  positiveWeight b a₁ c₁ y y * starRingEnd ℂ (positiveWeight b a₂ c₂ (p - y) (-y))

/-- The partition value of the H-triangulation: the weight of the tetrahedron with the knot at the
origin times the integral of the other two. -/
def hValue (b : ℂ) (a c a₁ c₁ a₂ c₂ : ℝ) : ℂ :=
  positiveWeight b a c 0 0 * ∫ y : ℝ, pairIntegrand b a₁ c₁ a₂ c₂ 0 y

/-- The quadratic phase of the H-triangulation. -/
def hPolynomial (a c a₁ c₁ a₂ c₂ : ℝ) : ℝ :=
  a * c + (a - c) / 3 - 1 / 6 + (a₁ * c₁ + (a₁ - c₁) / 3) - (a₂ * c₂ + (a₂ - c₂) / 3) +
    2 * (c₁ - c₂) * (1 - a₁)

/-- The product is continuous. -/
theorem continuous_pairIntegrand (hb : IsParameter b) (h₁ : 0 < a₁) (h₁' : a₁ < 1) (h₂ : 0 < a₂)
    (h₂' : a₂ < 1) : Continuous fun x : ℝ × ℝ => pairIntegrand b a₁ c₁ a₂ c₂ x.1 x.2 := by
  unfold pairIntegrand
  exact ((continuous_positiveWeight hb h₁ h₁').comp₂ (by fun_prop) (by fun_prop)).mul
    (continuous_conj.comp
      ((continuous_positiveWeight hb h₂ h₂').comp₂ (by fun_prop) (by fun_prop)))

/-- A weight decays exponentially in the variable of its dilogarithm. -/
theorem exists_norm_positiveWeight_le (hb : IsParameter b) (ha : 0 < a) (hc : 0 < c)
    (hac : a + c < 1) :
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ u x₀ : ℝ,
      ‖positiveWeight b a c u x₀‖ ≤ K * Real.exp (-κ * |u|) := by
  obtain ⟨K, hK, hle⟩ := exists_norm_exp_div_dilogAt_le hb ha hc hac
  have := hb.halfWidth_pos
  have : 0 < min c (1 - a - c) := lt_min hc (by linarith)
  refine ⟨K, 2 * π * halfWidth b * min c (1 - a - c), hK, by positivity, fun u x₀ => ?_⟩
  have e : ‖positiveWeight b a c u x₀‖ =
      ‖exp (2 * π * halfWidth b * c * u) / dilogAt b u (a - 1)‖ := by
    rw [positiveWeight, norm_div, norm_div, norm_exp, norm_exp]
    simp [mul_re, mul_im]
  rw [e]
  exact hle u

/-- The product decays exponentially in its second variable. -/
theorem exists_norm_pairIntegrand_le (hb : IsParameter b) (h₁ : 0 < a₁) (h₁' : 0 < c₁)
    (h₁'' : a₁ + c₁ < 1) (h₂ : 0 < a₂) (h₂' : 0 < c₂) (h₂'' : a₂ + c₂ < 1) :
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ p y : ℝ,
      ‖pairIntegrand b a₁ c₁ a₂ c₂ p y‖ ≤ K * Real.exp (-κ * |y|) := by
  obtain ⟨K₁, κ₁, hK₁, hκ₁, hle₁⟩ := exists_norm_positiveWeight_le hb h₁ h₁' h₁''
  obtain ⟨K₂, κ₂, hK₂, hκ₂, hle₂⟩ := exists_norm_positiveWeight_le hb h₂ h₂' h₂''
  refine ⟨K₁ * K₂, κ₁, by positivity, hκ₁, fun p y => ?_⟩
  have h := (hle₂ (p - y) (-y)).trans (mul_le_of_le_one_right hK₂.le
    (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ₂.le) (abs_nonneg _))))
  rw [pairIntegrand, norm_mul, RCLike.norm_conj, mul_right_comm]
  exact mul_le_mul (hle₁ y y) h (norm_nonneg _) (by positivity)

/-- The damped product. -/
def dampedPair (b : ℂ) (a₁ c₁ a₂ c₂ : ℝ) (q : ℝ × ℝ) (y : ℝ) : ℂ :=
  pairIntegrand b a₁ c₁ a₂ c₂ q.2 y * (Real.exp (-(2 * q.1 * y ^ 2)) : ℝ)

/-- The integral of the damped product is continuous and bounded and tends to the undamped one. -/
theorem tendsto_integral_dampedPair (hb : IsParameter b) (h₁ : 0 < a₁) (h₁' : 0 < c₁)
    (h₁'' : a₁ + c₁ < 1) (h₂ : 0 < a₂) (h₂' : 0 < c₂) (h₂'' : a₂ + c₂ < 1) :
    Tendsto (fun q : ℝ × ℝ => ∫ y, dampedPair b a₁ c₁ a₂ c₂ q y)
      (𝓝[>] 0 ×ˢ 𝓝 0) (𝓝 (∫ y : ℝ, pairIntegrand b a₁ c₁ a₂ c₂ 0 y)) ∧
    (∃ M : ℝ, ∀ ε, 0 < ε → ∀ p : ℝ, ‖∫ y, dampedPair b a₁ c₁ a₂ c₂ (ε, p) y‖ ≤ M) ∧
    ∀ ε, 0 < ε → Continuous fun p : ℝ => ∫ y, dampedPair b a₁ c₁ a₂ c₂ (ε, p) y := by
  obtain ⟨K, κ, hK, hκ, hle'⟩ := exists_norm_pairIntegrand_le hb h₁ h₁' h₁'' h₂ h₂' h₂''
  have hB : Integrable fun y : ℝ => K * Real.exp (-κ * |y|) :=
    (integrable_exp_neg_mul_abs hκ).const_mul K
  have hle : ∀ q : ℝ × ℝ, 0 ≤ q.1 → ∀ y, ‖dampedPair b a₁ c₁ a₂ c₂ q y‖ ≤
      K * Real.exp (-κ * |y|) := fun q hq y => by
    rw [dampedPair, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))).trans (hle' _ _)
  have hc : Continuous fun z : (ℝ × ℝ) × ℝ => dampedPair b a₁ c₁ a₂ c₂ z.1 z.2 := by
    have h1 : Continuous fun z : (ℝ × ℝ) × ℝ => pairIntegrand b a₁ c₁ a₂ c₂ z.1.2 z.2 :=
      (continuous_pairIntegrand hb h₁ (by linarith) h₂ (by linarith)).comp
        (f := fun z : (ℝ × ℝ) × ℝ => (z.1.2, z.2)) (by fun_prop)
    exact h1.mul (by fun_prop)
  have hq : ∀ q : ℝ × ℝ, AEStronglyMeasurable (dampedPair b a₁ c₁ a₂ c₂ q) volume := fun q =>
    (hc.comp (f := fun y : ℝ => (q, y)) (by fun_prop)).aestronglyMeasurable
  have hx : ∀ y : ℝ, Continuous fun q => dampedPair b a₁ c₁ a₂ c₂ q y := fun y =>
    hc.comp (f := fun q : ℝ × ℝ => (q, y)) (by fun_prop)
  refine ⟨?_, ⟨_, fun ε hε p => norm_integral_le_of_norm_le hB (.of_forall (hle (ε, p) hε.le))⟩,
    fun ε hε => continuous_of_dominated (fun p => hq (ε, p))
      (fun p => .of_forall (hle (ε, p) hε.le)) hB
      (.of_forall fun y => (hx y).comp (f := fun p : ℝ => (ε, p)) (by fun_prop))⟩
  have h0 : ∫ y : ℝ, pairIntegrand b a₁ c₁ a₂ c₂ 0 y =
      ∫ y, dampedPair b a₁ c₁ a₂ c₂ (0, 0) y := by
    simp [dampedPair]
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall hq) ?_ hB
    (.of_forall fun y => ((hx y).tendsto (0, 0)).mono_left ?_)
  · filter_upwards [(eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).prod_inl (𝓝 0)]
      with q hq using .of_forall (hle q (le_of_lt hq))
  · rw [nhds_prod_eq]
    exact prod_mono nhdsWithin_le_nhds le_rfl

/-- **The H-triangulation of the figure-eight knot.** -/
theorem hasPartitionValue_hTriangulation {X : OrderedTriangulation} (τ : Fin 3 ≃ X.Tet)
    (e : Fin 6 ≃ X.Face) (hε₀ : X.sign (τ 0) = 1) (hε₁ : X.sign (τ 1) = 1)
    (hε₂ : X.sign (τ 2) = -1) (he : ∀ k i, X.face (τ k) i = e (hFaces k i)) (α : X.Shape)
    (hb : IsParameter b) :
    α.HasPartitionValue b
      (hValue b (α.angle (τ 0) 0 / π) (α.angle (τ 0) 2 / π) (α.angle (τ 1) 0 / π)
        (α.angle (τ 1) 2 / π) (α.angle (τ 2) 0 / π) (α.angle (τ 2) 2 / π)) := by
  classical
  have hπ := Real.pi_pos
  have hlt : ∀ t, α.angle t 0 / π + α.angle t 2 / π < 1 := fun t => by
    have := α.sum_angle t
    rw [Fin.sum_univ_three] at this
    rw [← add_div, div_lt_one hπ]
    linarith [α.angle_pos t 1]
  have hpos : ∀ t i, 0 < α.angle t i / π := fun t i => div_pos (α.angle_pos _ _) hπ
  set a := α.angle (τ 0) 0 / π
  set c := α.angle (τ 0) 2 / π
  set a₁ := α.angle (τ 1) 0 / π
  set c₁ := α.angle (τ 1) 2 / π
  set a₂ := α.angle (τ 2) 0 / π
  set c₂ := α.angle (τ 2) 2 / π
  have ha0 : 0 < a := hpos _ _
  have hc0 : 0 < c := hpos _ _
  have ha1 : 0 < a₁ := hpos _ _
  have hc1 : 0 < c₁ := hpos _ _
  have ha2 : 0 < a₂ := hpos _ _
  have hc2 : 0 < c₂ := hpos _ _
  have hac : a + c < 1 := hlt _
  have hac1 : a₁ + c₁ < 1 := hlt _
  have hac2 : a₂ + c₂ < 1 := hlt _
  set eJ : Fin 3 ⊕ Fin 3 ≃ X.Face := finSumFinEquiv.trans e
  let g : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
    Matrix.toLin' !![0, 0, 0; 0, -1, 0; 0, 0, 0]
  let M : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
    Matrix.toLin' !![1, 0, 0; 1, 1, 0; 1, 1, -1]
  have hM : |LinearMap.det M| = 1 := by
    simp [M, LinearMap.det_toLin', Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hval : ∀ (x ℓ : Fin 3 → ℝ) k i, Sum.elim x (g x + M ℓ) (eJ.symm (X.face (τ k) i)) =
      ![x 0, x 1, x 2, ℓ 0, -x 1 + (ℓ 0 + ℓ 1), ℓ 0 + ℓ 1 - ℓ 2] (hFaces k i) := fun x ℓ k i => by
    rw [he]
    fin_cases k <;> fin_cases i <;>
      simp [hFaces, eJ, g, M, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three, finSumFinEquiv,
        Fin.addCases] <;> ring
  obtain ⟨hsurj, hμ, hemb⟩ := constraintMeasure_eq_map_freePoint eJ τ g M hM
    fun x ℓ j => by
      simp only [OrderedTriangulation.faceForms, LinearMap.pi_apply, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.proj_apply, hval]
      fin_cases j <;> simp [hFaces] <;> ring
  set N : ℝ → ℂ := fun p => positiveWeight b a c p 0
  have hNc : Continuous N :=
    (continuous_positiveWeight hb ha0 (by linarith)).comp₂ continuous_id continuous_const
  obtain ⟨K, κ, hK, hκ, hKle⟩ := exists_norm_positiveWeight_le hb ha0 hc0 hac
  have hNle : ∀ p, ‖N p‖ ≤ K := fun p => (hKle p 0).trans (mul_le_of_le_one_right hK.le
    (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ.le) (abs_nonneg p))))
  set F : ℝ → (Fin 3 → ℝ) → ℂ := fun ε x =>
    N (x 0) * (Real.exp (-(ε * x 0 ^ 2)) : ℝ) *
      (pairIntegrand b a₁ c₁ a₂ c₂ (x 0) (x 1) * (Real.exp (-(2 * ε * x 1 ^ 2)) : ℝ)) *
      (exp (2 * π * I * (x 0) * (x 2)) * (Real.exp (-(ε * x 2 ^ 2)) : ℝ))
  have hint : ∀ (ε : ℝ) (x : Fin 3 → ℝ), α.integrand b (freePoint X eJ g x) *
      (OrderedTriangulation.gaussianDamping ε (freePoint X eJ g x) : ℂ) = F ε x := fun ε x => by
    have hp : ∀ k i, freePoint X eJ g x (X.face (τ k) i) =
        ![x 0, x 1, x 2, 0, -x 1, 0] (hFaces k i) := fun k i => by
      have h := hval x 0 k i
      simp only [map_zero, add_zero, Pi.zero_apply, sub_zero] at h
      exact h
    have hsum : ∑ f, freePoint X eJ g x f ^ 2 = x 0 ^ 2 + x 2 ^ 2 + 2 * x 1 ^ 2 := by
      rw [← eJ.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [freePoint, g, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring
    rw [OrderedTriangulation.gaussianDamping, hsum, OrderedTriangulation.Shape.integrand,
      ← τ.prod_comp, Fin.prod_univ_three]
    simp only [hε₀, hε₁, hε₂, tetrahedralFactor_eq hb, show ((-1 : ℤˣ) = 1) = False by simp,
      if_true, if_false, hp]
    simp only [hFaces, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
    have e0 : positiveWeight b a c (x 0) (x 2) = exp (2 * π * I * (x 0) * (x 2)) * N (x 0) := by
      simp only [N, positiveWeight]
      rw [mul_div_assoc', ← exp_add]
      congr 2
      push_cast
      ring
    rw [show -ε * (x 0 ^ 2 + x 2 ^ 2 + 2 * x 1 ^ 2) =
      -(ε * x 0 ^ 2) + -(2 * ε * x 1 ^ 2) + -(ε * x 2 ^ 2) by ring, Real.exp_add, Real.exp_add,
      show α.angle (τ 0) 0 / π = a from rfl, show α.angle (τ 0) 2 / π = c from rfl, e0]
    simp only [F, pairIntegrand, zero_sub, neg_neg, ofReal_mul, a₁, c₁, a₂, c₂]
    ring_nf
  obtain ⟨hlim, ⟨Mb, hMb⟩, hbodyc⟩ := tendsto_integral_dampedPair hb ha1 hc1 hac1 ha2 hc2 hac2
  obtain ⟨Kb, κb, hKb, hκb, hble⟩ := exists_norm_pairIntegrand_le hb ha1 hc1 hac1 ha2 hc2 hac2
  have hpc := continuous_pairIntegrand (c₁ := c₁) (c₂ := c₂) hb ha1 (by linarith) ha2 (by linarith)
  have hFc : ∀ ε, Continuous (F ε) := fun ε =>
    (((hNc.comp (continuous_apply 0)).mul (by fun_prop)).mul
      ((hpc.comp (by fun_prop : Continuous fun x : Fin 3 → ℝ => (x 0, x 1))).mul
        (by fun_prop))).mul (by fun_prop)
  have hFi : ∀ ε, 0 < ε → Integrable (F ε) := fun ε hε => by
    refine ((Integrable.fintype_prod (f := fun _ : Fin 3 => fun t : ℝ => Real.exp (-ε * t ^ 2))
      fun _ => integrable_exp_neg_mul_sq hε).const_mul (K * Kb)).mono'
      (hFc ε).aestronglyMeasurable (.of_forall fun x => ?_)
    have hbx : ‖pairIntegrand b a₁ c₁ a₂ c₂ (x 0) (x 1)‖ ≤ Kb :=
      (hble _ _).trans (mul_le_of_le_one_right hKb.le
        (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκb.le)
          (by positivity))))
    simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [norm_exp, show (2 * π * I * (x 0 : ℂ) * (x 2 : ℂ)).re = 0 by simp, Real.exp_zero,
      one_mul, Fin.prod_univ_three]
    calc ‖N (x 0)‖ * Real.exp (-(ε * x 0 ^ 2)) *
          (‖pairIntegrand b a₁ c₁ a₂ c₂ (x 0) (x 1)‖ * Real.exp (-(2 * ε * x 1 ^ 2))) *
          Real.exp (-(ε * x 2 ^ 2))
        ≤ K * Real.exp (-(ε * x 0 ^ 2)) * (Kb * Real.exp (-ε * x 1 ^ 2)) *
            Real.exp (-(ε * x 2 ^ 2)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_right (hNle _) (Real.exp_pos _).le)
            (mul_le_mul hbx ?_ (Real.exp_pos _).le hKb.le) (by positivity) (by positivity))
            (Real.exp_pos _).le
          exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (x 1)])
      _ = _ := by simp only [neg_mul]; ring
  refine ⟨isClosed_of_forall_exists_face fun s => ?_, hsurj,
    eventually_mem_nhdsWithin.mono fun ε hε' => ?_, ?_, hb.re_pos, hb.im_add_inv⟩
  · obtain ⟨t, i⟩ := s
    obtain ⟨k, rfl⟩ := τ.surjective t
    have hex : ∀ (k : Fin 3) (i : Fin 4), ∃ k' i', (k', i') ≠ (k, i) ∧
        hFaces k' i' = hFaces k i := by decide
    obtain ⟨k', i', hne, heq⟩ := hex k i
    exact ⟨(τ k', i'), fun h => hne (Prod.ext (τ.injective (congrArg Prod.fst h))
      (congrArg Prod.snd h :)), by simp only [he, heq]⟩
  · rw [hμ, hemb.integrable_map_iff]
    exact (hFi ε hε').congr (.of_forall fun x => (hint ε x).symm)
  set H : ℝ → ℝ → ℂ := fun ε p => N p * ∫ y, dampedPair b a₁ c₁ a₂ c₂ (ε, p) y with hH
  have key := tendsto_integral_fourier_gaussian_family (h := H)
    (fun ε hε => hNc.mul (hbodyc ε hε)) (M := K * Mb)
    (fun ε hε p => (norm_mul _ _).le.trans
      (mul_le_mul (hNle p) (hMb ε hε p) (norm_nonneg _) hK.le))
    (((hNc.tendsto 0).comp tendsto_snd).mul hlim)
  refine key.congr' (eventually_mem_nhdsWithin.mono fun ε hε' => ?_)
  obtain ⟨-, hsl, hsplit⟩ := integral_fin_succ (hFi ε hε')
  beta_reduce
  rw [hμ, hemb.integral_map, integral_congr_ae (.of_forall (hint ε)), hsplit]
  refine integral_congr_ae ?_
  filter_upwards [hsl] with p hp
  have hz : ∀ y : ℝ, ∫ z : ℝ, F ε (Fin.cons p ![y, z]) =
      N p * (Real.exp (-(ε * p ^ 2)) : ℝ) *
        (pairIntegrand b a₁ c₁ a₂ c₂ p y * (Real.exp (-(2 * ε * y ^ 2)) : ℝ)) *
        ∫ z : ℝ, exp (2 * π * I * p * z) * (Real.exp (-(ε * z ^ 2)) : ℝ) := fun y => by
    rw [← integral_const_mul]
    rfl
  have h2 := (volume_preserving_finTwoArrow ℝ).symm (MeasurableEquiv.finTwoArrow (α := ℝ))
  rw [← h2.integral_comp' (fun q : Fin 2 → ℝ => F ε (Fin.cons p q)), Measure.volume_eq_prod,
    integral_prod (fun q => F ε (Fin.cons p (MeasurableEquiv.finTwoArrow.symm q)))
      ((h2.integrable_comp_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding).2 hp)]
  simp only [show ∀ y z : ℝ, MeasurableEquiv.finTwoArrow.symm (y, z) = ![y, z] from
    fun y z => rfl, hz]
  rw [integral_mul_const, integral_const_mul, hH]
  simp only [dampedPair]
  ring

/-- For every shape the renormalised value is a phase times the deformed state integral. -/
theorem dilogAt_mul_hValue (hb : IsParameter b) (h₀ : 0 < a) (h₀' : a < 1) (h₂ : 0 < a₂)
    (h₂' : a₂ < 1) :
    dilogAt b 0 (a - 1) * hValue b a c a₁ c₁ a₂ c₂ *
        exp (-(π * halfWidth b ^ 2 * hPolynomial a c a₁ c₁ a₂ c₂ * I)) =
      exp (-(π * I / 12)) * ratioIntegral b (a₁ - 1) (a₁ - a₂) (c₁ - c₂) := by
  have k0 : |a - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  have k2 : |a₂ - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hpair : ∀ y : ℝ, pairIntegrand b a₁ c₁ a₂ c₂ 0 y =
      exp (weightPhase (2 * halfWidth b) a₁ c₁ * I - weightPhase (2 * halfWidth b) a₂ c₂ * I +
        2 * π * halfWidth b ^ 2 * (c₁ - c₂) * (1 - a₁) * I) *
        ratioKernel b (a₁ - a₂) (c₁ - c₂) ((y : ℂ) + halfWidth b * (a₁ - 1 : ℝ) * I) := fun y => by
    rw [pairIntegrand, positiveWeight, positiveWeight, map_div₀, ← exp_conj, hb.conj_dilogAt k2,
      ratioKernel, div_inv_eq_mul, zero_sub, mul_div_assoc', div_mul_eq_mul_div, ← mul_assoc,
      ← mul_assoc, ← exp_add, ← exp_add]
    simp only [dilogAt]
    congr 1
    congr 1
    · congr 1
      simp only [map_add, map_mul, conj_I, conj_ofReal, map_ofNat]
      push_cast
      ring
    · congr 1
      push_cast
      ring
  have hd : dilogAt b 0 (a - 1) ≠ 0 := hb.dilogAt_ne_zero k0
  rw [hValue, integral_congr_ae (.of_forall hpair), integral_const_mul, ← ratioIntegral,
    positiveWeight]
  set L := ratioIntegral b (a₁ - 1) (a₁ - a₂) (c₁ - c₂)
  rw [show ∀ d u v w z : ℂ, d * (u / d * (v * w)) * z = d / d * (u * v * z) * w from
    fun d u v w z => by ring, div_self hd, one_mul, ← exp_add, ← exp_add]
  congr 2
  simp only [weightPhase, hPolynomial]
  push_cast
  ring

/-- **The limit of the renormalised value** as the weight of the knot tends to `0` and the others
to `2π`. -/
theorem tendsto_renormalised_hValue {T : Type*} {L : Filter T} [L.IsCountablyGenerated] {b : ℝ}
    (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) (hε' : ε < (b + b⁻¹) / 2) {a c a₁ c₁ a₂ c₂ : T → ℝ}
    (h₀ : ∀ x, 0 < a x ∧ a x < 1) (h₁ : ∀ x, 0 < a₁ x ∧ 0 < c₁ x ∧ a₁ x + c₁ x < 1)
    (h₂ : ∀ x, 0 < a₂ x ∧ 0 < c₂ x ∧ a₂ x + c₂ x < 1)
    (ha : Tendsto (fun x => a₁ x - a₂ x) L (𝓝 0)) (hc : Tendsto (fun x => c₁ x - c₂ x) L (𝓝 0)) :
    Tendsto (fun x => dilogAt (b : ℂ) 0 (a x - 1) *
        hValue (b : ℂ) (a x) (c x) (a₁ x) (c₁ x) (a₂ x) (c₂ x) *
        exp (-(π * halfWidth (b : ℂ) ^ 2 *
          hPolynomial (a x) (c x) (a₁ x) (c₁ x) (a₂ x) (c₂ x) * I)))
      L (𝓝 (exp (-(π * I / 12)) * dilogRatioIntegral b ε)) := by
  have hb' := isParameter_ofReal hb
  have hw : halfWidth (b : ℂ) = (b + b⁻¹) / 2 := halfWidth_ofReal b
  have hh := hb'.halfWidth_pos
  set σ := -(ε / halfWidth (b : ℂ)) with hσdef
  have hσ : σ < 0 := neg_neg_of_pos (by positivity)
  have hσ1 : -1 < σ := by
    rw [hσdef, neg_lt_neg_iff, div_lt_one hh, hw]
    exact hε'
  have hlim := (tendsto_ratioIntegral hb' hσ hσ1 ha hc).const_mul (exp (-(π * I / 12)))
  rw [ratioIntegral_zero hb] at hlim
  refine hlim.congr' ?_
  set m := min (-σ) (1 + σ) with hm
  have m0 : 0 < m := lt_min (by linarith) (by linarith)
  have hn : ∀ f : T → ℝ, Tendsto f L (𝓝 0) → ∀ᶠ x in L, |f x| ≤ m / 4 := fun f hf =>
    hf.abs.eventually (eventually_le_nhds (by rw [abs_zero]; linarith))
  filter_upwards [hn _ ha, hn _ hc] with x k1 k2
  obtain ⟨p0, p0'⟩ := h₀ x
  obtain ⟨p1, q1, r1⟩ := h₁ x
  obtain ⟨p2, q2, r2⟩ := h₂ x
  rw [dilogAt_mul_hValue hb' p0 p0' p2 (by linarith)]
  congr 1
  have hend := isRatioHeight_of_abs_le hσ hσ1 k1 k2
  rw [← hm] at hend
  refine ratioIntegral_eq hb' (Y := max (1 - m / 2) (max (1 - a₁ x) (1 - a₂ x)))
    (κ := min (m / 2) (min (1 - a₁ x - c₁ x) (1 - a₂ x - c₂ x)))
    (max_lt (by linarith) (max_lt (by linarith) (by linarith)))
    (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
    { den_le := hend.den_le.trans (le_max_left _ _)
      num_le := hend.num_le.trans (le_max_left _ _)
      left_le := (min_le_left _ _).trans hend.left_le
      right_le := (min_le_left _ _).trans hend.right_le }
    { den_le := by
        rw [abs_of_neg (by linarith)]
        exact le_max_of_le_right (le_max_of_le_left (by linarith))
      num_le := by
        rw [show a₁ x - a₂ x - (a₁ x - 1) = 1 - a₂ x by ring, abs_of_pos (by linarith)]
        exact le_max_of_le_right (le_max_right _ _)
      left_le := ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
      right_le := ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith) }

end FurtherTheory.FigureEight

end
