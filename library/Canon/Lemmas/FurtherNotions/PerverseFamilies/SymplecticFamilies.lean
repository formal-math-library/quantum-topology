/-
The potentials of holomorphic families of symplectic maps.
-/
import Canon.Lemmas.FurtherNotions.ChartChains.Potential
import Canon.Lemmas.FurtherNotions.ChartMonodromy.GradientFamilies
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The functions of a family of symplectic maps

Holomorphic families of symplectic maps which keep the zero section change the function of a graph
by an element of the square of the ideal of its partial derivatives.  Functions which differ by such
an element are equivalent.
-/

noncomputable section

namespace FurtherNotions.PerverseFamilies

/-!
### Hadamard's lemma with parameters

A holomorphic function `G (x, y)` is `G (x, 0)` and a linear function of `y` whose coefficients are
holomorphic in `x` and `y`: the mean of the derivatives on the segment from `(x, 0)` to `(x, y)`.

#### Main definitions

* `FurtherNotions.PerverseFamilies.meanDeriv G`: the mean of the derivatives.

#### Main results

* `FurtherNotions.PerverseFamilies.exists_mulVec`: Hadamard's lemma for maps to `ℂⁿ`.
* `FurtherNotions.PerverseFamilies.exists_quadratic`: a function which vanishes to second order along
  `y = 0` is a quadratic form in `y`.
-/

section Hadamard

open Set Filter Topology Metric Matrix FurtherTheory.LagrangianFloer

open scoped Matrix.Norms.Operator

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z] {G : X × Y → Z} {x₀ : X}

/-- The mean, over the segment from `(x, 0)` to `(x, y)`, of the derivative in the second
variable. -/
def meanDeriv (G : X × Y → Z) (p : X × Y) : Y →L[ℂ] Z :=
  ∫ s in (0 : ℝ)..1, (fderiv ℂ G (p.1, (s : ℂ) • p.2)).comp (ContinuousLinearMap.inr ℂ X Y)

/-- A function that is analytic at `(x₀, 0)` is analytic along the segment from `(x, 0)` to `(x, y)`
for every point `(x, y)` near `(x₀, 0)`. -/
theorem exists_ball_segment [CompleteSpace Z] (hG : AnalyticAt ℂ G (x₀, 0)) :
    ∃ r > 0, ∀ p ∈ ball (x₀, (0 : Y)) r, ∀ s ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℂ G (p.1, (s : ℂ) • p.2) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 hG.eventually_analyticAt
  refine ⟨r, hr, fun p hp s hs => h _ ?_⟩
  rw [← ball_prod_same, mem_prod, mem_ball_zero_iff] at hp ⊢
  refine ⟨hp.1, lt_of_le_of_lt ?_ hp.2⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2

/-- The derivative in the second variable at the points of such a segment is analytic in the end of
the segment and the time together. -/
theorem analyticAt_meanDerivIntegrand [CompleteSpace Z] {p : X × Y} {s : ℂ}
    (h : AnalyticAt ℂ G (p.1, s • p.2)) : AnalyticAt ℂ (fun w : (X × Y) × ℂ =>
      (fderiv ℂ G (w.1.1, w.2 • w.1.2)).comp (ContinuousLinearMap.inr ℂ X Y)) (p, s) := by
  have hγ : AnalyticAt ℂ (fun w : (X × Y) × ℂ => (w.1.1, w.2 • w.1.2)) (p, s) :=
    (analyticAt_fst.comp analyticAt_fst).prod
      (analyticAt_snd.smul (analyticAt_snd.comp analyticAt_fst))
  exact (((ContinuousLinearMap.compL ℂ Y (X × Y) Z).flip
    (ContinuousLinearMap.inr ℂ X Y)).analyticAt _).comp (h.fderiv.comp_of_eq hγ rfl)

/-- The mean of the derivative is analytic at `(x₀, 0)` if the function is. -/
theorem analyticAt_meanDeriv [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    [FiniteDimensional ℂ Z] (hG : AnalyticAt ℂ G (x₀, 0)) :
    AnalyticAt ℂ (meanDeriv G) (x₀, 0) := by
  have := FiniteDimensional.complete ℂ Z
  obtain ⟨r, hr, h⟩ := exists_ball_segment hG
  exact FarTopology.SkeinFloer.analyticOnNhd_intervalIntegral isOpen_ball
    (fun p hp s hs => analyticAt_meanDerivIntegrand (h p hp s hs)) _ (mem_ball_self hr)

/-- At a point `(x, 0)` the mean is the derivative in the second variable itself. -/
theorem meanDeriv_apply_zero [CompleteSpace Z] (G : X × Y → Z) (x : X) : meanDeriv G (x, 0) =
    (fderiv ℂ G (x, 0)).comp (ContinuousLinearMap.inr ℂ X Y) := by
  simp [meanDeriv]

/-- **Hadamard's lemma** with parameters. -/
theorem eventually_eq_add_meanDeriv [CompleteSpace Z] (hG : AnalyticAt ℂ G (x₀, 0)) :
    ∀ᶠ p in 𝓝 (x₀, (0 : Y)), G p = G (p.1, 0) + meanDeriv G p p.2 := by
  obtain ⟨r, hr, h⟩ := exists_ball_segment hG
  filter_upwards [ball_mem_nhds _ hr] with p hp
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => G (p.1, (s : ℂ) • p.2))
      ((fderiv ℂ G (p.1, (s : ℂ) • p.2)).comp (ContinuousLinearMap.inr ℂ X Y) p.2) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) • p.2) p.2 s :=
      (((hasDerivAt_id (s : ℂ)).comp_ofReal).smul_const p.2).congr_deriv (one_smul _ _)
    exact ((h p hp s hs).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      (f := fun s : ℝ => (p.1, (s : ℂ) • p.2)) s ((hasDerivAt_const s p.1).prodMk h1)
  have hc : ContinuousOn (fun s : ℝ => (fderiv ℂ G (p.1, (s : ℂ) • p.2)).comp
      (ContinuousLinearMap.inr ℂ X Y)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_of_forall_continuousAt fun s hs =>
      (analyticAt_meanDerivIntegrand (h p hp s hs)).continuousAt.comp_of_eq
        (f := fun s : ℝ => (p, (s : ℂ))) (by fun_prop) rfl
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.clm_apply continuousOn_const).intervalIntegrable
  rw [meanDeriv, ContinuousLinearMap.intervalIntegral_apply hc.intervalIntegrable, hint]
  simp

variable [FiniteDimensional ℂ X] {n : ℕ}

/-- **Hadamard's lemma** for maps to `ℂⁿ`, with a matrix of holomorphic functions. -/
theorem exists_mulVec {G : X × Coord n → Coord n} (hG : AnalyticAt ℂ G (x₀, 0)) :
    ∃ M : X × Coord n → Matrix (Fin n) (Fin n) ℂ, AnalyticAt ℂ M (x₀, 0) ∧
      (∀ v, M (x₀, 0) *ᵥ v = fderiv ℂ G (x₀, 0) (0, v)) ∧
      ∀ᶠ z in 𝓝 (x₀, (0 : Coord n)), G z = G (z.1, 0) + M z *ᵥ z.2 := by
  let l : (Coord n →L[ℂ] Coord n) →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toMatrix'.toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℂ)
  have hl : ∀ α v, l α *ᵥ v = α v := fun α v => LinearMap.toMatrix'_mulVec _ v
  refine ⟨fun z => l (meanDeriv G z), (l.analyticAt _).comp (analyticAt_meanDeriv hG),
    fun v => ?_, ?_⟩
  · rw [hl, meanDeriv_apply_zero]
    rfl
  · filter_upwards [eventually_eq_add_meanDeriv hG] with z hz
    rw [hl, hz]

/-- A function which vanishes to second order where the second variable is zero is a quadratic form
in this variable. -/
theorem exists_quadratic {K : X × Coord n → ℂ} (hK : AnalyticAt ℂ K (x₀, 0))
    (h0 : ∀ᶠ x in 𝓝 x₀, K (x, 0) = 0)
    (h1 : ∀ᶠ x in 𝓝 x₀, (fderiv ℂ K (x, 0)).comp (ContinuousLinearMap.inr ℂ X (Coord n)) = 0) :
    ∃ N : X × Coord n → Matrix (Fin n) (Fin n) ℂ, AnalyticAt ℂ N (x₀, 0) ∧
      ∀ᶠ z in 𝓝 (x₀, (0 : Coord n)), K z = z.2 ⬝ᵥ N z *ᵥ z.2 := by
  have ha : AnalyticAt ℂ (fun z i => meanDeriv K z (Pi.single i 1)) (x₀, 0) :=
    analyticAt_pi_iff.2 fun i => ((ContinuousLinearMap.apply ℂ ℂ
      (Pi.single i 1 : Coord n)).analyticAt _).comp (analyticAt_meanDeriv hK)
  obtain ⟨N, hN, -, hKN⟩ := exists_mulVec ha
  have hf : Tendsto Prod.fst (𝓝 (x₀, (0 : Coord n))) (𝓝 x₀) := continuous_fst.tendsto _
  refine ⟨N, hN, ?_⟩
  filter_upwards [eventually_eq_add_meanDeriv hK, hKN, hf.eventually h0, hf.eventually h1]
    with z h2 h3 h4 h5
  rw [h2, h4, ChartMonodromy.apply_eq_dotProduct (meanDeriv K z), h3, meanDeriv_apply_zero, h5,
    dotProduct_comm]
  simp

end Hadamard

/-!
### Changes of a function in the square of its Jacobian ideal

A holomorphic function `f` which is changed by a small element `∑ ∂ᵢf Bᵢⱼ ∂ⱼf` of the square of the
ideal of its partial derivatives is `f` in other coordinates `q + C ∇f`.  The matrix `C` depends
holomorphically on the point and on `B`, and the function may depend on parameters.

#### Main definitions

* `FurtherNotions.PerverseFamilies.gradient F z`: the partial derivatives of `F (t, ·)`.

#### Main results

* `FurtherNotions.PerverseFamilies.exists_taylorRemainder`: the remainder of order two.
* `FurtherNotions.PerverseFamilies.exists_rightEquivalence`: the change of coordinates.
-/

section RightEquivalence

open Set Filter Topology MeasureTheory

variable {d n : ℕ}

/-- The partial derivatives, in the coordinates, of a function of parameters and coordinates. -/
def gradient (F : (Fin d → ℂ) × (Fin n → ℂ) → ℂ) (z : (Fin d → ℂ) × (Fin n → ℂ)) : Fin n → ℂ :=
  fun i => fderiv ℂ F z (0, Pi.single i 1)

variable {F : (Fin d → ℂ) × (Fin n → ℂ) → ℂ} {z₀ : (Fin d → ℂ) × (Fin n → ℂ)}

/-- The derivative in the direction of a vector of coordinates is the sum of the partial ones. -/
theorem fderiv_apply_eq_sum (z : (Fin d → ℂ) × (Fin n → ℂ)) (v : Fin n → ℂ) :
    fderiv ℂ F z (0, v) = ∑ i, gradient F z i * v i := by
  have h := ((fderiv ℂ F z).comp (ContinuousLinearMap.inr ℂ (Fin d → ℂ) (Fin n → ℂ))
    ).toLinearMap.pi_apply_eq_sum_univ v
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [smul_eq_mul, mul_comm, show (fun j => if i = j then (1 : ℂ) else 0) = Pi.single i 1 from
    funext fun j => by simp [Pi.single_apply, eq_comm]]
  rfl

/-- The partial derivatives of an analytic function are analytic. -/
theorem analyticAt_gradient (hF : AnalyticAt ℂ F z₀) : AnalyticAt ℂ (gradient F) z₀ :=
  analyticAt_pi_iff.2 fun i =>
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : Fin d → ℂ), (Pi.single i 1 : Fin n → ℂ))).analyticAt
      _).comp hF.fderiv

/-- The derivative of a function along a line in the space of coordinates. -/
theorem hasDerivAt_line {z : (Fin d → ℂ) × (Fin n → ℂ)} {v : Fin n → ℂ} {s : ℝ}
    (hF : AnalyticAt ℂ F (z.1, z.2 + (s : ℂ) • v)) :
    HasDerivAt (fun s : ℝ => F (z.1, z.2 + (s : ℂ) • v))
      (∑ i, gradient F (z.1, z.2 + (s : ℂ) • v) i * v i) s := by
  rw [← fderiv_apply_eq_sum]
  refine (hF.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    (f := fun s : ℝ => (z.1, z.2 + (s : ℂ) • v)) s ((hasDerivAt_const s z.1).prodMk ?_)
  exact ((((hasDerivAt_id (s : ℂ)).comp_ofReal).smul_const v).const_add z.2).congr_deriv
    (one_smul _ _)

/-- **Taylor's formula** with a holomorphic remainder of order two. -/
theorem exists_taylorRemainder (hF : AnalyticAt ℂ F z₀) :
    ∃ R : ((Fin d → ℂ) × (Fin n → ℂ)) × (Fin n → ℂ) → Fin n → Fin n → ℂ,
      AnalyticAt ℂ R (z₀, 0) ∧ ∀ᶠ w in 𝓝 (z₀, 0), F (w.1.1, w.1.2 + w.2) =
        F w.1 + ∑ i, gradient F w.1 i * w.2 i + ∑ i, ∑ j, w.2 i * R w i j * w.2 j := by
  let c : (((Fin d → ℂ) × (Fin n → ℂ)) × (Fin n → ℂ)) × ℂ → (Fin d → ℂ) × (Fin n → ℂ) :=
    fun p => (p.1.1.1, p.1.1.2 + p.2 • p.1.2)
  have hc : ∀ p, AnalyticAt ℂ c p := fun p =>
    (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)).prod
      ((analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)).add
        (analyticAt_snd.smul (analyticAt_snd.comp analyticAt_fst)))
  -- a neighbourhood in which the segments stay where `F` is analytic
  have hev : ∀ᶠ w in 𝓝 (z₀, (0 : Fin n → ℂ)), ∀ s ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℂ F (c (w, (s : ℂ))) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have h1 : ContinuousAt (fun q : (((Fin d → ℂ) × (Fin n → ℂ)) × (Fin n → ℂ)) × ℝ =>
      c (q.1, (q.2 : ℂ))) ((z₀, 0), s) := by fun_prop
    refine h1.eventually (p := fun z => AnalyticAt ℂ F z) ?_
    simpa [c] using hF.eventually_analyticAt
  obtain ⟨U, hU, hUo, h0U⟩ := eventually_nhds_iff.1 hev
  let H : (Fin d → ℂ) × (Fin n → ℂ) → Fin n → Fin n → ℂ := fun z i j =>
    gradient (fun z => gradient F z j) z i
  have hG : ∀ z, AnalyticAt ℂ F z → ∀ j, AnalyticAt ℂ (fun z => gradient F z j) z :=
    fun z hz => analyticAt_pi_iff.1 (analyticAt_gradient hz)
  have hH : ∀ z, AnalyticAt ℂ F z → AnalyticAt ℂ H z := fun z hz =>
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j =>
      analyticAt_pi_iff.1 (analyticAt_gradient (hG z hz j)) i
  let ψ : (((Fin d → ℂ) × (Fin n → ℂ)) × (Fin n → ℂ)) × ℂ → Fin n → Fin n → ℂ :=
    fun p => (1 - p.2) • H (c p)
  have hψ : ∀ w ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ ψ (w, (s : ℂ)) := fun w hw s hs =>
    (analyticAt_const.sub analyticAt_snd).smul ((hH _ (hU w hw s hs)).comp (hc _))
  refine ⟨fun w => ∫ s in (0 : ℝ)..1, ψ (w, (s : ℂ)),
    FarTopology.SkeinFloer.analyticOnNhd_intervalIntegral hUo hψ _ h0U,
    eventually_of_mem (hUo.mem_nhds h0U) fun w hw => ?_⟩
  let L : (Fin n → Fin n → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M => ∑ i, ∑ j, w.2 i * M i j * w.2 j
      map_add' := fun M N => by simp [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a M => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
  have hL : ∀ M, L M = ∑ i, ∑ j, w.2 i * M i j * w.2 j := fun M => rfl
  have hΦ : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => F (c (w, (s : ℂ))) +
      (1 - (s : ℂ)) * ∑ j, gradient F (c (w, (s : ℂ))) j * w.2 j) (L (ψ (w, (s : ℂ)))) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have h1 : HasDerivAt (fun s : ℝ => 1 - (s : ℂ)) (-1) s := by
      simpa using (hasDerivAt_id (s : ℂ)).comp_ofReal.const_sub 1
    refine ((hasDerivAt_line (hU w hw s hs)).add (h1.mul (HasDerivAt.fun_sum fun j _ =>
      (hasDerivAt_line (hG _ (hU w hw s hs) j)).mul_const (w.2 j)))).congr_deriv ?_
    rw [hL, neg_one_mul, add_neg_cancel_left, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [ψ, H, c, Pi.smul_apply, smul_eq_mul]; ring
  have hcont : ContinuousOn (fun s : ℝ => ψ (w, (s : ℂ))) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_of_forall_continuousAt fun s hs =>
      (hψ w hw s hs).continuousAt.comp_of_eq (by fun_prop) rfl
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ
    ((L.continuous.comp_continuousOn hcont).intervalIntegrable)
  rw [L.intervalIntegral_comp_comm hcont.intervalIntegrable, hL] at hint
  rw [hint]
  simp [c]

/-- Four finite sums, the outer two exchanged with the inner two. -/
private theorem sum_reorder (T : Fin n → Fin n → Fin n → Fin n → ℂ) :
    ∑ k, ∑ l, ∑ i, ∑ j, T i j k l = ∑ i, ∑ j, ∑ k, ∑ l, T i j k l :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans
      Finset.sum_comm))

/-- **A small change in the square of the Jacobian ideal is a change of coordinates**: for a small
matrix `B` the function `F + ∑ ∂ᵢF Bᵢⱼ ∂ⱼF` is `F` at the point `q + C ∇F`, where the matrix `C`
depends holomorphically on the point and on `B`, and vanishes with `B`. -/
theorem exists_rightEquivalence (hF : AnalyticAt ℂ F z₀) :
    ∃ C : ((Fin d → ℂ) × (Fin n → ℂ)) × (Fin n → Fin n → ℂ) → Fin n → Fin n → ℂ,
      AnalyticAt ℂ C (z₀, 0) ∧ (∀ᶠ z in 𝓝 z₀, C (z, 0) = 0) ∧ ∀ᶠ w in 𝓝 (z₀, 0),
        F (w.1.1, w.1.2 + fun i => ∑ j, C w i j * gradient F w.1 j) =
          F w.1 + ∑ i, ∑ j, gradient F w.1 i * w.2 i j * gradient F w.1 j := by
  obtain ⟨R, hR, hT⟩ := exists_taylorRemainder hF
  -- the displacement of a point for a matrix
  let v : ((Fin d → ℂ) × (Fin n → ℂ)) × (Fin n → Fin n → ℂ) → Fin n → ℂ :=
    fun p i => ∑ j, p.2 i j * gradient F p.1 j
  have hent : ∀ i j (p : ((Fin d → ℂ) × (Fin n → ℂ)) × (Fin n → Fin n → ℂ)),
      AnalyticAt ℂ (fun p : ((Fin d → ℂ) × (Fin n → ℂ)) × (Fin n → Fin n → ℂ) => p.2 i j) p :=
    fun i j p => by
      have h : AnalyticAt ℂ (fun p : _ × (Fin n → Fin n → ℂ) => p.2 i) p :=
        analyticAt_pi_iff.1 analyticAt_snd i
      exact analyticAt_pi_iff.1 h j
  have hv : AnalyticAt ℂ v (z₀, 0) := analyticAt_pi_iff.2 fun i =>
    Finset.analyticAt_fun_sum _ fun j _ => (hent i j _).mul
      ((analyticAt_pi_iff.1 (analyticAt_gradient hF) j).comp_of_eq analyticAt_fst rfl)
  have hv0 : ∀ z, v (z, 0) = 0 := fun z => funext fun i => by simp [v]
  have hRv : AnalyticAt ℂ (fun p => R (p.1, v p)) (z₀, 0) :=
    hR.comp_of_eq (analyticAt_fst.prod hv) (by rw [hv0])
  -- the matrix that a matrix of displacements gives
  let Q : ((Fin d → ℂ) × (Fin n → ℂ)) × (Fin n → Fin n → ℂ) → Fin n → Fin n → ℂ :=
    fun p i j => ∑ k, ∑ l, p.2 k i * (R (p.1, v p) k l * p.2 l j)
  have hQt : ∀ k l j, AnalyticAt ℂ (fun p : ((Fin d → ℂ) × (Fin n → ℂ)) × (Fin n → Fin n → ℂ) =>
      R (p.1, v p) k l * p.2 l j) (z₀, 0) := fun k l j =>
    (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hRv k) l).mul (hent l j _)
  have hQ : AnalyticAt ℂ Q (z₀, 0) := analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j =>
    Finset.analyticAt_fun_sum _ fun k _ => Finset.analyticAt_fun_sum _ fun l _ =>
      (hent k i _).mul (hQt k l j)
  have hQ0 : ∀ z, Q (z, 0) = 0 := fun z => funext fun i => funext fun j => by simp [Q]
  have hQ' : HasFDerivAt Q (0 : ((Fin d → ℂ) × (Fin n → ℂ)) × (Fin n → Fin n → ℂ) →L[ℂ]
      Fin n → Fin n → ℂ) (z₀, 0) := by
    refine hasFDerivAt_pi'.2 fun i => hasFDerivAt_pi'.2 fun j => ?_
    refine (HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun l _ =>
      (hent k i (z₀, 0)).differentiableAt.hasFDerivAt.mul
        (hQt k l j).differentiableAt.hasFDerivAt).congr_fderiv ?_
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    refine ContinuousLinearMap.ext fun x => ?_
    show (0 : ℂ) * _ + (_ * (0 : ℂ)) * _ = 0
    rw [mul_zero, zero_mul, zero_mul, add_zero]
  have hΨ : HasFDerivAt (fun p => (p.1, p.2 + Q p)) ((ContinuousLinearEquiv.refl ℂ
      (((Fin d → ℂ) × (Fin n → ℂ)) × (Fin n → Fin n → ℂ)) :) : _ →L[ℂ] _) (z₀, 0) :=
    (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add hQ')).congr_fderiv (by ext <;> simp)
  obtain ⟨e, hz, -, he, -, hsymm, -⟩ := FarTopology.SkeinFloer.exists_biholomorphism
    (f := fun p => (p.1, p.2 + Q p)) (analyticAt_fst.prod (analyticAt_snd.add hQ)) hΨ
    Filter.univ_mem
  have he0 : ∀ z, e (z, 0) = (z, 0) := fun z => by simp only [he, hQ0, add_zero]
  have ht : (z₀, 0) ∈ e.target := he0 z₀ ▸ e.map_source hz
  have hs0 : e.symm (z₀, 0) = (z₀, 0) := by
    conv_lhs => rw [← he0 z₀]
    exact e.left_inv hz
  have hC : AnalyticAt ℂ (fun w => (e.symm w).2) (z₀, 0) :=
    analyticAt_snd.comp (hsymm _ ht)
  refine ⟨fun w => (e.symm w).2, hC, ?_, ?_⟩
  · have h : ∀ᶠ z in 𝓝 z₀, (z, (0 : Fin n → Fin n → ℂ)) ∈ e.source :=
      (Continuous.prodMk_left _).continuousAt.eventually_mem (e.open_source.mem_nhds hz)
    filter_upwards [h] with z hz'
    conv_lhs => rw [← he0 z]
    rw [e.left_inv hz']
  · have hw : ContinuousAt (fun w => (w.1, v (w.1, (e.symm w).2))) (z₀, (0 : Fin n → Fin n → ℂ)) :=
      continuousAt_fst.prodMk (hv.continuousAt.comp_of_eq (continuousAt_fst.prodMk hC.continuousAt)
        (by rw [hs0]))
    have hT' := hw.eventually (p := fun w => F (w.1.1, w.1.2 + w.2) = F w.1 +
      ∑ i, gradient F w.1 i * w.2 i + ∑ i, ∑ j, w.2 i * R w i j * w.2 j)
      (by simpa only [hs0, hv0] using hT)
    filter_upwards [hT', e.open_target.mem_nhds ht] with w h hwt
    have hr : ((e.symm w).1, (e.symm w).2 + Q (e.symm w)) = w := by
      simpa only [he] using e.right_inv hwt
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hr
    have h1 : (e.symm w).1 = w.1 := h1
    have h2 : (e.symm w).2 + Q (e.symm w) = w.2 := h2
    have hp : (w.1, (e.symm w).2) = e.symm w := Prod.ext h1.symm rfl
    refine h.trans ((add_assoc _ _ _).trans (congrArg (F w.1 + ·) ?_))
    simp only [← h2, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).trans
        (Finset.sum_congr rfl fun j _ => (mul_assoc ..).symm)
    · rw [hp]
      simp only [Q, h1, Finset.mul_sum, Finset.sum_mul]
      rw [← sum_reorder]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [v, h1]
      rw [Finset.sum_mul, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end RightEquivalence

/-!
### The potentials of holomorphic families of symplectic maps

Let `Ψ` be a holomorphic family of symplectic maps of `T*ℂⁿ` which keep the zero section, and let
them take the graph of the differential of `F (t, ·)` to that of `F (t₀, ·)`.  The Liouville form
`p dq` changes by the differential of a function, which vanishes to second order on the zero
section.  So `F (t, ·)` is the pull back of `F (t₀, ·)` along the graph, up to an element of the
square of the ideal of the partial derivatives.

#### Main results

* `FurtherNotions.PerverseFamilies.exists_potential_eq`: the functions of a family.
-/

section SymplecticFamilies

open Set Filter Topology Metric Matrix FurtherTheory.LagrangianFloer

open scoped Matrix.Norms.Operator

/-- With the first variable fixed, the derivative of a function of two variables is the restriction
of its derivative to the second factor. -/
theorem hasFDerivAt_fibre {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {G : X × Y → Z} {z : X × Y} (hG : DifferentiableAt ℂ G z) :
    HasFDerivAt (fun q => G (z.1, q)) ((fderiv ℂ G z).comp (ContinuousLinearMap.inr ℂ X Y)) z.2 :=
  hG.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)

/-- A function without derivative in the second variable does not depend on it, near a point. -/
theorem exists_ball_eq {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] {G : X × Y → ℂ} {z₀ : X × Y}
    (h : ∀ᶠ z in 𝓝 z₀, HasFDerivAt (fun q => G (z.1, q)) (0 : Y →L[ℂ] ℂ) z.2) :
    ∃ r > 0, ∀ t ∈ ball z₀.1 r, ∀ q ∈ ball z₀.2 r, ∀ q' ∈ ball z₀.2 r, G (t, q) = G (t, q') := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine ⟨r, hr, fun t ht q hq q' hq' => ?_⟩
  have h' : ∀ q ∈ ball z₀.2 r, HasFDerivAt (fun q => G (t, q)) (0 : Y →L[ℂ] ℂ) q := fun q hq =>
    h (t, q) (by rw [← ball_prod_same]; exact ⟨ht, hq⟩)
  let : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y
  exact (convex_ball z₀.2 r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
    (fun q hq => (h' q hq).differentiableAt.differentiableWithinAt)
    (fun q hq => by rw [fderivWithin_of_isOpen isOpen_ball hq, (h' q hq).fderiv]) hq hq'

variable {d n : ℕ} {Ψ : Coord d × (Coord n × Coord n) → Coord n × Coord n}
  {F : Coord d × Coord n → ℂ} {t₀ : Coord d} {q₀ : Coord n}

/-- **The potentials of a holomorphic family of symplectic maps.** If the maps keep the zero section
and take the graphs of the differentials of a family of functions to that of one of them, they take
this one to the others, up to the square of the ideal of the partial derivatives. -/
theorem exists_potential_eq (hF : AnalyticAt ℂ F (t₀, q₀)) (hη : gradient F (t₀, q₀) = 0)
    (hΨ : AnalyticAt ℂ Ψ (t₀, (q₀, 0)))
    (hsymp : ∀ᶠ a in 𝓝 (t₀, (q₀, (0 : Coord n))), ∀ u v : Coord n × Coord n,
      canonicalForm (fderiv ℂ Ψ a (0, u)) (fderiv ℂ Ψ a (0, v)) = canonicalForm u v)
    (hid : ∀ᶠ y in 𝓝 (q₀, (0 : Coord n)), Ψ (t₀, y) = y)
    (hzero : ∀ᶠ z in 𝓝 (t₀, q₀), (Ψ (z.1, (z.2, 0))).2 = 0)
    (hgraph : ∀ᶠ z in 𝓝 (t₀, q₀), (Ψ (z.1, (z.2, gradient F z))).2 =
      gradient F (t₀, (Ψ (z.1, (z.2, gradient F z))).1))
    {σ : Coord d → Coord n} (hσ : ContinuousAt σ t₀) (hσ0 : σ t₀ = q₀)
    (hσF : ∀ᶠ t in 𝓝 t₀, gradient F (t, σ t) = 0 ∧
      F (t, σ t) = F (t₀, (Ψ (t, (σ t, 0))).1)) :
    ∃ N : (Coord d × Coord n) × Coord n → Matrix (Fin n) (Fin n) ℂ,
      AnalyticAt ℂ N ((t₀, q₀), 0) ∧
      (∀ z : (Coord d × Coord n) × Coord n, z.1.1 = t₀ → N z = 0) ∧
      ∀ᶠ z in 𝓝 (t₀, q₀), F z = F (t₀, (Ψ (z.1, (z.2, gradient F z))).1) -
        gradient F z ⬝ᵥ N (z, gradient F z) *ᵥ gradient F z := by
  -- the primitive of the change of `p dq`, which vanishes on the zero section
  have hbase : Tendsto (fun a : Coord d × (Coord n × Coord n) => (a.1, a.2.1)) (𝓝 (t₀, (q₀, 0)))
      (𝓝 (t₀, q₀)) := Continuous.tendsto (by fun_prop) _
  obtain ⟨k, hk, hk0, hkΨ⟩ := ChartChains.exists_action (by rfl) hΨ hsymp (by
    filter_upwards [hbase.eventually hzero] with a h1 h2
    exact (congrArg (fun p => (Ψ (a.1, (a.2.1, p))).2) h2).trans h1)
  have hkd : ∀ᶠ a in 𝓝 (t₀, (q₀, (0 : Coord n))), ∃ α : Coord n × Coord n →L[ℂ] ℂ,
      HasFDerivAt (fun v => k (a.1, v)) α a.2 ∧
        ∀ v, α v = (Ψ a).2 ⬝ᵥ (fderiv ℂ Ψ a (0, v)).1 - a.2.2 ⬝ᵥ v.1 := by
    filter_upwards [hk.eventually_analyticAt, hkΨ] with a h1 h2
    refine ⟨_, hasFDerivAt_fibre h1.differentiableAt, fun v => (h2 v).trans ?_⟩
    simp [FarTopology.SkeinFloer.dotPairing_apply, dotProduct]
  -- it is constant for the parameter `t₀`
  obtain ⟨r₂, hr₂, h₂⟩ := exists_ball_eq (z₀ := ((0 : Coord 0), (q₀, (0 : Coord n))))
    (G := fun z => k (t₀, z.2)) (by
      have h1 : Tendsto (fun z : Coord 0 × (Coord n × Coord n) => (t₀, z.2)) (𝓝 (0, (q₀, 0)))
        (𝓝 (t₀, (q₀, 0))) := Continuous.tendsto (by fun_prop) _
      filter_upwards [h1.eventually (hkd.and hΨ.eventually_analyticAt),
        (continuous_snd.tendsto ((0 : Coord 0), (q₀, (0 : Coord n)))).eventually
          hid.eventually_nhds] with z ⟨⟨α, h2, hα⟩, h3⟩ h4
      refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      have h5 := (hasFDerivAt_fibre h3.differentiableAt).unique
        ((hasFDerivAt_id z.2).congr_of_eventuallyEq h4)
      have h6 : fderiv ℂ Ψ (t₀, z.2) (0, v) = v := congrArg (fun l => l v) h5
      simp [hα, h6, h4.self_of_nhds])
  -- it is a quadratic form
  let K : (Coord d × Coord n) × Coord n → ℂ := fun z => k (z.1.1, (z.1.2, z.2))
  have hq : AnalyticAt ℂ (fun z : (Coord d × Coord n) × Coord n => z.1.2) ((t₀, q₀), 0) :=
    analyticAt_snd.comp analyticAt_fst
  have hL : AnalyticAt ℂ (fun z : (Coord d × Coord n) × Coord n => (z.1.1, (z.1.2, z.2)))
    ((t₀, q₀), 0) := (analyticAt_fst.comp analyticAt_fst).prod (hq.prod analyticAt_snd)
  have hK : AnalyticAt ℂ K ((t₀, q₀), 0) := hk.comp_of_eq hL rfl
  obtain ⟨N, hN, hKN⟩ := exists_quadratic hK (Eventually.of_forall fun z => hk0 _ rfl) (by
    have h1 : Tendsto (fun z : Coord d × Coord n => (z.1, (z.2, (0 : Coord n)))) (𝓝 (t₀, q₀))
      (𝓝 (t₀, (q₀, 0))) := Continuous.tendsto (by fun_prop) _
    have h2 : Tendsto (fun z => (z, (0 : Coord n))) (𝓝 (t₀, q₀)) (𝓝 ((t₀, q₀), 0)) :=
      (Continuous.prodMk_left 0).tendsto _
    filter_upwards [h1.eventually hkd, hzero, h2.eventually hK.eventually_analyticAt]
      with z ⟨α, h3, hα⟩ h4 h5
    have h6 : HasFDerivAt (fun p => K (z, p)) (α.comp (ContinuousLinearMap.inr ℂ (Coord n)
      (Coord n))) 0 := h3.comp (0 : Coord n) (hasFDerivAt_prodMk_right z.2 0)
    refine (hasFDerivAt_fibre h5.differentiableAt).unique (h6.congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_))
    simp [hα, h4])
  -- the function `F z - F (t₀, ·) + k` does not depend on the point of the fibre
  have hη' : Tendsto (fun z => (z, gradient F z)) (𝓝 (t₀, q₀)) (𝓝 ((t₀, q₀), 0)) := by
    have := (continuousAt_id (x := (t₀, q₀))).prodMk (analyticAt_gradient hF).continuousAt
    rwa [ContinuousAt, hη] at this
  have hgr := hL.continuousAt.tendsto.comp hη'
  have hQ : Tendsto (fun z : Coord d × Coord n => (t₀, (Ψ (z.1, (z.2, gradient F z))).1))
      (𝓝 (t₀, q₀)) (𝓝 (t₀, q₀)) := by
    have h1 := (continuous_fst.tendsto _).comp (hΨ.continuousAt.tendsto.comp hgr)
    rw [hid.self_of_nhds] at h1
    exact tendsto_const_nhds.prodMk_nhds h1
  obtain ⟨r₃, hr₃, h₃⟩ := exists_ball_eq (z₀ := (t₀, q₀)) (G := fun z =>
      F z - F (t₀, (Ψ (z.1, (z.2, gradient F z))).1) + k (z.1, (z.2, gradient F z))) (by
    filter_upwards [hF.eventually_analyticAt, hQ.eventually hF.eventually_analyticAt,
      hgr.eventually hΨ.eventually_analyticAt, hgr.eventually hkd, hgraph]
      with z h3 h4 h5 ⟨α, h6, hα⟩ h7
    have h8 : HasFDerivAt (fun q => (q, gradient F (z.1, q))) ((ContinuousLinearMap.id ℂ
        (Coord n)).prod ((fderiv ℂ (gradient F) z).comp (ContinuousLinearMap.inr ℂ _ _))) z.2 :=
      (hasFDerivAt_id z.2).prodMk (hasFDerivAt_fibre (analyticAt_gradient h3).differentiableAt)
    have h9 := (hasFDerivAt_fibre h5.differentiableAt).comp z.2 h8
    have h10 := (hasFDerivAt_fibre h4.differentiableAt).comp z.2 (hasFDerivAt_fst.comp z.2 h9)
    refine (((hasFDerivAt_fibre h3.differentiableAt).sub h10).add (h6.comp z.2 h8)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    have h11 : ∀ w v, fderiv ℂ F w (0, v) = gradient F w ⬝ᵥ v := fderiv_apply_eq_sum
    simp [hα, h11, ← h7])
  have hσ' : Tendsto (fun t => (t, σ t)) (𝓝 t₀) (𝓝 (t₀, q₀)) := by
    have := (continuousAt_id (x := t₀)).prodMk hσ
    rwa [ContinuousAt, hσ0] at this
  have hball : ∀ᶠ z in 𝓝 (t₀, q₀), z.1 ∈ ball t₀ r₃ ∧ z.2 ∈ ball q₀ r₃ := by
    filter_upwards [ball_mem_nhds (t₀, q₀) hr₃] with z hz
    rwa [← ball_prod_same] at hz
  have hr := ((analyticAt_const (v := t₀)).prod hq).prod (analyticAt_snd (𝕜 := ℂ))
  refine ⟨fun w => N w - N ((t₀, w.1.2), w.2), hN.sub (hN.comp_of_eq hr rfl), fun w hw =>
    sub_eq_zero.2 (congrArg N (by rw [← hw])), ?_⟩
  have hrt : Tendsto (fun z : (Coord d × Coord n) × Coord n => ((t₀, z.1.2), z.2))
    (𝓝 ((t₀, q₀), 0)) (𝓝 ((t₀, q₀), 0)) := hr.continuousAt.tendsto
  filter_upwards [hball, (continuous_fst.tendsto (t₀, q₀)).eventually (hσF.and
      (hσ'.eventually hball)), hη'.eventually hKN, (hrt.comp hη').eventually hKN,
    ((continuous_snd.tendsto _).comp hgr).eventually (ball_mem_nhds _ hr₂)] with z h1 h2 h3 h4 h5
  have h6 := h₃ z.1 h1.1 z.2 h1.2 (σ z.1) h2.2.2
  have h7 : K ((t₀, z.2), gradient F z) = 0 :=
    (h₂ 0 (mem_ball_self hr₂) _ h5 _ (mem_ball_self hr₂)).trans (hk0 _ rfl)
  have h8 : K ((t₀, z.2), gradient F z) = gradient F z ⬝ᵥ
    N ((t₀, z.2), gradient F z) *ᵥ gradient F z := h4
  simp only [h2.1.1, h2.1.2, hk0 (z.1, (σ z.1, 0)) rfl] at h6
  rw [sub_mulVec, dotProduct_sub, ← h3, ← h8, h7]
  linear_combination h6

end SymplecticFamilies

end FurtherNotions.PerverseFamilies

end
