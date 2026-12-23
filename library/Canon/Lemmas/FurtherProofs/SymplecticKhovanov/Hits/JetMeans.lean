/-
Values and derivatives of a function along a disc, at a moving point, as integrals over a circle.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Smooth
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Residues

/-!
# Jets of a function along a disc

A function that is holomorphic along the discs near a given one has its value and its derivative at
a point given by Cauchy's integrals over a circle about it.  These integrals are smooth functions of
the section and the point together.

## Main definitions

* `SeidelSmith.cauchyJet a r o q F`: the integral for the derivative of order `o` of `F` at `q`.
* `SeidelSmith.jetMean f Φ a r o q`: this integral for the function `f` along sections.

## Main results

* `SeidelSmith.cauchyJet_eq`: the value of the integrals.
* `SeidelSmith.contDiffOn_jetMean`: smoothness, and the derivative in the section.
-/

open Set Metric MeasureTheory HeegaardFloer FloerAnalysis Filter SymplecticKhovanov
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)
open scoped Manifold ContDiff ENNReal BoundedContinuousFunction Topology Real

noncomputable section

namespace SeidelSmith

/-- Cauchy's integral over the circle of radius `r` about `a` for the derivative of order `o` of the
function `F` at the point `q`, for `o` at most one. -/
def cauchyJet (a : ℂ) (r : ℝ) (o : ℕ) (q : ℂ) (F : ℂ → ℂ) : ℂ :=
  (2 * π * Complex.I : ℂ)⁻¹ • ∮ w in C(a, r), ((w - q) ^ (o + 1))⁻¹ • F w

/-- The integrals depend only on the values on the circle. -/
theorem cauchyJet_congr {a q : ℂ} {r : ℝ} (hr : 0 ≤ r) {o : ℕ} {F G : ℂ → ℂ}
    (h : EqOn F G (sphere a r)) : cauchyJet a r o q F = cauchyJet a r o q G := by
  rw [cauchyJet, cauchyJet, circleIntegral.integral_congr hr fun w hw => by rw [h hw]]

/-- **Cauchy's integrals** of a holomorphic function. -/
theorem cauchyJet_eq {a q : ℂ} {r : ℝ} {U : Set ℂ} (hU : IsOpen U) (ha : closedBall a r ⊆ U)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) (hq : q ∈ ball a r) {o : ℕ} (ho : o ≤ 1) :
    cauchyJet a r o q F = deriv^[o] F q := by
  obtain rfl | rfl : o = 0 ∨ o = 1 := by omega
  · have h := (hF.diffContOnCl_ball ha).circleIntegral_sub_inv_smul hq
    simp only [cauchyJet, zero_add, pow_one, h]
    rw [smul_smul, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul]
    rfl
  · exact Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable hU ha hF hq

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The integrand at the angle `b.1`, the parameter `b.2.1` and the value `b.2.2` of the section. -/
def jetIntegrand (f : X → ℂ) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (a : ℂ) (r : ℝ) (o : ℕ) (q : P → ℂ)
    (b : ℝ × P × (Fin d → ℂ)) : ℂ :=
  (2 * π * Complex.I : ℂ)⁻¹ • deriv (circleMap a r) b.1 •
    ((circleMap a r b.1 - q b.2.1) ^ (o + 1))⁻¹ •
      f (Φ (Complex.equivRealProdCLM (circleMap a r b.1), b.2.2))

theorem cauchyJet_eq_integral {a b : ℂ} {r : ℝ} {o : ℕ} {F : ℂ → ℂ} :
    cauchyJet a r o b F = ∫ θ in Ioc 0 (2 * π), (2 * π * Complex.I : ℂ)⁻¹ •
      deriv (circleMap a r) θ • ((circleMap a r θ - b) ^ (o + 1))⁻¹ • F (circleMap a r θ) := by
  rw [integral_smul, cauchyJet, circleIntegral, intervalIntegral.integral_of_le (by positivity)]

/-- The chain rule for a function along a chart family. -/
theorem hasFDerivAt_chart {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V) {O : Set X}
    (hO : IsOpen O) {f : X → W} (hf : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ f O) {κ : ℝ × ℝ}
    {e : Fin d → ℂ} (he : (κ, e) ∈ V) (heO : Φ (κ, e) ∈ O) :
    HasFDerivAt (fun e => f (Φ (κ, e)))
      ((derivAt (E := Fin d → ℂ) f (Φ (κ, e))).comp (GLUB.fibreDeriv Φ (κ, e))) e := by
  have h1 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) f (Φ (κ, e)) :=
    (hf.contMDiffAt (hO.mem_nhds heO)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (κ, e) :=
    (hΦ.contMDiffAt (hV.mem_nhds he)).mdifferentiableAt (by simp)
  have h3 : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) (fun e => (κ, e)) e
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) := (hasFDerivAt_prodMk_right κ e).hasMFDerivAt
  exact (HasMFDerivAt.comp e h1.hasMFDerivAt (h2.hasMFDerivAt.comp _ h3)).hasFDerivAt

section Integrand

variable {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} (hV : IsOpen V)
  (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V) {O : Set X} (hO : IsOpen O)
  {f : X → ℂ} (hf : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ f O) {q : P → ℂ} (hq : ContDiff ℝ ∞ q)
  {a : ℂ} {r : ℝ} {o : ℕ}

include hV hΦ hO hf hq

/-- The integrand is smooth. -/
theorem contDiffOn_jetIntegrand :
    let O' := {b : ℝ × P × (Fin d → ℂ) | circleMap a r b.1 ≠ q b.2.1 ∧
      (Complex.equivRealProdCLM (circleMap a r b.1), b.2.2) ∈ V ∧
        Φ (Complex.equivRealProdCLM (circleMap a r b.1), b.2.2) ∈ O}
    IsOpen O' ∧ ContDiffOn ℝ ∞ (jetIntegrand f Φ a r o q) O' := by
  intro O'
  have hκ : ContDiff ℝ ∞ fun b : ℝ × P × (Fin d → ℂ) =>
      (Complex.equivRealProdCLM (circleMap a r b.1), b.2.2) :=
    (Complex.equivRealProdCLM.contDiff.comp ((contDiff_circleMap a r).comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_snd)
  have hfΦ : ContDiffOn ℝ ∞ (fun b => f (Φ b)) (V ∩ Φ ⁻¹' O) :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp (hΦ.mono inter_subset_left) fun b hb => hb.2)
  refine ⟨(isOpen_ne_fun (by fun_prop) (hq.continuous.comp (by fun_prop))).inter
    ((hΦ.continuousOn.isOpen_inter_preimage hV hO).preimage hκ.continuous), ?_⟩
  have h2 : ContDiffOn ℝ ∞ (fun b : ℝ × P × (Fin d → ℂ) =>
      ((circleMap a r b.1 - q b.2.1) ^ (o + 1))⁻¹) O' :=
    (((((contDiff_circleMap a r).comp contDiff_fst).sub (hq.comp (contDiff_fst.comp
      contDiff_snd))).pow _).contDiffOn).inv fun b hb => pow_ne_zero _ (sub_ne_zero.2 hb.1)
  have h3 : ContDiffOn ℝ ∞ (fun b : ℝ × P × (Fin d → ℂ) => deriv (circleMap a r) b.1) O' := by
    simp only [deriv_circleMap]
    exact (((contDiff_circleMap 0 r).comp contDiff_fst).mul contDiff_const).contDiffOn
  exact contDiffOn_const.mul (h3.mul (h2.mul (hfΦ.comp hκ.contDiffOn fun b hb => hb.2)))

/-- The derivative of the integrand in the section. -/
theorem fderiv_jetIntegrand {θ : ℝ} {t : P} {e : Fin d → ℂ} (hqa : circleMap a r θ ≠ q t)
    (hqV : (Complex.equivRealProdCLM (circleMap a r θ), e) ∈ V)
    (hqO : Φ (Complex.equivRealProdCLM (circleMap a r θ), e) ∈ O) (v : Fin d → ℂ) :
    fderiv ℝ (fun b => jetIntegrand f Φ a r o q (θ, b)) (t, e) (0, v) =
      (2 * π * Complex.I : ℂ)⁻¹ • deriv (circleMap a r) θ •
        ((circleMap a r θ - q t) ^ (o + 1))⁻¹ •
          derivAt (E := Fin d → ℂ) f (Φ (Complex.equivRealProdCLM (circleMap a r θ), e))
            (GLUB.fibreDeriv Φ (Complex.equivRealProdCLM (circleMap a r θ), e) v) := by
  have h8 : HasFDerivAt (fun e => jetIntegrand f Φ a r o q (θ, t, e))
      ((2 * π * Complex.I : ℂ)⁻¹ • deriv (circleMap a r) θ •
        ((circleMap a r θ - q t) ^ (o + 1))⁻¹ •
          (derivAt (E := Fin d → ℂ) f (Φ (Complex.equivRealProdCLM (circleMap a r θ), e))).comp
            (GLUB.fibreDeriv Φ (Complex.equivRealProdCLM (circleMap a r θ), e))) e :=
    (((hasFDerivAt_chart hV hΦ hO hf hqV hqO).const_smul
      ((circleMap a r θ - q t) ^ (o + 1))⁻¹).const_smul
        (deriv (circleMap a r) θ)).const_smul (2 * π * Complex.I : ℂ)⁻¹
  obtain ⟨hO', hs⟩ := contDiffOn_jetIntegrand (a := a) (r := r) (o := o) hV hΦ hO hf hq
  have h9 : DifferentiableAt ℝ (jetIntegrand f Φ a r o q) (θ, t, e) :=
    (hs.contDiffAt (hO'.mem_nhds (by
      rw [mem_ofPred_eq]
      exact ⟨hqa, hqV, hqO⟩))).differentiableAt (by simp)
  have h10 := h9.hasFDerivAt.comp (t, e) (hasFDerivAt_prodMk_right θ (t, e))
  have h11 := h10.comp e (hasFDerivAt_prodMk_right t e)
  rw [show (fun b => jetIntegrand f Φ a r o q (θ, b)) =
      jetIntegrand f Φ a r o q ∘ Prod.mk θ from rfl,
    h10.fderiv]
  exact DFunLike.congr_fun (h11.unique h8) v

end Integrand

/-- The integral for the derivative of order `o`, at a point `q` that depends on a parameter, of the
function `f` along a section. -/
def jetMean (f : X → ℂ) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (a : ℂ) (r : ℝ) (o : ℕ) (q : P → ℂ)
    (z : P × StripSections d p) : ℂ :=
  cauchyJet a r o (q z.1) fun w =>
    f (Φ (Complex.equivRealProdCLM w, CR.rep z.2 (Complex.equivRealProdCLM w)))

/-- **The integrals are smooth** in the parameter and the section, and their derivative in the
section is the integral of the derivative of the function. -/
theorem contDiffOn_jetMean [FiniteDimensional ℝ P] (hp : 2 < p) (hp' : p ≠ ⊤)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V) {O : Set X}
    (hO : IsOpen O) {f : X → ℂ} (hf : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ f O) {q : P → ℂ}
    (hq : ContDiff ℝ ∞ q) {a : ℂ} {r : ℝ} (hr : 0 ≤ r) (ha : ∀ w ∈ sphere a r, w.re ∈ Icc (0 : ℝ) 1)
    (o : ℕ) :
    let D := {z : P × StripSections d p | ∀ w ∈ sphere a r, w ≠ q z.1 ∧
      (Complex.equivRealProdCLM w, CR.rep z.2 (Complex.equivRealProdCLM w)) ∈ V ∧
        Φ (Complex.equivRealProdCLM w, CR.rep z.2 (Complex.equivRealProdCLM w)) ∈ O}
    IsOpen D ∧ ContDiffOn ℝ ∞ (jetMean f Φ a r o q) D ∧ ∀ z ∈ D, ∀ ζ,
      fderiv ℝ (jetMean f Φ a r o q) z (0, ζ) = cauchyJet a r o (q z.1) fun w =>
        derivAt (E := Fin d → ℂ) f
          (Φ (Complex.equivRealProdCLM w, CR.rep z.2 (Complex.equivRealProdCLM w)))
          (GLUB.fibreDeriv Φ (Complex.equivRealProdCLM w, CR.rep z.2 (Complex.equivRealProdCLM w))
            (CR.rep ζ (Complex.equivRealProdCLM w))) := by
  intro D
  let κ : C(ℝ, ℝ × ℝ) := ⟨fun θ => Complex.equivRealProdCLM (circleMap a r θ), by fun_prop⟩
  have hκ : ∀ θ, κ θ ∈ HeegaardFloer.strip := fun θ =>
    ⟨ha _ (circleMap_mem_sphere a hr θ), mem_univ _⟩
  -- the sections along the circle, with the parameter
  let c : P →L[ℝ] ℝ →ᵇ P := LinearMap.mkContinuous
    ⟨⟨fun t => .const ℝ t, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun t => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_const_le t)
  let j : P × StripSections d p →L[ℝ] ℝ →ᵇ P × (Fin d → ℂ) :=
    ((ContinuousLinearMap.inl ℝ P (Fin d → ℂ)).compLeftContinuousBounded ℝ).comp
      (c.comp (ContinuousLinearMap.fst ℝ P _)) +
    ((ContinuousLinearMap.inr ℝ P (Fin d → ℂ)).compLeftContinuousBounded ℝ).comp
      ((BoundedContinuousFunction.compContinuousCLM _ ℝ κ).comp
        ((TR.stripEval hp hp').comp (ContinuousLinearMap.snd ℝ P _)))
  have hj : ∀ z θ, j z θ = (z.1, CR.rep z.2 (κ θ)) := fun z θ => by
    have h1 : TR.stripEval hp hp' z.2 (κ θ) = CR.rep z.2 (κ θ) := by
      rw [TR.stripEval_apply, TR.stripClamp_of_mem (hκ θ)]
    refine Prod.ext (add_zero z.1) ((zero_add _).trans h1)
  obtain ⟨hO', hg⟩ := contDiffOn_jetIntegrand (a := a) (r := r) (o := o) hV hΦ hO hf hq
  obtain ⟨h1, h2, h3⟩ := contDiffOn_integral (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))
    (μ := volume.restrict (Ioc 0 (2 * π))) (by
      rw [Measure.restrict_apply measurableSet_Icc.compl,
        (disjoint_compl_left_iff_subset.2 Ioc_subset_Icc_self).inter_eq, measure_empty])
    (c := fun _ => ContinuousLinearMap.id ℝ ℂ) continuous_const hO' hg j
  have hD : {z | ∀ θ ∈ Icc 0 (2 * π), (θ, j z θ) ∈ {b : ℝ × P × (Fin d → ℂ) |
      circleMap a r b.1 ≠ q b.2.1 ∧ (Complex.equivRealProdCLM (circleMap a r b.1), b.2.2) ∈ V ∧
        Φ (Complex.equivRealProdCLM (circleMap a r b.1), b.2.2) ∈ O}} = D := by
    ext z
    simp only [mem_ofPred_eq, hj]
    constructor
    · intro h w hw
      rw [← abs_of_nonneg hr, ← image_circleMap_Ioc] at hw
      obtain ⟨θ, hθ, rfl⟩ := hw
      exact h θ (Ioc_subset_Icc_self hθ)
    · exact fun h θ _ => h _ (circleMap_mem_sphere a hr θ)
  have hval : (fun z => ∫ θ in Ioc 0 (2 * π), ContinuousLinearMap.id ℝ ℂ
      (jetIntegrand f Φ a r o q (θ, j z θ))) = jetMean f Φ a r o q := funext fun z => by
    rw [jetMean, cauchyJet_eq_integral]
    simp only [hj]
    rfl
  rw [hD, hval] at h2
  refine ⟨hD ▸ h1, h2, fun z hz ζ => ?_⟩
  rw [← hval]
  refine (h3 z (hD.symm.subset hz) (0, ζ)).trans ?_
  rw [cauchyJet_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  obtain ⟨hqa, hqV, hqO⟩ := hz _ (circleMap_mem_sphere a hr θ)
  beta_reduce
  rw [hj, hj]
  exact fderiv_jetIntegrand hV hΦ hO hf hq hqa hqV hqO _

end SeidelSmith
