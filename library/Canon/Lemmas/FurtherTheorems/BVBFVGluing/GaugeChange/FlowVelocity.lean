/-
The velocity of the state along a change of representatives, in every dimension.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.ResidualOperator
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.Leg

/-!
# The velocity of a change of representatives

Moving the representatives of the residual fields by the changes of test forms, and the propagator
by the products that go with them, moves the state by a value of the operator of the master
equation with the derivation by the differential of the residual fields.  The operator commutes with
the inclusion of test coordinates in every dimension, so this holds for a boundary of points too.

## Main results

* `FurtherTheorems.BVBFVGluing.master_derivation_primitiveField`
* `FurtherTheorems.BVBFVGluing.hasDerivAt_state_flow_of_all`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open _root_.BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  (target : T → W.Res)
  (htarget : ∀ t, cond (inA t) (n + 1 - W.deg (target t)) (W.deg (target t)) = p t + 1)
  {ι : Type} [Fintype ι]

open Classical in
/-- **The primitive field on a solution of the master equation with test coordinates.** -/
theorem master_derivation_primitiveField (V : Interaction n P.M ι)
    {f : List ((withTests W inA hp β).variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals ((withTests W inA hp β).variables ι) StateRing)
    (hdead : ∀ (i : ι) (te : T × Bool) (m : List ((withTests W inA hp β).variables ι).Point),
      (∃ x ∈ m, x.1 = Sum.inl (inA te.1, i, Sum.inr te)) → f m = 0)
    (hmaster : ∀ (i : ℕ) k,
      PowerSeries.coeff i (masterOperator V (withTests W inA hp β) P.boundaryOrientation f k +
        constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
          derivation (testsDifferential W inA hp β ι) f k) = 0)
    (l : List (W.gaugeData.variables ι).Point) :
    let L := primitiveField W (β := β) (hp := hp) target htarget ι
    let D := testsDifferential W inA hp β ι
    let ξ := fun k => derivation L f (k.map (includeResidual W inA hp β))
    let m := l.map (includeResidual W inA hp β)
    let c₁ := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
    masterOperator V W.gaugeData P.boundaryOrientation ξ l +
        c₁ * derivation (residualDifferential W ι) ξ l =
      c₁ * (derivation (composeField L D) f m + derivation (composeField D L) f m) +
        constantCoefficient 1 2 * laplacianCommutator L f m := by
  intro L D ξ m c₁
  set oN := P.boundaryOrientation
  set a : StateRing := constantCoefficient 1 2
  have hΩψ : boundaryOperator V (withTests W inA hp β) oN f =
      (-a) • residualLaplacian (withTests W inA hp β) f + (-c₁) • derivation D f :=
    funext fun k => by
      have h : masterOperator V (withTests W inA hp β) oN f k + c₁ * derivation D f k = 0 :=
        PowerSeries.ext fun i => hmaster i k
      simp only [masterOperator, Pi.add_apply] at h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination h
  have hanti : derivation D (derivation L f) m + derivation L (derivation D f) m =
      derivation (composeField D L) f m + derivation (composeField L D) f m := by
    simpa using congrFun (derivation_anticommutator odd_one odd_neg_one L D f) m
  have hW : boundaryOperator V W.gaugeData oN ξ l =
      -derivation L (boundaryOperator V (withTests W inA hp β) oN f) m :=
    (boundaryOperator_includeResidual W V (derivation_mem L hf) l).trans
      (boundaryOperator_odd_derivation P.isClopen_aPart odd_one hf
        (movesResidual_primitiveField W target htarget ι) m)
  have hD : derivation (residualDifferential W ι) ξ l = derivation D (derivation L f) m :=
    (derivation_testsDifferential_includeResidual W (derivation L f) l).symm
  have h₃ : derivation L ((-a) • residualLaplacian (withTests W inA hp β) f +
      (-c₁) • derivation D f) m =
      -a * derivation L (residualLaplacian (withTests W inA hp β) f) m -
        c₁ * derivation L (derivation D f) m := by
    rw [derivation_add, derivation_smul, derivation_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hΔ := residualLaplacian_derivation_includeResidual W (hp := hp) (β := β) target htarget
    hdead l
  simp only [masterOperator, Pi.add_apply]
  rw [hW, hΩψ, h₃, ← hΔ, hD, ← residualLaplacian_odd_derivation odd_one L f m]
  linear_combination c₁ * hanti

variable {η : P.PairForm n}
  {χ : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ}
  {χd : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ}
  [DecidableEq ι] {V : Interaction n P.M ι}
  (hcme : V.SatisfiesCME) (hV : V.IsUnimodular) (hη : IsComplexForms W η χ χd)
  (hhidden : HiddenFacesVanish V (W.gaugeData.withForms η χ χd))
  (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
  (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
    Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0)
  {μ : P.PairForm n}
  (hμ : ∀ q : P.M × P.M,
    ∀ u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      μ q u = ∑ t, (leafPairSign n p inA t : ℝ) *
        (-1) ^ ((withTests W inA hp β).deg (leafPairLeft W target t) + 1) *
          crossValue (complexChi W inA hp β χ (leafPairLeft W target t) q.1)
            (complexChiDual W inA hp β χd (leafPairRight W target t) q.2) u)

include hcme hV hη hhidden hβ hβ0 hμ

open Classical in
/-- **The velocity is exact.** -/
theorem coeff_master_flowPrimitive_of_all (K : ℕ) (l : List (W.gaugeData.variables ι).Point) :
    let m := l.map (includeResidual W inA hp β)
    let H := complexTests W inA hp β η χ χd
    let ξ := flowPrimitive W (β := β) (hp := hp) target htarget η χ χd V
    PowerSeries.coeff K (masterOperator V W.gaugeData P.boundaryOrientation ξ l +
        constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
          derivation (residualDifferential W ι) ξ l) =
      hbarMonomial ((-1) ^ (n + 1) * Complex.I) 1 *
        (PowerSeries.coeff K (derivation (flowField W (β := β) (hp := hp) target htarget ι)
            (feynmanState V H P.orientation P.boundaryOrientation) m) -
          (K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial,
            ∑ Γ ∈ Finset.univ.filter (IsGraph V H τ m),
              hbarMonomial (graphConstant Γ *
                ∑ i ∈ edgeSlotSet Γ, configurationIntegral P.orientation P.boundaryOrientation
                  (edgeFormTerm μ Γ i)) (graphExponent Γ)) := by
  intro m H ξ
  have hG : IsStokesGaugeData P H := hη.isStokesGaugeData_complexTests hβ
  have hψ : feynmanState V H P.orientation P.boundaryOrientation ∈
      formalFunctionals ((withTests W inA hp β).variables ι) StateRing :=
    feynmanState_mem_formalFunctionals (G := H) hG.deg_le (hG.feynmanStateConverges V)
  set ψ := feynmanState V H P.orientation P.boundaryOrientation
  refine (congrArg (PowerSeries.coeff K) (master_derivation_primitiveField W target htarget V hψ
    (fun _ _ _ hm => feynmanState_complexTests_dead V hm)
    (fun i k => hη.coeff_master_complexTests_add_derivation_eq_zero hβ hcme hV hhidden hβ0 i k)
    l)).trans ?_
  rw [← derivation_flowField W target htarget, laplacianCommutator_primitiveField W target htarget
    hψ]
  have hr : ∀ t, (withTests W inA hp β).deg (leafPairRight W target t) =
      (withTests W inA hp β).deg (leafPairLeft W target t) + 1 := by
    intro t
    have := htarget t
    have := hp t
    have := W.deg_le (target t)
    cases hb : inA t <;>
      simp [leafPairLeft, leafPairRight, withTests, probeDegree, hb] at * <;> omega
  have hE := coeff_sum_feynmanState_pairList (G := H) hV hG.deg_le (hG.feynmanStateConverges V)
    (r := leafPairLeft W target) (r' := leafPairRight W target) hr hμ K m
  set c₁ : StateRing := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  have hcc : constantCoefficient 1 2 = -(c₁ * c₁) := by
    rw [constantCoefficient_mul, ← neg_one_mul (constantCoefficient _ _),
      show (-1 : StateRing) = constantCoefficient (-1) 0 by
        simp [constantCoefficient, hbarMonomial],
      constantCoefficient_mul]
    congr 1
    rw [mul_mul_mul_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, Complex.I_mul_I]
    ring
  rw [hcc, map_add, neg_mul, map_neg, mul_assoc, coeff_constantCoefficient_mul,
    coeff_constantCoefficient_mul, mul_sub, sub_eq_add_neg]
  refine congrArg₂ (· + ·) rfl (congrArg Neg.neg (congrArg
    (fun z => hbarMonomial ((-1) ^ (n + 1) * Complex.I) 1 * z) ?_))
  refine Eq.trans ?_ hE
  refine congrArg (PowerSeries.coeff K) (congrArg (c₁ * ·)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => congrArg₂ (· * ·) ?_ ?_))
  · simp [constantCoefficient, hbarMonomial]
  · rfl

include htarget in
open Classical in
/-- **The velocity of the state**: the value of the master operator with the derivation by the
differential at the primitive. -/
theorem hasDerivAt_state_flow_of_all
    (hμs : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ)
    {χS : ℝ → ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ}
    {χdS : ℝ → ∀ r,
      (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ}
    (hχ : ∀ s r x (w : Fin (W.deg r) → EuclideanSpace ℝ (Fin (n + 1))),
      χS s r x w = χ r x w + s * flowFormA W (inA := inA) (hp := hp) (β := β) target r x w)
    (hχd : ∀ s r x (w : Fin (n + 1 - W.deg r) → EuclideanSpace ℝ (Fin (n + 1))),
      χdS s r x w = χd r x w + s * flowFormB W (inA := inA) (hp := hp) (β := β) target r x w)
    (K : ℕ) (e : ℤ) (l : List (W.gaugeData.variables ι).Point) :
    let ξ := constantCoefficient ((-1) ^ (n + 1) * Complex.I)⁻¹ (-1) •
      flowPrimitive W (β := β) (hp := hp) target htarget η χ χd V
    HasDerivAt (fun s : ℝ => seriesCoefficient K e
        (feynmanState V (W.gaugeData.withForms (η + -s • μ) (χS s) (χdS s))
          P.orientation P.boundaryOrientation l))
      (seriesCoefficient K e (masterOperator V W.gaugeData P.boundaryOrientation ξ l +
        constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
          derivation (residualDifferential W ι) ξ l)) 0 := by
  intro ξ
  let H := complexTests W inA hp β η χ χd
  have hG : IsStokesGaugeData P H := hη.isStokesGaugeData_complexTests hβ
  have hconv : ∀ s : ℝ, FeynmanStateConverges V (complexTests W inA hp β (η + -s • μ) χ χd)
      P.orientation P.boundaryOrientation := by
    intro s k τ m Pg hPg
    obtain ⟨L, ς, hL, heq⟩ := exists_graphIntegrand_eq
      (G := complexTests W inA hp β (η + -s • μ) χ χd) hG.smooth_chi hG.smooth_chiDual Pg hPg
    rw [funext fun x => funext fun y => funext fun w => heq x y w]
    refine isConfigurationIntegrable_regular rfl ?_ L hL ς
    have h := hη.smooth_eta.sub (isSmoothOnTwoPoints_of_isSmoothForm (hμs.const_smul (-s)).neg)
    rwa [sub_neg_eq_add] at h
  set ψ : ℝ → List ((withTests W inA hp β).variables ι).Point → StateRing := fun s =>
    feynmanState V (complexTests W inA hp β (η + -s • μ) χ χd) P.orientation P.boundaryOrientation
  have hψ : ∀ s, ψ s ∈ formalFunctionals ((withTests W inA hp β).variables ι) StateRing := fun s =>
    feynmanState_mem_formalFunctionals (G := complexTests W inA hp β (η + -s • μ) χ χd)
      hG.deg_le (hconv s)
  have hedge := fun m => (hasDerivAt_seriesCoefficient_feynmanState (V := V) (G := H) (μ := μ) rfl
    hG.smooth_eta hG.smooth_chi hG.smooth_chiDual (isSmoothOnTwoPoints_of_isSmoothForm hμs) K e
    m)
  have hd := hasDerivAt_comap_scaled (L := flowMove W (β := β) (hp := hp) target htarget)
    (apply_flowMove W target htarget) K e (f := ψ) (fun s => (hψ s).2.1)
    (f' := fun m => -_) (fun m => by
      have h := (hedge m).scomp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) neg_zero.symm
      exact h.congr_deriv (neg_one_smul ℝ _)) l
  refine (hd.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
  · exact congrArg (seriesCoefficient K e) (congrFun
      (comap_flowMove_feynmanState W target htarget (s := s) (η' := η + -s • μ)
        (χ' := χS s) (χd' := χdS s) (hχ s) (hχd s) (hconv s)) l).symm
  have h := coeff_master_flowPrimitive_of_all W target htarget hcme hV hη hhidden hβ hβ0 hμ K l
  have hc : ((-1 : ℂ) ^ (n + 1) * Complex.I) ≠ 0 := by simp
  rw [StateScaling.masterOperator_smul, Pi.smul_apply, smul_eq_mul, derivation_smul,
    Pi.smul_apply, smul_eq_mul, mul_left_comm, ← mul_add, seriesCoefficient, seriesCoefficient,
    coeff_constantCoefficient_mul, h, ← mul_assoc, hbarMonomial_mul, inv_mul_cancel₀ hc,
    show (-1 : ℤ) + 1 = 0 from rfl,
    show hbarMonomial 1 0 = (1 : LaurentPolynomial ℂ) by simp [hbarMonomial], one_mul,
    AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply]
  have h0 : ψ 0 = feynmanState V H P.orientation P.boundaryOrientation := by
    have he : η + -(0 : ℝ) • μ = η := by simp
    show feynmanState V (complexTests W inA hp β (η + -(0 : ℝ) • μ) χ χd) _ _ = _
    rw [he]
  rw [h0, neg_add_eq_sub]

end FurtherTheorems.BVBFVGluing

end
