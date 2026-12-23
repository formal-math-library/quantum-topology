/-
Changes of representatives are exact, in every dimension.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.ExactPath
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.FlowVelocity
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.Primitives

/-!
# Changes of representatives are exact

For primitives `a`, `b` of the two sides of a space of residual fields the state of the changed
representatives, with the propagator moved by the products that go with them, differs from that of
the space by a value of the operator of the master equation with the derivation by the differential.
Here the boundary may be a set of points.

## Main results

* `FurtherTheorems.BVBFVGluing.exists_primitive_flow_of_all`
* `FurtherTheorems.BVBFVGluing.exists_primitive_changeForms_of_all`
-/

open Set
open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology FieldTheoryResults.BV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open _root_.BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

section Flow

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  (target : T → W.Res)
  (htarget : ∀ t, cond (inA t) (n + 1 - W.deg (target t)) (W.deg (target t)) = p t + 1)
  {ι : Type}

variable [Fintype ι] [DecidableEq ι] {η₀ μ : P.PairForm n}
  {χS : ℝ → ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ}
  {χdS : ℝ → ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ}

include htarget in
open Classical in
/-- **The change along the flow is exact** in every dimension. -/
theorem exists_primitive_flow_of_all {V : Interaction n P.M ι} (hcme : V.SatisfiesCME)
    (hV : V.IsUnimodular) (hflow : ∀ s, IsComplexForms W (η₀ + -s • μ) (χS s) (χdS s))
    (hhidden : ∀ s, HiddenFacesVanish V (W.gaugeData.withForms (η₀ + -s • μ) (χS s) (χdS s)))
    (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
    (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0)
    (hμs : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ)
    (hμ : ∀ s (q : P.M × P.M),
      ∀ u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        μ q u = ∑ t, (leafPairSign n p inA t : ℝ) *
          (-1) ^ ((withTests W inA hp β).deg (leafPairLeft W target t) + 1) *
            crossValue (complexChi W inA hp β (χS s) (leafPairLeft W target t) q.1)
              (complexChiDual W inA hp β (χdS s) (leafPairRight W target t) q.2) u)
    (hχ : ∀ s r x (w : Fin (W.deg r) → EuclideanSpace ℝ (Fin (n + 1))),
      χS s r x w = χS 0 r x w + s * flowFormA W (inA := inA) (hp := hp) (β := β) target r x w)
    (hχd : ∀ s r x (w : Fin (n + 1 - W.deg r) → EuclideanSpace ℝ (Fin (n + 1))),
      χdS s r x w = χdS 0 r x w + s * flowFormB W (inA := inA) (hp := hp) (β := β) target r x w) :
    ∃ ζ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing,
      ∀ l, masterOperator V W.gaugeData P.boundaryOrientation ζ l +
          constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
            derivation (residualDifferential W ι) ζ l =
        feynmanState V (W.gaugeData.withForms (η₀ + -(1 : ℝ) • μ) (χS 1) (χdS 1))
            P.orientation P.boundaryOrientation l -
          feynmanState V (W.gaugeData.withForms η₀ (χS 0) (χdS 0)) P.orientation
            P.boundaryOrientation l := by
  obtain ⟨ζ, hζ, h⟩ := exists_primitive_of_hasDerivAt_of_all V W.gaugeData P.boundaryOrientation
    (R := fun l F => constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
      derivation (residualDifferential W ι) F l)
    (fun l => (isFiniteLinear_derivation _ l).constMul _)
    (flowWindow W (hp := hp) (β := β) target htarget V)
    (ξ := fun t => constantCoefficient ((-1) ^ (n + 1) * Complex.I)⁻¹ (-1) •
      flowPrimitive W (β := β) (hp := hp) target htarget (η₀ + -t • μ) (χS t) (χdS t) V)
    (y := fun t => feynmanState V (W.gaugeData.withForms (η₀ + -t • μ) (χS t) (χdS t))
      P.orientation P.boundaryOrientation)
    (fun t => flowPrimitive_properties W target htarget V (hflow t) hβ _)
    fun t l K e => by
      have h := hasDerivAt_state_flow_of_all W target htarget hcme hV (hflow t) (hhidden t) hβ hβ0
        (hμ t) hμs (χS := fun u => χS (t + u)) (χdS := fun u => χdS (t + u))
        (fun u r x w => by rw [hχ (t + u) r x w, hχ t r x w]; ring)
        (fun u r x w => by rw [hχd (t + u) r x w, hχd t r x w]; ring) K e l
      have h' : HasDerivAt _ _ (t - t) := (sub_self t).symm ▸ h
      refine ((h'.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => ?_))
      exact congrArg (seriesCoefficient K e) (feynmanState_withForms_congr (G := W.gaugeData) V
        (show η₀ + -s • μ = η₀ + -t • μ + -(s - t) • μ by
          rw [add_assoc, ← add_smul]; congr 2; ring)
        (congrArg χS (add_sub_cancel t s).symm) (congrArg χdS (add_sub_cancel t s).symm) l)
  refine ⟨ζ, hζ, fun l => (h l).trans (congrArg₂ (· - ·) rfl ?_)⟩
  exact feynmanState_withForms_congr (G := W.gaugeData) V
    (show η₀ + -(0 : ℝ) • μ = η₀ by rw [neg_zero, zero_smul, add_zero]) rfl rfl l

end Flow

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  (a : PrimitivesA W) (b : PrimitivesB W) {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Interaction n P.M ι} (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)

include hcme hV

open Classical in
/-- **The first leg is exact** in every dimension. -/
theorem exists_primitive_firstSide_of_all
    (hhidden : ∀ s : ℝ, HiddenFacesVanish V (W.gaugeData.withForms
      (W.propagator + s • firstSum W a W.chiDual) (fun r => (W.chi r + s • changeFormA a r).1)
      (fun r => (W.chiDual r).1))) :
    ∃ ζ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing,
      ∀ l, masterOperator V W.gaugeData P.boundaryOrientation ζ l +
          constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
            derivation (residualDifferential W ι) ζ l =
        feynmanState V (W.gaugeData.withForms (W.propagator + firstSum W a W.chiDual)
            (fun r => (W.chi r + changeFormA a r).1) (fun r => (W.chiDual r).1))
            P.orientation P.boundaryOrientation l -
          feynmanState V W.gaugeData P.orientation P.boundaryOrientation l := by
  have he : ∀ s : ℝ, W.propagator + -s • -firstSum W a W.chiDual =
      W.propagator + s • firstSum W a W.chiDual := fun s => by rw [neg_smul_neg]
  obtain ⟨ζ, hζ, h⟩ := exists_primitive_flow_of_all W
    (T := firstTests W) (inA := fun _ => false) (hp := firstTests_le W)
    (β := fun t => (a t.1).1) Subtype.val (firstTests_target W) (η₀ := W.propagator)
    (μ := -firstSum W a W.chiDual) (χS := fun s r => (W.chi r + s • changeFormA a r).1)
    (χdS := fun _ r => (W.chiDual r).1) hcme hV
    (fun s => by rw [he]; exact isComplexForms_firstSide W a s)
    (fun s => by rw [he]; exact hhidden s) (fun t => (a t.1).2.1)
    (fun t y hy => (a t.1).2.2 y (by simpa [PolarisedManifold.bPart] using hy))
    (isSmoothForm_productSum _ _ _ _).neg
    (fun s q u => pairs_firstTests W a W.chiDual q u)
    (fun s r x w => by
      rw [flowFormA_firstTests]
      show (W.chi r).1 x w + s * (changeFormA a r).1 x w =
        ((W.chi r).1 x w + 0 * (changeFormA a r).1 x w) + s * (changeFormA a r).1 x w
      ring)
    (fun s r x w => by simp [flowFormB])
  refine ⟨ζ, hζ, fun l => (h l).trans (congrArg₂ (· - ·) ?_ ?_)⟩
  · exact feynmanState_withForms_congr (G := W.gaugeData) V
      ((he 1).trans (by rw [one_smul])) (funext fun r => by rw [one_smul]) rfl l
  · exact feynmanState_withForms_congr (G := W.gaugeData) V rfl
      (funext fun r => by rw [zero_smul, add_zero]) rfl l

open Classical in
/-- **The second leg is exact** in every dimension. -/
theorem exists_primitive_secondSide_of_all
    (hb : ∀ r x (w : Fin (n + 1 - W.deg r + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.extDeriv (𝓡∂ (n + 1)) (changeFormB b r).1 x w = ∑ q, dualSign W q *
        W.differential q r * wedgeValue [⟨n + 1 - W.deg q, (changeFormB b q).1 x⟩] w)
    (hhidden : ∀ s : ℝ, HiddenFacesVanish V (W.gaugeData.withForms
      (W.propagator + firstSum W a W.chiDual +
        s • secondSum W (fun r => W.chi r + changeFormA a r) b)
      (fun r => (W.chi r + changeFormA a r).1)
      (fun r => (W.chiDual r + s • changeFormB b r).1))) :
    ∃ ζ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing,
      ∀ l, masterOperator V W.gaugeData P.boundaryOrientation ζ l +
          constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
            derivation (residualDifferential W ι) ζ l =
        feynmanState V (W.gaugeData.withForms (W.propagator + firstSum W a W.chiDual +
              secondSum W (fun r => W.chi r + changeFormA a r) b)
            (fun r => (W.chi r + changeFormA a r).1)
            (fun r => (W.chiDual r + changeFormB b r).1)) P.orientation P.boundaryOrientation l -
          feynmanState V (W.gaugeData.withForms (W.propagator + firstSum W a W.chiDual)
            (fun r => (W.chi r + changeFormA a r).1) (fun r => (W.chiDual r).1))
            P.orientation P.boundaryOrientation l := by
  set A : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r) :=
    fun r => W.chi r + changeFormA a r
  have he : ∀ s : ℝ, W.propagator + firstSum W a W.chiDual + -s • -secondSum W A b =
      W.propagator + firstSum W a W.chiDual + s • secondSum W A b := fun s => by rw [neg_smul_neg]
  obtain ⟨ζ, hζ, h⟩ := exists_primitive_flow_of_all W
    (T := secondTests W) (inA := fun _ => true) (hp := secondTests_le W)
    (β := fun t => (b t.1).1) Subtype.val (secondTests_target W)
    (η₀ := W.propagator + firstSum W a W.chiDual) (μ := -secondSum W A b)
    (χS := fun _ r => (A r).1) (χdS := fun s r => (W.chiDual r + s • changeFormB b r).1)
    hcme hV (fun s => by rw [he]; exact isComplexForms_secondSide W a b hb s)
    (fun s => by rw [he]; exact hhidden s) (fun t => (b t.1).2.1)
    (fun t y hy => (b t.1).2.2 y (by simpa [PolarisedManifold.bPart] using hy))
    (isSmoothForm_productSum _ _ _ _).neg
    (fun s q u => pairs_secondTests W b A q u)
    (fun s r x w => by simp [flowFormA])
    (fun s r x w => by
      rw [flowFormB_secondTests]
      show (W.chiDual r).1 x w + s * (changeFormB b r).1 x w =
        ((W.chiDual r).1 x w + 0 * (changeFormB b r).1 x w) + s * (changeFormB b r).1 x w
      ring)
  refine ⟨ζ, hζ, fun l => (h l).trans (congrArg₂ (· - ·) ?_ ?_)⟩
  · exact feynmanState_withForms_congr (G := W.gaugeData) V
      ((he 1).trans (by rw [one_smul])) rfl (funext fun r => by rw [one_smul]) l
  · exact feynmanState_withForms_congr (G := W.gaugeData) V rfl rfl
      (funext fun r => by rw [zero_smul, add_zero]) l

open Classical in
/-- **A change of representatives by primitives is exact** in every dimension. -/
theorem exists_primitive_changeForms_of_all
    (hb : ∀ r x (w : Fin (n + 1 - W.deg r + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.extDeriv (𝓡∂ (n + 1)) (changeFormB b r).1 x w = ∑ q, dualSign W q *
        W.differential q r * wedgeValue [⟨n + 1 - W.deg q, (changeFormB b q).1 x⟩] w)
    (hhidden : ∀ (μ : P.PairForm n), IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ →
      ∀ χ χ', HiddenFacesVanish V (W.gaugeData.withForms (W.propagator + μ) χ χ')) :
    ∃ ζ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing,
      ∀ l, masterOperator V W.gaugeData P.boundaryOrientation ζ l +
          constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
            derivation (residualDifferential W ι) ζ l =
        feynmanState V (W.gaugeData.withForms (W.propagator + firstSum W a W.chiDual +
              secondSum W (fun r => W.chi r + changeFormA a r) b)
            (fun r => (W.chi r + changeFormA a r).1)
            (fun r => (W.chiDual r + changeFormB b r).1)) P.orientation P.boundaryOrientation l -
          feynmanState V W.gaugeData P.orientation P.boundaryOrientation l := by
  obtain ⟨ζ₁, h₁, e₁⟩ := exists_primitive_firstSide_of_all W a hcme hV fun s =>
    hhidden _ ((isSmoothForm_productSum _ _ _ _).const_smul s) _ _
  obtain ⟨ζ₂, h₂, e₂⟩ := exists_primitive_secondSide_of_all W a b hcme hV hb fun s => by
    rw [add_assoc]
    exact hhidden _ ((isSmoothForm_productSum _ _ _ _).add
      ((isSmoothForm_productSum _ _ _ _).const_smul s)) _ _
  refine ⟨ζ₁ + ζ₂, Submodule.add_mem _ h₁ h₂, fun l => ?_⟩
  refine (((isFiniteLinear_masterOperator_of_all V W.gaugeData P.boundaryOrientation l).add
    ((isFiniteLinear_derivation (residualDifferential W ι) l).constMul _)).1.map_add ζ₁ ζ₂).trans ?_
  rw [e₁ l, e₂ l]
  abel

end FurtherTheorems.BVBFVGluing

end
