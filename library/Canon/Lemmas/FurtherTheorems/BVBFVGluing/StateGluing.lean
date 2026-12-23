/-
The state of a consequent gauge fixing is the glued state of the pieces.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.FeynmanStateConverges
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.ConsequentState
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedSeries
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedState
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Pushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Scaling
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.SeamConstant
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Transition

/-!
# The state of a consequent gauge fixing is glued

The pairing of the states of the pieces along the seam is an exponential of the quadratic function
of the seam times the state of the joined forms.  The state of a consequent gauge fixing is its
average over the lines of the redshirts, which is the fibre integral to the residual fields of the
glued manifold.  The torsion factors of the pieces and the Gaussian factor give that of the glued
manifold.

## Main results

* `FurtherTheorems.BVBFVGluing.exists_isFibreIntegral_consequentState`: **the fibre integral.**
* `FurtherTheorems.BVBFVGluing.ConsequentGaugeFixing.isGluedFeynmanState`: **the state is glued.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module Set BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} {g : GaugeFixing P} {c₁ : ResidualBases g₁}
  {c₂ : ResidualBases g₂} (c : ResidualBases g) (k : ConsequentGaugeFixing G g₁ g₂) {ι : Type}

/-- The restrictions of an interaction to the pieces. -/
def gluedInteraction (V : Interaction n P.M ι) {f₁ : C^∞⟮𝓡∂ (n + 1), P₁.M; 𝓡∂ (n + 1), P.M⟯}
    (h₁ : ⇑f₁ = G.fold ∘ Sum.inl) {f₂ : C^∞⟮𝓡∂ (n + 1), P₂.M; 𝓡∂ (n + 1), P.M⟯}
    (h₂ : ⇑f₂ = G.fold ∘ Sum.inr) :
    GluedInteraction G V (pullbackInteraction V f₁) (pullbackInteraction V f₂) where
  toFst := Equiv.refl _
  toSnd := Equiv.refl _
  arity_fst _ := rfl
  arity_snd _ := rfl
  field_fst _ _ := rfl
  field_snd _ _ := rfl
  degree_fst _ := rfl
  degree_snd _ := rfl
  coeff_fst t x _ := congrArg (fun f => (⟨_, Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f
    (V.coeff t) x⟩ : HomForm (PointVector n))) h₁.symm
  coeff_snd t x _ := congrArg (fun f => (⟨_, Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f
    (V.coeff t) x⟩ : HomForm (PointVector n))) h₂.symm

variable [Fintype ι] [DecidableEq ι] {V : Interaction n P.M ι}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}

/-- The state of a consequent gauge fixing without its torsion factor. -/
def consequentState (V : Interaction n P.M ι) :
    List (c.gaugeData.variables ι).Point → StateRing :=
  feynmanState V
    { c.gaugeData with
      chi := fun r => k.repA r.1 (c.basisA r.1 r.2)
      chiDual := fun r => k.repB _ (c.basisB r.1 r.2)
      eta := k.propagator } P.orientation P.boundaryOrientation

/-- **The state of a consequent gauge fixing is a fibre integral** of the exponential of the
quadratic function of the seam times the state of the joined forms. -/
theorem exists_isFibreIntegral_consequentState (hV : V.IsUnimodular)
    (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (hconv : FeynmanStateConverges V (joinedData c₁ c₂ G chi chiDual eta) P.orientation
      P.boundaryOrientation) :
    ∃ κ₀ L, IsFibreIntegral n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) c.gaugeData.deg
      (identificationMatrix c₁ c₂ c ι k.toPieces) L (mul (exp (seamQuadratic G c₁ c₂))
        (feynmanState V (joinedData c₁ c₂ G chi chiDual eta) P.orientation P.boundaryOrientation))
      (consequentState c k V) κ₀ := by
  obtain ⟨b₁, b₂, b, hb₁, hb₂, hb, hΦ⟩ := k.isCompatible
  have hfam := isPairedFamily_redshirts c₁ c₂ c k
  have hD : ∀ r s, joinedDegree c₁ c₂ s ≠ joinedDegree c₁ c₂ r + 1 →
      chiDifferential G c₁ c₂ r s = 0 := fun r s h => by
    rcases r with r | r <;> rcases s with s | s <;> first | rfl | exact if_neg h
  obtain ⟨hdeg, horth, hdual, hspan⟩ := hfam.frame (n := n) (ι := ι) (deg' := c.gaugeData.deg) hD
    (sum_identificationRow_mul hb₁ hb₂ hb hΦ)
    (fun _ _ _ => identificationRow_eq_zero c₁ c₂ c k.toPieces)
    (fun t s => (sum_identificationRow_chiDifferential hb₁ hb₂ hΦ t s).1)
    (fun t s => (sum_identificationRow_chiDifferential hb₁ hb₂ hΦ t s).2)
  have hexp := isSeriesExpectation_consequentState c k hV hJ hconv
  rw [← identificationMatrix_eq_row] at hexp hspan horth
  refine GluedState.exists_isFibreIntegral_of_frame G hb₁ hb₂ hb hΦ
    (e := fun r => pairedLine (redshirtFst c₁ c₂ k) (redshirtSnd c₁ c₂ k)
      (lineEquiv ι k.Redshirt r))
    (f := fun r => pairedConjugate n (chiDifferential G c₁ c₂) k.deg (redshirtFst c₁ c₂ k)
      (redshirtSnd c₁ c₂ k) (lineEquiv ι k.Redshirt r))
    (fun r => hdeg _) (fun r => horth _) (fun r s => ⟨(hdual _ _).1, (hdual _ _).2.trans ?_⟩) ?_
    (Matrix.det_ne_zero_of_right_inverse (pairedForm_mul n k.deg)) (fun r s => ?_) ?_ ?_ hexp
  · by_cases h : r = s
    · rw [if_pos h, if_pos (congrArg _ h)]
    · rw [if_neg h, if_neg fun e => h ((lineEquiv ι k.Redshirt).injective e)]
  · have h : ∀ {E : Type} (φ : Bool × ι × k.Redshirt → E),
        range (fun r => φ (lineEquiv ι k.Redshirt r)) = range φ := fun φ =>
      (lineEquiv ι k.Redshirt).surjective.range_comp φ
    rw [h, h, hspan]
  · exact (seamMatrix_pairedLine G c₁ c₂ (redshirtFst_eq_zero c₁ c₂ k) (redshirtSnd_eq_zero c₁ c₂ k)
      hfam.dual _ _).symm
  · refine feynmanState_mem_formalFunctionals (G := joinedData c₁ c₂ G chi chiDual eta) ?_ hconv
    rintro (r | r) <;> exact Nat.le_of_lt_succ r.1.2
  · exact coeff_zero_joinedState.2

omit [Fintype ι] [DecidableEq ι] in
/-- Monomials in `ħ` with the same Laurent series are the same constant. -/
theorem constantCoefficient_congr {z z' : ℂ} {e e' : ℤ}
    (h : HahnSeries.single e z = HahnSeries.single e' z') :
    constantCoefficient z e = constantCoefficient z' e' := by
  refine congrArg PowerSeries.C (AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_))
  have hi := congrArg (fun f => HahnSeries.coeff f i) h
  simp only [HahnSeries.coeff_single] at hi
  rw [coeff_hbarMonomial_apply, coeff_hbarMonomial_apply]
  simpa only [eq_comm] using hi

variable {c k} in
/-- **The state of a consequent gauge fixing is the glued state** of the states of the pieces. -/
theorem ConsequentGaugeFixing.isGluedFeynmanState (hn : 1 ≤ n) (hV : V.IsUnimodular)
    {f₁ : C^∞⟮𝓡∂ (n + 1), P₁.M; 𝓡∂ (n + 1), P.M⟯} (h₁ : ⇑f₁ = G.fold ∘ Sum.inl)
    {f₂ : C^∞⟮𝓡∂ (n + 1), P₂.M; 𝓡∂ (n + 1), P.M⟯} (h₂ : ⇑f₂ = G.fold ∘ Sum.inr)
    {ψ₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {ψ₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
    {ψ : List (c.gaugeData.variables ι).Point → StateRing}
    (hψ₁ : IsNormalisedFeynmanState (pullbackInteraction V f₁) c₁ c₁ ψ₁)
    (hψ₂ : IsNormalisedFeynmanState (pullbackInteraction V f₂) c₂ c₂ ψ₂)
    (hψ : k.IsState c V ψ) : IsGluedFeynmanState G c₁ c₂ c ψ₁ ψ₂ ψ := by
  obtain ⟨chi, chiDual, eta, hJ⟩ := exists_isJoinedForms G c₁ c₂
  have hconv := feynmanStateConverges_joinedData G c₁ c₂ hn (gluedInteraction V h₁ h₂) hJ
  have hF := isCompositeSeamPairing_joined G c₁ c₂ hn (gluedInteraction V h₁ h₂) hJ
  obtain ⟨b₁, b₂, b, hb₁, hb₂, hb, hΦ⟩ := k.isCompatible
  obtain ⟨κ₀, hκ₀⟩ := exists_isFibreIntegral_consequentState c k hV hJ hconv
  obtain ⟨e₁, z₁, ht₁, rfl⟩ := hψ₁
  obtain ⟨e₂, z₂, ht₂, rfl⟩ := hψ₂
  obtain ⟨e, z, ht, rfl⟩ := hψ
  have hκ := GluedState.torsionFactor_mul_of_factor hb₁ hb₂ hb hΦ coeff_zero_joinedState.2
    (fun h => one_ne_zero (coeff_zero_joinedState.1.symm.trans h)) hκ₀ ht₁ ht₂ ht
  obtain ⟨e₀, z₀, rfl⟩ : ∃ e z, κ₀ = HahnSeries.single e z := by
    obtain ⟨_, m, de, e', f, σ, q, g, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hκ₀
    exact ⟨_, _, rfl⟩
  rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single] at hκ
  have htrans : ∀ {Q : PolarisedManifold n} {h : GaugeFixing Q} (d : ResidualBases h)
      (U : Interaction n Q.M ι), comap (d.transition ι d)
        (feynmanState U d.gaugeData Q.orientation Q.boundaryOrientation) =
          feynmanState U d.gaugeData Q.orientation Q.boundaryOrientation := fun {Q h} d U =>
    comap_transition_feynmanState d d rfl rfl rfl (feynmanStateConverges_gaugeData Q U h d)
  rw [htrans, htrans]
  have hmul : constantCoefficient z₁ e₁ * constantCoefficient z₂ e₂ =
      (PowerSeries.C (hbarMonomial (z₁ * z₂) (e₁ + e₂)) : StateRing) :=
    constantCoefficient_mul _ _ _ _
  refine ⟨b₁, b₂, b, k.toPieces, hb₁, hb₂, hb, hΦ, _,
    (constantCoefficient z₁ e₁ * constantCoefficient z₂ e₂) • consequentState c k V, e₀, z₀,
    GluedState.isCompositeSeamPairing_smul G hF z₁ z₂ e₁ e₂, ?_, ?_⟩
  · rw [hmul]
    exact GluedState.isFibreIntegral_smul hκ₀ _
  · rw [smul_smul, ← constantCoefficient_congr hκ, mul_comm (constantCoefficient z₀ e₀),
      constantCoefficient_mul, constantCoefficient_mul]
    rfl

end FurtherTheorems.BVBFVGluing
