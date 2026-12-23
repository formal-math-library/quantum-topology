/-
Signs of the operators over the cylinder over a three-orbifold whose limits move.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingGiven
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CarriedPieces
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MovingLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ValueTerms

/-!
# Operators over a cylinder with any limits

The operators over the cylinder over a slice are glued from others if their limits are isomorphisms.
Signs of these operators which multiply, which gauge transformations keep, and which are the complex
signs for complex linear limits, are continued if the limits move.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.isGlueing_lines`: the operators are glued.
* `FurtherProofs.Orbifold.SliceDatum.isLineAction_lines`: gauge transformations act.
* `FurtherProofs.Orbifold.SliceDatum.isAlmostComplex_of_mem_lines`: complex linear limits.
* `FurtherProofs.Orbifold.SliceDatum.exists_movingSigns`: **signs in normal form are continued.**
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction CarriesTerm ImaginaryForm IsGlueing IsLineAction IsMoving
  IsMultiple IsNormalLine IsOperatorClass OrientsMoving complexSigns conjugate imaginary
  imaginaryPair imaginarySymbol neckSlope pairsIn valuesIn)

/-- Multiples of the identity are carried along. -/
private theorem sub_smul_of_carriesTerm {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {D : Module.End ℝ S} {U : S ≃ₗᵢ[ℝ] S} {b b' : Completion S →L[ℝ] Completion S}
    (h : CarriesTerm D U b b') (δ : ℝ) :
    CarriesTerm D U (b - δ • .id ℝ _) (b' - δ • .id ℝ _) := fun u => by
  change b' (U u) - δ • (U u : Completion S) + D (U u) =
    completionCongr U (b u - δ • (u : Completion S) + D u)
  rw [sub_add_eq_add_sub, h u, sub_add_eq_add_sub, map_sub, map_smul, completionCongr_coe]

/-- Operators which commute pointwise commute on paths. -/
private theorem comp_comm {R L : Type*} [NormedRing R] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {V : (ℝ →ᵇ R) → L →L[ℝ] L}
    (hV : ∀ {b b' c : ℝ →ᵇ R}, (∀ t, c t = b t * b' t) → V c = V b ∘L V b') {d : ℝ →ᵇ R} {p : R}
    (h : ∀ t, d t * p = p * d t) : V d ∘L V (.const ℝ p) = V (.const ℝ p) ∘L V d :=
  (hV (c := d * .const ℝ p) fun _ => rfl).symm.trans (hV fun t => h t)

/-- A path from one vector to another one. -/
private theorem exists_path {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ε : ℝ}
    (hε : ε * ε = 1) (x y : X) : ∃ (θ : ℝ → ℝ) (d : ℝ →ᵇ X), (∀ t, d t = θ t • (y - x)) ∧
      Tendsto (fun t => (.const ℝ x + d) (ε * t)) atBot (𝓝 x) ∧
        Tendsto (fun t => (.const ℝ x + d) (ε * t)) atTop (𝓝 y) := by
  let θ (t : ℝ) : ℝ := max 0 (min 1 (ε * t))
  have hθ (t : ℝ) : θ (ε * t) = max 0 (min 1 t) := by
    show max 0 (min 1 (ε * (ε * t))) = _
    rw [← mul_assoc, hε, one_mul]
  refine ⟨θ, .ofNormedAddCommGroup (fun t => θ t • (y - x)) (by fun_prop) ‖y - x‖ fun t => ?_,
    fun _ => rfl, tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
  · rw [norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;> simp [θ]
  · filter_upwards [eventually_le_atBot 0] with t ht
    change x = x + θ (ε * t) • (y - x)
    rw [hθ, max_eq_left ((min_le_right 1 t).trans ht), zero_smul, add_zero]
  · filter_upwards [eventually_ge_atTop 1] with t ht
    change y = x + θ (ε * t) • (y - x)
    rw [hθ, min_eq_left ht, max_eq_right zero_le_one, one_smul, add_sub_cancel]

private theorem smul_sub_mul_comm {R : Type*} [Ring R] [Algebra ℝ R] {p q x y : R}
    (hx : p * x - x * p = q) (hy : p * y - y * p = q) (r : ℝ) :
    r • (y - x) * p = p * (r • (y - x)) := by
  have h1 : (y - x) * p = p * (y - x) := by
    have h2 := hy.trans hx.symm
    rw [sub_mul, mul_sub]
    rw [sub_eq_sub_iff_add_eq_add] at h2 ⊢
    rw [h2, add_comm]
  rw [smul_mul_assoc, h1, mul_smul_comm]

private theorem comp_comp_eq {A L : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {T T' j : A →L[ℝ] L} {J : A →L[ℝ] A} {V P : L →L[ℝ] L}
    (hT : T = T' + V ∘L j) (h : T' ∘L J = P ∘L T') (hV : V ∘L P = P ∘L V)
    (hj : ∀ K, j (J K) = P (j K)) : T ∘L J = P ∘L T := by
  subst hT
  refine ContinuousLinearMap.ext fun K => ?_
  have h1 : T' (J K) = P (T' K) := DFunLike.congr_fun h K
  have h2 : V (P (j K)) = P (V (j K)) := DFunLike.congr_fun hV (j K)
  simp [h1, hj, h2]

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : SliceDatum I} {v : N.UnitForm}

theorem conjugateTerm_sub_smul (g : N.bundle.gaugeGroup) (β : N.ZeroTerm) (δ : ℝ) :
    conjugateTerm g (β - δ • .id ℝ _) = conjugateTerm g β - δ • .id ℝ _ :=
  (carriesTerm_conjugateTerm g _).eq (sub_smul_of_carriesTerm (carriesTerm_conjugateTerm g β) δ)

theorem conjugateTerm_limitTerm (g : N.bundle.gaugeGroup) (B : {B // N.term.IsCritical B}) :
    conjugateTerm g (N.term.limitTerm B.2.1) = N.term.limitTerm (g • B).2.1 :=
  (carriesTerm_conjugateTerm g _).eq (N.term.carriesTerm_limitTerm B.2.1 g (g • B).2.1)

variable {ε : ℝ} (hε : ε * ε = 1)

/-- **Gauge transformations act** on the operators over the cylinder if they act on the terms. -/
theorem isLineAction_lines {𝓛 : Type*} [MulAction N.bundle.gaugeGroup 𝓛] {β : 𝓛 → N.ZeroTerm}
    (hβ : ∀ (g : N.bundle.gaugeGroup) s, conjugateTerm g (β s) = β (g • s)) :
    IsLineAction atTop (fun a : Ioi (0 : ℝ) => N.cuts ε hε a)
      (fun s t => N.lines ε (β s) (β t)) N.conjugateJets N.conjugateLp where
  isCarried g := .of_forall fun r => .of_forall fun _ =>
    MetricFrame.End.isCarried_laterPieces (Ψ := N.frame.cylinderEnd ε hε) _
      (A₀ := conjugate g.1) (B₀ := conjugate g.1) (coeFn_jetValue_conjugateJets g)
        (coeFn_conjugateLp g) r _
  mem g s t _ hK := (congrArg₂ (N.lines ε) (hβ g s) (hβ g t)).le (conjugate_mem g hK)

/-- The operator with the slice term `b`, for the end with times of the sign `ε`. -/
def signedLine (b : ℝ →ᵇ N.ZeroTerm) : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume :=
  N.bundle.imaginaryPairs.lineOperator (Ψ := N.frame.cylinderEnd ε hε)
    N.bundle.cylinder.imaginaryForms imaginarySymbol
    (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary))
    (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4) b

theorem line_eq (b : ℝ →ᵇ N.ZeroTerm) : N.line b = signedLine hε b := by
  unfold signedLine line MetricBundle.lineOperator
  rfl

/-- The operators with given limits, for the end with times of the sign `ε`. -/
def signedLines (β₀ β₁ : N.ZeroTerm) : Set (N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :=
  N.bundle.imaginaryPairs.lineOperators (Ψ := N.frame.cylinderEnd ε hε)
    N.bundle.cylinder.imaginaryForms imaginarySymbol
    (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary))
    (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4) β₀ β₁

theorem lines_eq (β₀ β₁ : N.ZeroTerm) : N.lines ε β₀ β₁ = signedLines hε β₀ β₁ := by
  unfold signedLines lines MetricBundle.lineOperators line MetricBundle.lineOperator
  rfl

/-- **The operators over the cylinder are glued** from two others. -/
theorem isGlueing_lines {𝓛 : Type*} {β : 𝓛 → N.ZeroTerm}
    (hβ : ∀ s, (N.line (.const ℝ (β s))).IsInvertible) (a : ℝ) (r s t : 𝓛) :
    IsGlueing atTop (N.cuts ε hε a) (N.lines ε (β r) (β t)) (N.lines ε (β r) (β s))
      (N.lines ε (β s) (β t)) := by
  simp only [line_eq hε, lines_eq hε] at hβ ⊢
  exact MetricBundle.isGlueing_lineOperators (Ψ := N.frame.cylinderEnd ε hε)
    (fun c => (N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _) hβ a r s t

include hε in
/-- The operators over the cylinder move with their limits. -/
theorem exists_isMoving_lines {Z : Type*} [TopologicalSpace Z] {β₀ β₁ : Z → N.ZeroTerm}
    (h₀ : Continuous β₀) (h₁ : Continuous β₁)
    (h : ∀ z, IsOperatorClass (N.lines ε (β₀ z) (β₁ z))) :
    ∃ D, IsMoving D fun z => N.lines ε (β₀ z) (β₁ z) := by
  simp only [lines_eq hε] at h ⊢
  exact MetricBundle.exists_isMoving_lineOperators (Ψ := N.frame.cylinderEnd ε hε) h₀ h₁ h

/-- The maps which cut the cylinder are bounded. -/
theorem eventually_isBoundedBy_cuts (a : ℝ) :
    ∀ᶠ b : Ioi (0 : ℝ) in atTop, (N.cuts ε hε a b).IsBoundedBy 4 :=
  (Tendsto.eventually_ge_atTop (map_val_Ioi_atTop 0).le neckSlope).mono fun _ hb =>
    MetricFrame.End.isBoundedBy_laterPieces (Ψ := N.frame.cylinderEnd ε hε) _ _ a hb

include hε in
/-- **Operators whose limits are complex linear** are almost complex linear. -/
theorem isAlmostComplex_of_mem_lines {β β' : ComplexTerm v}
    {K : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hK : K ∈ N.lines ε β.1 β'.1) :
    PropertyP.IsAlmostComplex v.jetStructure v.lpStructure K := by
  obtain ⟨θ, d, hd, h1, h2⟩ := exists_path hε β.1 β'.1
  have h3 := comp_comm (V := N.valueTerm) valueTerm_comp (d := d) (p := v.product) fun t => by
    rw [hd]
    exact smul_sub_mul_comm (v.line_comp_jetStructure_iff.1 β.2.2)
      (v.line_comp_jetStructure_iff.1 β'.2.2) _
  have h4 : N.line (.const ℝ β.1 + d) ∘L v.jetStructure =
      v.lpStructure ∘L N.line (.const ℝ β.1 + d) := by
    refine comp_comp_eq (line_add _ _) β.2.2 h3 fun K => v.jetValue_jetStructure K
  have h5 : PropertyP.IsAlmostComplex v.jetStructure v.lpStructure (N.line (.const ℝ β.1 + d)) := by
    rw [PropertyP.IsAlmostComplex, h4, sub_self]
    exact zero_mem _
  exact h5.of_sub_mem ((isGlueing_lines hε (β := fun s : ComplexTerm v => s.1) (fun s => s.2.1)
    0 β β β').whole.sub_mem ⟨_, h1, h2, rfl⟩ hK)

/-- **Signs in normal form are continued** if the limits move. -/
theorem exists_movingSigns {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace Z] {𝓛 : Type*} [MulAction N.bundle.gaugeGroup 𝓛]
    {β : Z → 𝓛 → N.ZeroTerm} (hβ : ∀ s, Continuous fun z => β z s)
    (hi : ∀ z s, (N.line (.const ℝ (β z s))).IsInvertible)
    (hg : ∀ z (g : N.bundle.gaugeGroup) s, conjugateTerm g (β z s) = β z (g • s)) {C : Set 𝓛}
    (hC : ∀ z, ∀ s ∈ C, N.line (.const ℝ (β z s)) ∘L v.jetStructure =
      v.lpStructure ∘L N.line (.const ℝ (β z s))) {z₀ : Z}
    {σ : 𝓛 → 𝓛 → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (hσ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts ε hε a)
      (fun s t => N.lines ε (β z₀ s) (β z₀ t)) N.conjugateJets N.conjugateLp C
      (fun _ _ => complexSigns v.jetStructure v.lpStructure) σ) :
    ∃ ς : Z → 𝓛 → 𝓛 → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume),
      (∀ z, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts ε hε a)
        (fun s t => N.lines ε (β z s) (β z t)) N.conjugateJets N.conjugateLp C
        (fun _ _ => complexSigns v.jetStructure v.lpStructure) (ς z)) ∧
      (∀ s t, IsMultiple 1 (N.lines ε (β z₀ s) (β z₀ t)) (σ s t) (ς z₀ s t)) ∧
      ∀ s t, ∃ D, OrientsMoving D (fun z => N.lines ε (β z s) (β z t)) fun z => ς z s t := by
  have h1 (s t : 𝓛) := exists_isMoving_lines hε (hβ s) (hβ t) fun z =>
    (isGlueing_lines hε (hi z) 1 s s t).whole
  refine hσ.exists_orientsMoving_given (𝒟 := fun z s t => N.lines ε (β z s) (β z t))
    (τ := fun _ _ _ => complexSigns v.jetStructure v.lpStructure)
    (fun z => isLineAction_lines hε (hg z))
    (fun z r s t => .of_forall fun a => isGlueing_lines hε (hi z) a r s t)
    ⟨4, .of_forall fun a => eventually_isBoundedBy_cuts hε a⟩ h1 fun s hs t ht => ?_
  obtain ⟨D, hD⟩ := h1 s t
  exact ⟨D, hD.orientsMoving_complexSigns v.jetStructure_comp_self
    (ContinuousLinearMap.ext v.valueTerm_valueTerm) fun z K hK => isAlmostComplex_of_mem_lines hε
      (β := ⟨β z s, hi z s, hC z s hs⟩) (β' := ⟨β z t, hi z t, hC z t ht⟩) hK⟩

end SliceDatum

end FurtherProofs.Orbifold
