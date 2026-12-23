/-
Gauge transformations of a three-orbifold act on the limits at an end.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.StaticAction

/-!
# The action on limits over orbifolds

The limits of the linearised equations at an end are critical connections or complex linear
operators.  Gauge transformations act on both kinds, and they carry the operators over the cylinder
along.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.Label.conjugate_mem_lines`: gauge transformations act on the
  operators over the cylinder.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction Quaternion NNReal
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.InstantonKnot
  (CarriesTerm ImaginaryForm carriedTerm carriedTerm_mul carriedTerm_one carriesTerm_carriedTerm
  conjugate imaginaryProduct lipschitzWith_carriedTerm productMatrix toForm toForm_conjugate
  toForm_imaginaryProduct)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

private theorem conjugate_imaginaryProduct {M : Type*} (u : M → ℍ[ℝ]) (x : M)
    (w : PiLp 2 fun _ : Fin 4 => ℝ) (a : ImaginaryForm 4) :
    conjugate u x (imaginaryProduct w a) = imaginaryProduct w (conjugate u x a) :=
  toForm.injective <| by
    rw [toForm_conjugate, toForm_imaginaryProduct, toForm_imaginaryProduct, toForm_conjugate]
    refine PiLp.ext fun i => ?_
    change u x * (∑ k, productMatrix w i k • toForm a k) * (u x)⁻¹ =
      ∑ k, productMatrix w i k • (u x * toForm a k * (u x)⁻¹)
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm, smul_mul_assoc]

private theorem tendsto_carriedTerm {S Γ α : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [Group Γ] {D : Module.End ℝ S} {U : Γ →* S ≃ₗᵢ[ℝ] S} (h : ∀ g, ∃ b b', CarriesTerm D (U g) b b')
    (g : Γ) {l : Filter α} {b : α → Completion S →L[ℝ] Completion S}
    {c : Completion S →L[ℝ] Completion S} (hb : Tendsto b l (𝓝 c)) :
    Tendsto (fun t => carriedTerm h g (b t)) l (𝓝 (carriedTerm h g c)) :=
  ((lipschitzWith_carriedTerm h g).continuous.tendsto c).comp hb

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : SliceDatum I}

section Structure

variable (v : N.UnitForm)

/-- Gauge transformations keep the complex structure. -/
theorem conjugateLp_lpStructure (g : N.bundle.gaugeGroup)
    (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    N.conjugateLp g (v.lpStructure f) = v.lpStructure (N.conjugateLp g f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjugateLp g (v.lpStructure f), v.coeFn_valueTerm f,
    v.coeFn_valueTerm (N.conjugateLp g f), coeFn_conjugateLp g f] with p h1 h2 h3 h4
  refine h1.trans ((congrArg (conjugate g.1 p.2) h2).trans (Eq.trans ?_ h3.symm))
  rw [h4]
  exact (map_neg (conjugate g.1 p.2) _).trans
    (congrArg Neg.neg (conjugate_imaginaryProduct _ _ _ _))

theorem conjugateJets_jetStructure (g : N.bundle.gaugeGroup)
    (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.conjugateJets g (v.jetStructure K) = v.jetStructure (N.conjugateJets g K) :=
  N.bundle.cylinder.imaginaryForms.injective_jetValue <| (jetValue_conjugateJets g _).trans <|
    (congrArg _ (v.jetValue_jetStructure K)).trans <| (conjugateLp_lpStructure v g _).trans <|
      (congrArg _ (jetValue_conjugateJets g K).symm).trans (v.jetValue_jetStructure _).symm

end Structure

section Action

open QuaternionBundle

private theorem exists_carriesTerm (g : N.bundle.gaugeGroup) :
    ∃ b b', CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator
      (N.bundle.conjugatePairs g) b b' :=
  ⟨_, _, N.term.carriesTerm_limitTerm isConnection_zero g
    (isConnection_zero.gaugeTransform (g⁻¹).2)⟩

/-- The image of a term under a gauge transformation. -/
def conjugateTerm (g : N.bundle.gaugeGroup) : N.ZeroTerm → N.ZeroTerm :=
  carriedTerm (U := N.bundle.conjugatePairs) exists_carriesTerm g

theorem carriesTerm_conjugateTerm (g : N.bundle.gaugeGroup) (β : N.ZeroTerm) :
    CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator (N.bundle.conjugatePairs g) β
      (conjugateTerm g β) :=
  carriesTerm_carriedTerm (U := N.bundle.conjugatePairs) exists_carriesTerm g β

private theorem line_conjugateTerm (g : N.bundle.gaugeGroup) (β : N.ZeroTerm) :
    N.line (.const ℝ (conjugateTerm g β)) = (N.conjugateLp g).toContinuousLinearMap ∘L
      N.line (.const ℝ β) ∘L (N.conjugateJets g).symm.toContinuousLinearMap :=
  line_eq_conjugate g (c := .const ℝ β) (c' := .const ℝ (conjugateTerm g β))
    fun _ => carriesTerm_conjugateTerm g β

/-- Gauge transformations act on critical connections. -/
instance : MulAction N.bundle.gaugeGroup {B // N.term.IsCritical B} where
  smul g B := ⟨N.bundle.gaugeTransform (g⁻¹).1 B.1, B.2.gaugeTransform (g⁻¹).2⟩
  one_smul B := Subtype.ext <| by
    show N.bundle.gaugeTransform ((1 : N.bundle.gaugeGroup)⁻¹).1 B.1 = B.1
    rw [inv_one]
    exact gaugeTransform_one B.1
  mul_smul g h B := Subtype.ext <| by
    show N.bundle.gaugeTransform ((g * h)⁻¹).1 B.1 =
      N.bundle.gaugeTransform (g⁻¹).1 (N.bundle.gaugeTransform (h⁻¹).1 B.1)
    rw [mul_inv_rev, ← gaugeTransform_mul (h⁻¹).2 (g⁻¹).2]
    rfl

variable {v : N.UnitForm}

private theorem isComplex_conjugateTerm (g : N.bundle.gaugeGroup) {β : N.ZeroTerm}
    (hβ : N.line (.const ℝ β) ∘L v.jetStructure = v.lpStructure ∘L N.line (.const ℝ β)) :
    N.line (.const ℝ (conjugateTerm g β)) ∘L v.jetStructure =
      v.lpStructure ∘L N.line (.const ℝ (conjugateTerm g β)) := by
  refine ContinuousLinearMap.ext fun K => ?_
  obtain ⟨K, rfl⟩ := (N.conjugateJets g).surjective K
  have h1 (K : N.bundle.cylinder.imaginaryForms.jets) : N.line (.const ℝ (conjugateTerm g β))
      (N.conjugateJets g K) = N.conjugateLp g (N.line (.const ℝ β) K) :=
    line_conjugateJets g (fun _ => carriesTerm_conjugateTerm g β) K
  exact (congrArg (N.line (.const ℝ (conjugateTerm g β))) (conjugateJets_jetStructure v g K).symm
    ).trans <| (h1 _).trans <| (congrArg (N.conjugateLp g) (DFunLike.congr_fun hβ K)).trans <|
      (conjugateLp_lpStructure v g _).trans (congrArg v.lpStructure (h1 K).symm)

/-- Gauge transformations act on complex linear limits. -/
instance : MulAction N.bundle.gaugeGroup (ComplexTerm v) where
  smul g β := ⟨conjugateTerm g β.1, by
    rw [line_conjugateTerm]
    exact .comp ⟨_, rfl⟩ (β.2.1.comp ⟨_, rfl⟩), isComplex_conjugateTerm g β.2.2⟩
  one_smul β := Subtype.ext <|
    carriedTerm_one (U := N.bundle.conjugatePairs) exists_carriesTerm β.1
  mul_smul g h β := Subtype.ext <|
    carriedTerm_mul (U := N.bundle.conjugatePairs) exists_carriesTerm g h β.1

theorem conjugate_mem {ε : ℝ} (g : N.bundle.gaugeGroup) {β β' : N.ZeroTerm}
    {K : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hK : K ∈ N.lines ε β β') :
    (N.conjugateLp g).toContinuousLinearMap ∘L K ∘L
      (N.conjugateJets g).symm.toContinuousLinearMap ∈
        N.lines ε (conjugateTerm g β) (conjugateTerm g β') := by
  obtain ⟨b, h1, h2, rfl⟩ := hK
  exact ⟨b.comp _ (lipschitzWith_carriedTerm (U := N.bundle.conjugatePairs) exists_carriesTerm g),
    tendsto_carriedTerm (U := N.bundle.conjugatePairs) exists_carriesTerm g h1,
    tendsto_carriedTerm (U := N.bundle.conjugatePairs) exists_carriesTerm g h2,
    (line_eq_conjugate g fun t => carriesTerm_conjugateTerm g (b t)).symm⟩

namespace Label

theorem smul_inl (g : N.bundle.gaugeGroup) (B : {B // N.term.IsCritical B}) :
    ∃ B' : {B // N.term.IsCritical B}, g • (.inl B : Label v) = .inl B' ∧
      B'.1 = N.bundle.gaugeTransform (fun y => (g.1 y)⁻¹) B.1 := ⟨g • B, rfl, rfl⟩

theorem isRight_smul (g : N.bundle.gaugeGroup) (s : Label v) : (g • s).isRight = s.isRight := by
  rcases s with B | β <;> rfl

/-- The action on complex linear limits is determined by the operators which are carried along. -/
theorem smul_inr_eq {g : N.bundle.gaugeGroup} {β β' : ComplexTerm v}
    (h : CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator (N.bundle.conjugatePairs g)
      β.1 β'.1) : g • (.inr β : Label v) = .inr β' :=
  congrArg Sum.inr (Subtype.ext ((carriesTerm_conjugateTerm g β.1).eq h))

/-- The terms of the limits are carried along. -/
private theorem term_smul (g : N.bundle.gaugeGroup) (s : Label v) :
    conjugateTerm g s.term = Label.term (g • s) := by
  refine (carriesTerm_conjugateTerm g s.term).eq ?_
  rcases s with B | β
  · exact N.term.carriesTerm_limitTerm B.2.1 g (g • B).2.1
  · exact carriesTerm_conjugateTerm g β.1

/-- The operators of the limits are carried along. -/
theorem line_smul (g : N.bundle.gaugeGroup) (s : Label v) :
    N.line (.const ℝ (Label.term (g • s))) = (N.conjugateLp g).toContinuousLinearMap ∘L
      N.line (.const ℝ s.term) ∘L (N.conjugateJets g).symm.toContinuousLinearMap :=
  (congrArg (fun β => N.line (.const ℝ β)) (term_smul g s).symm).trans (line_conjugateTerm g s.term)

/-- **The operators over the cylinder are carried along.** -/
theorem conjugate_mem_lines {ε : ℝ} (g : N.bundle.gaugeGroup) {s t : Label v}
    {K : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hK : K ∈ N.lines ε s.term t.term) :
    (N.conjugateLp g).toContinuousLinearMap ∘L K ∘L
      (N.conjugateJets g).symm.toContinuousLinearMap ∈
        N.lines ε (Label.term (g • s)) (Label.term (g • t)) :=
  (congrArg₂ (N.lines ε) (term_smul g s) (term_smul g t)).le (conjugate_mem g hK)

end Label

end Action

end SliceDatum

end FurtherProofs.Orbifold
