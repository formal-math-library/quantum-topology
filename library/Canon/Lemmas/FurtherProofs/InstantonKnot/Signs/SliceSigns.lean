/-
The signs over the cylinder over a slice, up to gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexHessian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexNormal
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.StaticAction

/-!
# Signs over the cylinder over a slice

The limits of the linearised equations at an end are critical connections or complex linear
operators.  Gauge transformations act on both kinds.  There are coherent signs for the operators
over the cylinder which do not change under gauge transformations, and which are the complex signs
if both limits are complex linear.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.Label.conjugate_mem_lines`: gauge transformations act on
  the operators over the cylinder.
* `FurtherProofs.InstantonKnot.SliceDatum.exists_isNormalLine`: **the normal form** of the signs.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction Quaternion NNReal
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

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
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I}

section Structure

variable (v : N.UnitForm)

private def UnitForm.field (y : N.Slice) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 :=
  -imaginaryProduct.toContinuousBilinearMap (fieldForm (v.toFun y))

private theorem coeFn_lpStructure (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    v.lpStructure f =ᵐ[N.frame.cylinder.volume] fun p => v.field p.2 (f p) := by
  filter_upwards [Lp.coeFn_neg (fieldMulL _ _ ((isBounded_fieldForm v.isSmooth).memLp
    imaginaryProduct) f), coeFn_fieldMulL ((isBounded_fieldForm v.isSmooth).memLp
      imaginaryProduct) f] with p h1 h2
  exact h1.trans (congrArg Neg.neg h2)

private theorem coeFn_jetStructure (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.bundle.cylinder.imaginaryForms.jetValue (v.jetStructure K) =ᵐ[N.frame.cylinder.volume]
      fun p => v.field p.2 (N.bundle.cylinder.imaginaryForms.jetValue K p) := by
  have h1 := Lp.coeFn_neg (N.bundle.cylinder.imaginaryForms.jetValue (MetricBundle.pairJets
    N.bundle.cylinder.isParallelPairing_imaginaryProduct (isBounded_fieldForm v.isSmooth) K))
  rw [← map_neg] at h1
  filter_upwards [MetricBundle.coeFn_jetValue_pairJets
    N.bundle.cylinder.isParallelPairing_imaginaryProduct (isBounded_fieldForm v.isSmooth) K, h1]
    with p h2 h3
  exact h3.trans (congrArg Neg.neg h2)

private theorem jetValue_jetStructure (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.bundle.cylinder.imaginaryForms.jetValue (v.jetStructure K) =
      v.lpStructure (N.bundle.cylinder.imaginaryForms.jetValue K) :=
  Lp.ext ((coeFn_jetStructure v K).trans (coeFn_lpStructure v _).symm)

omit [I.Boundaryless] in
private theorem imaginaryProduct_fieldForm (y : N.Slice) (a : ImaginaryForm 4) :
    imaginaryProduct (fieldForm (v.toFun y)) (imaginaryProduct (fieldForm (v.toFun y)) a) = -a := by
  have h1 : ‖fieldForm (v.toFun y)‖ = 1 := (norm_headForm (v.toFun y)).trans (v.norm_eq_one y)
  rw [imaginaryProduct_imaginaryProduct rfl, h1, one_pow, one_smul]

theorem UnitForm.jetStructure_comp_self :
    v.jetStructure ∘L v.jetStructure = -.id ℝ N.bundle.cylinder.imaginaryForms.jets :=
  (ContinuousLinearMap.neg_comp _ _).trans <| (congrArg Neg.neg
    (ContinuousLinearMap.comp_neg _ _)).trans <| (neg_neg _).trans <|
      MetricBundle.pairJets_comp_self _ _ fun p => imaginaryProduct_fieldForm v p.2

theorem UnitForm.lpStructure_comp_self : v.lpStructure ∘L v.lpStructure = -.id ℝ _ :=
  (ContinuousLinearMap.neg_comp _ _).trans <| (congrArg Neg.neg
    (ContinuousLinearMap.comp_neg _ _)).trans <| (neg_neg _).trans <|
      fieldMulL_comp_self _ fun p => imaginaryProduct_fieldForm v p.2

/-- Gauge transformations keep the complex structure. -/
theorem conjugateLp_lpStructure (g : N.bundle.gaugeGroup)
    (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    N.conjugateLp g (v.lpStructure f) = v.lpStructure (N.conjugateLp g f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjugateLp g (v.lpStructure f), coeFn_lpStructure v f,
    coeFn_lpStructure v (N.conjugateLp g f), coeFn_conjugateLp g f] with p h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  exact (map_neg (conjugate g.1 p.2) _).trans
    (congrArg Neg.neg (conjugate_imaginaryProduct _ _ _ _))

theorem conjugateJets_jetStructure (g : N.bundle.gaugeGroup)
    (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.conjugateJets g (v.jetStructure K) = v.jetStructure (N.conjugateJets g K) :=
  N.bundle.cylinder.imaginaryForms.injective_jetValue <| (jetValue_conjugateJets g _).trans <|
    (congrArg _ (jetValue_jetStructure v K)).trans <| (conjugateLp_lpStructure v g _).trans <|
      (congrArg _ (jetValue_conjugateJets g K).symm).trans (jetValue_jetStructure v _).symm

/-- Gauge transformations keep the complex structure on smooth pairs. -/
theorem conjugatePairs_sections (g : N.bundle.gaugeGroup)
    (u : SmoothSection N.bundle.imaginaryPairs) :
    N.bundle.conjugatePairs g (v.sections u) = v.sections (N.bundle.conjugatePairs g u) := by
  have h1 (w : PiLp 2 fun _ : Fin 3 => ℝ) (a : ImaginaryForm 4) :
      pairProduct w (imaginaryPair a) = imaginaryPair (imaginaryProduct (fieldForm w) a) :=
    congrArg (fun a => imaginaryPair (imaginaryProduct (fieldForm w) a))
      (imaginaryPair.symm_apply_apply a)
  refine DFunLike.ext _ _ fun y => ?_
  have h2 : v.sections (N.bundle.conjugatePairs g u) y =
      pairProduct (v.toFun y) (N.bundle.conjugatePairs g u y) := rfl
  rw [QuaternionBundle.conjugatePairs_apply, h2, QuaternionBundle.conjugatePairs_apply]
  change conjugateFibre g.1 y (pairProduct (v.toFun y) (u y)) = _
  obtain ⟨a, ha⟩ := imaginaryPair.surjective (u y)
  rw [← ha, h1, ← conjugateFibre_imaginaryPair, conjugate_imaginaryProduct, ← h1,
    conjugateFibre_imaginaryPair]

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
  carriedTerm exists_carriesTerm g

theorem carriesTerm_conjugateTerm (g : N.bundle.gaugeGroup) (β : N.ZeroTerm) :
    CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator (N.bundle.conjugatePairs g) β
      (conjugateTerm g β) :=
  carriesTerm_carriedTerm exists_carriesTerm g β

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
  one_smul β := Subtype.ext (carriedTerm_one exists_carriesTerm β.1)
  mul_smul g h β := Subtype.ext (carriedTerm_mul exists_carriesTerm g h β.1)

theorem conjugate_mem {ε : ℝ} (g : N.bundle.gaugeGroup) {β β' : N.ZeroTerm}
    {K : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hK : K ∈ N.lines ε β β') :
    (N.conjugateLp g).toContinuousLinearMap ∘L K ∘L
      (N.conjugateJets g).symm.toContinuousLinearMap ∈
        N.lines ε (conjugateTerm g β) (conjugateTerm g β') := by
  obtain ⟨b, h1, h2, rfl⟩ := hK
  exact ⟨b.comp _ (lipschitzWith_carriedTerm exists_carriesTerm g),
    tendsto_carriedTerm exists_carriesTerm g h1, tendsto_carriedTerm exists_carriesTerm g h2,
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

private theorem smul_mem_range (g : N.bundle.gaugeGroup) (s : Label v) (hs : s ∈ range Sum.inr) :
    g • s ∈ range Sum.inr := by
  obtain ⟨β, rfl⟩ := hs
  exact ⟨g • β, rfl⟩

private theorem line_term_comp_jetStructure (s : Label v) (hs : s ∈ range Sum.inr) :
    N.line (.const ℝ s.term) ∘L v.jetStructure = v.lpStructure ∘L N.line (.const ℝ s.term) := by
  obtain ⟨β, rfl⟩ := hs
  exact β.2.2

/-- The operators of the limits are invertible. -/
theorem Label.isInvertible_line (hN : N.term.IsRegular) (s : Label v) :
    (N.line (.const ℝ s.term)).IsInvertible :=
  match s with
  | .inl B => N.cylinder.isInvertible_limitOperator (.inr 0) hN B
  | .inr β => β.2.1

private theorem smul_complexTerm_eq {g : N.bundle.gaugeGroup} (h : ∀ y, g.1 y = 1 ∨ g.1 y = -1)
    (β : ComplexTerm v) : g • β = β :=
  Subtype.ext <| (carriesTerm_conjugateTerm g β.1).eq <| by
    rw [conjugatePairs_eq_one h]
    exact .one β.1

/-- Gauge transformations which fix a critical connection act trivially. -/
private theorem eq_of_smul_eq (hN : N.term.IsRegular) {g : N.bundle.gaugeGroup}
    {B : {B // N.term.IsCritical B}} (hg : g • B = B) :
    (∀ y, g.1 y = 1 ∨ g.1 y = -1) ∧ ∀ t : Label v, g • t = t := by
  have h0 : N.bundle.gaugeTransform (g⁻¹).1 B.1 = B.1 := congrArg Subtype.val hg
  have h1 : ∀ y, (g⁻¹).1 y = 1 ∨ (g⁻¹).1 y = -1 :=
    hN.eq_one_or_of_gaugeTransform_eq B.2 (g⁻¹).2 h0
  have h2 (y : N.Slice) : g.1 y = 1 ∨ g.1 y = -1 :=
    (h1 y).imp inv_eq_one.1 fun h => inv_injective (h.trans (by rw [inv_neg, inv_one]))
  exact ⟨h2, Sum.rec
    (fun B' => congrArg Sum.inl (Subtype.ext (gaugeTransform_eq_self (g⁻¹).2 h0 h1 B'.1)))
      fun β => congrArg Sum.inr (smul_complexTerm_eq h2 β)⟩

private theorem eq_one_of_smul_eq (hN : N.term.IsRegular) (s : Label v) (hs : s ∉ range Sum.inr)
    (g : N.bundle.gaugeGroup) (h : g • s = s) :
    N.conjugateJets g = 1 ∧ N.conjugateLp g = 1 ∧ ∀ t : Label v, g • t = t :=
  match s with
  | .inl B =>
    have h1 := eq_of_smul_eq (v := v) hN (B := B) (g := g) (Sum.inl_injective h)
    ⟨conjugateJets_eq_one h1.1, conjugateLp_eq_one h1.1, h1.2⟩
  | .inr β => (hs ⟨β, rfl⟩).elim

/-- **Gauge transformations act** on the operators over the cylinder. -/
theorem isLineAction (v : N.UnitForm) : IsLineAction atTop
    (fun a : Ioi (0 : ℝ) => N.cuts 1 (one_mul 1) a)
    (fun s t : Label v => N.lines 1 s.term t.term) N.conjugateJets N.conjugateLp where
  isCarried g := .of_forall fun r => .of_forall fun _ =>
    MetricFrame.End.isCarried_laterPieces (Ψ := N.frame.cylinderEnd 1 (one_mul 1)) _
      (A₀ := conjugate g.1) (B₀ := conjugate g.1) (coeFn_jetValue_conjugateJets g)
        (coeFn_conjugateLp g) r _
  mem g _ _ _ hK := Label.conjugate_mem_lines g hK

/-- The operators with given limits, for the end with times of the sign `1`. -/
private def endLines (β₀ β₁ : N.ZeroTerm) : Set (N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :=
  N.bundle.imaginaryPairs.lineOperators (Ψ := N.frame.cylinderEnd 1 (one_mul 1))
    N.bundle.cylinder.imaginaryForms imaginarySymbol
    (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary))
    (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4) β₀ β₁

private theorem lines_eq (β₀ β₁ : N.ZeroTerm) : N.lines 1 β₀ β₁ = endLines β₀ β₁ := rfl

private theorem exists_isNormalLine_of_eq (hN : N.term.IsRegular) (v : N.UnitForm)
    {𝒟 : Label v → Label v → Set (N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (h𝒟 : 𝒟 = fun s t => endLines s.term t.term)
    (h : IsLineAction atTop (fun a : Ioi (0 : ℝ) => N.cuts 1 (one_mul 1) a) 𝒟 N.conjugateJets
      N.conjugateLp) :
    ∃ σ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts 1 (one_mul 1) a) 𝒟 N.conjugateJets
      N.conjugateLp (range .inr) (fun _ _ => complexSigns v.jetStructure v.lpStructure) σ := by
  subst h𝒟
  exact MetricBundle.exists_isNormalLine (Ψ := N.frame.cylinderEnd 1 (one_mul 1))
    (F := N.bundle.imaginaryPairs) (F' := N.bundle.cylinder.imaginaryForms) (γ := imaginarySymbol)
    (L := (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary)))
    (L' := (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4))
    (A := v.jetStructure) (A' := v.lpStructure) (β := fun s : Label v => s.term)
    (fun c => (N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    (Y := v.field) (Y' := v.field) (coeFn_jetStructure v) (coeFn_lpStructure v)
    v.jetStructure_comp_self v.lpStructure_comp_self (Label.isInvertible_line hN) h
    (range_nonempty _) smul_mem_range line_term_comp_jetStructure (conjugateJets_jetStructure v)
    (conjugateLp_lpStructure v) (eq_one_of_smul_eq hN)

/-- **The normal form of the signs** over the cylinder. -/
theorem exists_isNormalLine (hN : N.term.IsRegular) (v : N.UnitForm) :
    ∃ σ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts 1 (one_mul 1) a)
      (fun s t : Label v => N.lines 1 s.term t.term) N.conjugateJets N.conjugateLp (range .inr)
      (fun _ _ => complexSigns v.jetStructure v.lpStructure) σ :=
  exists_isNormalLine_of_eq hN v (funext₂ fun _ _ => lines_eq _ _) (isLineAction v)

/-- Operators whose limits are complex linear are almost complex linear. -/
theorem isAlmostComplex_of_mem_lines_one {β β' : ComplexTerm v}
    {K : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hK : K ∈ N.lines 1 β.1 β'.1) :
    PropertyP.IsAlmostComplex v.jetStructure v.lpStructure K :=
  MetricBundle.isAlmostComplex_of_mem_lineOperators (Ψ := N.frame.cylinderEnd 1 (one_mul 1))
    (F := N.bundle.imaginaryPairs) (F' := N.bundle.cylinder.imaginaryForms) (γ := imaginarySymbol)
    (L := (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary)))
    (L' := (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4))
    (fun c => (N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    (Y := v.field) (Y' := v.field) (coeFn_jetStructure v) (coeFn_lpStructure v)
    v.jetStructure_comp_self v.lpStructure_comp_self β.2.2 β'.2.2 hK

end Action

end SliceDatum

end FurtherProofs.InstantonKnot
