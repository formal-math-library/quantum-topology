/-
Signs in normal form over an orbifold are coherent signs for the operators on pairs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.NormalSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CarriedLines
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CoherentLines
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LinePairs

/-!
# Coherent signs for pairs

Forms over a cylinder are pairs of a function and a form on the slice.  Signs in normal form for the
operators on the forms are coherent signs for the operators on the pairs.

## Main results

* `FurtherProofs.Orbifold.AreLineSigns.carried`: coherent signs in two bundles.
* `FurtherProofs.Orbifold.MetricBundle.evolution_eq_lineOperator`: evolution operators.
* `FurtherProofs.Orbifold.AreLineSigns.toPairs`: coherent signs for forms.
* `FurtherProofs.Orbifold.SliceDatum.areLineSigns_carried`: **signs for pairs**.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm IsNormalLine cylinderSymbol imaginary
  imaginaryPair imaginarySymbol pairSymbol pairsIn translate valuesIn)

private theorem isInvertible_of_forall_eq {E F G H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H}
    {T : E →L[ℝ] F} {T' : G →L[ℝ] H} (h : ∀ u, b (T u) = T' (a u)) (hT : T.IsInvertible) :
    T'.IsInvertible := by
  obtain ⟨e, rfl⟩ := hT
  exact ⟨(a.symm.trans e).trans b, ContinuousLinearMap.ext fun u =>
    (h (a.symm u)).trans (congrArg T' (a.apply_symm_apply u))⟩

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W} {γ₀ : Fin (n + 1) → V →L[ℝ] V}
  {a : F'.jets ≃L[ℝ] F.cylinder.jets}
  {b : Lp W 2 Ψ.frame.cylinder.volume ≃L[ℝ] Lp V 2 Ψ.frame.cylinder.volume}
  {A : V' →L[ℝ] V} {B : W →L[ℝ] V} {𝓛 : Type*}
  {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {σ : 𝓛 → 𝓛 → BorderFunction F'.jets (Lp W 2 Ψ.frame.cylinder.volume)}
  {hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)}

/-- **Coherent signs** in one bundle are coherent signs in the other. -/
theorem AreLineSigns.carried (hσ : AreLineSigns γ L L' hF' β σ)
    (h : ∀ β u, b (F.lineOperator F' γ L L' β u) =
      F.lineOperator F.cylinder γ₀ (.id ℝ V) (.id ℝ V) β (a u))
    (ha : ∀ u, F.cylinder.jetValue (a u) =ᵐ[Ψ.frame.cylinder.volume] fun p => A (F'.jetValue u p))
    (hb : ∀ f, b f =ᵐ[Ψ.frame.cylinder.volume] fun p => B (f p)) :
    AreLineSigns γ₀ (.id ℝ V) (.id ℝ V) F.isIdentification_translate β
      fun s t => (σ s t).carried a b where
  isInvertible s := isInvertible_of_forall_eq (h (.const ℝ (β s))) (hσ.isInvertible s)
  orients s t := by
    have h1 := (hσ.orients s t).carried (a := a) (b := b)
      (MetricBundle.isOperatorClass_lineOperators hF' (hσ.isInvertible s) (hσ.isInvertible t))
    simpa only [carriedClass_lineOperators h] using h1
  multiplies r s t := (hσ.multiplies r s t).mono fun _ h1 =>
    multiplies_carried_lineOperators h hF' ha hb h1

omit [I.Boundaryless] in
/-- Evolution operators as operators over the cylinder with slice terms. -/
theorem MetricBundle.evolution_eq_lineOperator (β : Fin n → V →L[ℝ] V)
    (b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    F.evolution β b = F.lineOperator F.cylinder (cylinderSymbol β) (.id ℝ V) (.id ℝ V) b := by
  have h1 (f : Lp V 2 Ψ.frame.cylinder.volume) :
      (ContinuousLinearMap.id ℝ V).compLpL 2 Ψ.frame.cylinder.volume f = f :=
    Lp.ext (ContinuousLinearMap.coeFn_compLpL _ f)
  refine ContinuousLinearMap.ext fun J => ?_
  refine Eq.trans ?_ (MetricBundle.diracOperator_eq_add J).symm
  simp only [MetricBundle.evolution, ContinuousLinearMap.comp_apply, h1, add_apply]

end General

section Pairs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M 4} {Ψ : T.End J}
  {F : QuaternionBundle Ψ.frame} {𝓛 : Type*}
  {β : 𝓛 → Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
    Completion (SmoothSection F.imaginaryPairs)}
  {σ : 𝓛 → 𝓛 → BorderFunction F.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 Ψ.frame.cylinder.volume)}
  {hF' : ∀ c, F.cylinder.imaginaryForms.IsIdentification F.cylinder.imaginaryForms
    (translate Ψ.Slice c)}

omit [I.Boundaryless] in
private theorem toPairs_lineOperator (b : ℝ →ᵇ Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
    Completion (SmoothSection F.imaginaryPairs)) (K : F.cylinder.imaginaryForms.jets) :
    toPairs Ψ.frame (F.imaginaryPairs.lineOperator F.cylinder.imaginaryForms imaginarySymbol
      (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary))
      (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4) b K) =
    F.imaginaryPairs.lineOperator F.imaginaryPairs.cylinder (cylinderSymbol pairSymbol) (.id ℝ _)
      (.id ℝ _) b (F.toPairJets K) :=
  (evolution_toPairJets (fun _ => (toPairs Ψ.frame).apply_symm_apply _) K).symm.trans
    (DFunLike.congr_fun (MetricBundle.evolution_eq_lineOperator pairSymbol b) _)

/-- **Coherent signs** for the operators on forms are coherent signs for those on pairs. -/
theorem AreLineSigns.toPairs (hσ : AreLineSigns (F := F.imaginaryPairs)
      (F' := F.cylinder.imaginaryForms) imaginarySymbol
      (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary))
      (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4)
      hF' β σ) :
    AreLineSigns (F := F.imaginaryPairs) (F' := F.imaginaryPairs.cylinder)
      (cylinderSymbol pairSymbol) (.id ℝ _) (.id ℝ _) F.imaginaryPairs.isIdentification_translate β
      fun s t => (σ s t).carried F.toPairJets (toPairs Ψ.frame) := by
  refine hσ.carried (A := imaginaryPair.toContinuousLinearEquiv.toContinuousLinearMap)
    (B := imaginaryPair.toContinuousLinearEquiv.toContinuousLinearMap) toPairs_lineOperator
      (fun K => ?_) coeFn_toPairs
  rw [QuaternionBundle.jetValue_toPairJets]
  exact coeFn_toPairs _

end Pairs

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I} {ε : ℝ} (hε : ε * ε = 1)

private theorem line_eq (b : ℝ →ᵇ N.ZeroTerm) : N.line b =
    N.bundle.imaginaryPairs.lineOperator (Ψ := N.frame.cylinderEnd ε hε)
      N.bundle.cylinder.imaginaryForms imaginarySymbol
      (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary))
      (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4) b := by
  unfold line MetricBundle.lineOperator
  rfl

private theorem lines_eq (b b' : N.ZeroTerm) : N.lines ε b b' =
    N.bundle.imaginaryPairs.lineOperators (Ψ := N.frame.cylinderEnd ε hε)
      N.bundle.cylinder.imaginaryForms imaginarySymbol
      (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary))
      (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4)
      b b' := by
  unfold lines MetricBundle.lineOperators line MetricBundle.lineOperator
  rfl

/-- **Signs in normal form** are coherent signs for the operators on pairs. -/
theorem areLineSigns_carried {𝓛 Γ : Type*} [Group Γ] [MulAction Γ 𝓛] {β : 𝓛 → N.ZeroTerm}
    (hβ : ∀ s, (N.line (.const ℝ (β s))).IsInvertible)
    {a : Γ →* N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ] N.bundle.cylinder.imaginaryForms.jets}
    {b : Γ →* Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} {C : Set 𝓛}
    {ς σ : 𝓛 → 𝓛 → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (hσ : IsNormalLine atTop (fun r : Ioi (0 : ℝ) => N.cuts ε hε r)
      (fun s t => N.lines ε (β s) (β t)) a b C ς σ) :
    AreLineSigns (Ψ := N.frame.cylinderEnd ε hε) (F := N.bundle.imaginaryPairs)
      (cylinderSymbol pairSymbol) (.id ℝ _) (.id ℝ _)
      N.bundle.imaginaryPairs.isIdentification_translate β
      fun s t => (σ s t).carried N.bundle.toPairJets (toPairs N.frame) := by
  have h2 := hσ.orients
  have h3 := hσ.multiplies
  simp only [line_eq hε] at hβ
  simp only [lines_eq hε] at h2 h3
  exact AreLineSigns.toPairs (Ψ := N.frame.cylinderEnd ε hε) (F := N.bundle)
    (hF' := fun c => (N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
      ⟨hβ, h2, h3⟩

end SliceDatum

end FurtherProofs.Orbifold
