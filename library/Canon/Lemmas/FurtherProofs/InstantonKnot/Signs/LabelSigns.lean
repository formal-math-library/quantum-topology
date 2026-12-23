/-
Gauge transformations between connections with limits keep the signs of the linearised equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.AllMetrics
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexClassSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexHessian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FieldLabels
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GaugeEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GaugeLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MetricLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingSymmetry

/-!
# Gauge transformations and signs of operators with limits

The linearised equations at connections which tend to critical connections at the ends belong to
classes of operators with given limits.  Signs of these classes which multiply when operators over
the cylinders are glued to the ends are unique up to one sign.  So a gauge transformation which is
constant far out keeps them up to one sign.  There are also operators with complex linear limits,
and for them the sign is `1`.  Gauge transformations between connections with limits are limits of
gauge transformations which are constant far out.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.AreLabelSigns`: signs which multiply.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.AreLabelSigns.areGaugeSigns`: **gauge
  transformations keep the signs.**
-/

open scoped Manifold ContDiff
open Set Function Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

section Abstract

variable {ι κ : Type*} {l : Filter ι} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Other signs over the second piece. -/
private theorem Multiplies.of_isMultiple {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {𝒟 : Set (E →L[ℝ] F)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)}
    {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ : BorderFunction E F} {σ₁ : BorderFunction E₁ F₁}
    {σ₂ τ₂ : BorderFunction E₂ F₂} {χ : ℤ} (h : Multiplies l P 1 𝒟 σ 𝒟₁ σ₁ 𝒟₂ τ₂) (hχ : χ = 1)
    (hσ₂ : IsMultiple 1 𝒟₂ σ₂ τ₂) : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂ := by
  subst hχ
  intro p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ i₁ i₂
  have h3 := h S₁ S₂ h₁ h₂ i₁ i₂
  rwa [hσ₂ S₂ h₂ i₂, one_mul (σ₂ S₂)] at h3

variable [Finite κ] [DecidableEq κ] [l.NeBot] [CompleteSpace E] [CompleteSpace F]
  {E₀ F₀ : κ → Type*} [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)]
  [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)]
  {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)} {𝓛 𝓒 : κ → Type*}
  {Y : ∀ k, ι → ι → Pieces (E₀ k) (F₀ k) (E₀ k × E₀ k) (F₀ k × F₀ k)}
  {𝒟 : (∀ k, 𝓛 k) → Set (E →L[ℝ] F)} {𝒟₀ : ∀ k, 𝓛 k → 𝓛 k → Set (E₀ k →L[ℝ] F₀ k)}
  {σ : (∀ k, 𝓛 k) → BorderFunction E F} {σ₀ : ∀ k, 𝓛 k → 𝓛 k → BorderFunction (E₀ k) (F₀ k)}
  {χ : (∀ k, 𝓛 k) → ∀ k, 𝓛 k → ℤ} {f : ∀ k, 𝓒 k → 𝓛 k}

/-- The signs at the limits in `𝓒` are kept if other signs are kept there. -/
private theorem HasEnds.isMultiple_one_carried (h : HasEnds l P Y 𝒟 𝒟₀)
    (hσ₀ : ∀ k s t, Orients (𝒟₀ k s t) (σ₀ k s t)) (hχ : ∀ x k t, χ x k t * χ x k t = 1)
    (hσ : ∀ x, Orients (𝒟 x) (σ x))
    (hm : ∀ x k t, Multiplies l (P k) (χ x k t) (𝒟 (update x k t)) (σ (update x k t)) (𝒟 x) (σ x)
      (𝒟₀ k (x k) t) (σ₀ k (x k) t)) {ρ : BorderFunction E F}
    (hρ : ∀ x : ∀ k, 𝓒 k, Orients (𝒟 fun k => f k (x k)) ρ)
    (hρm : ∀ (x : ∀ k, 𝓒 k) k t, Multiplies l (P k) (χ (fun k => f k (x k)) k (f k t))
      (𝒟 fun j => f j (update x k t j)) ρ (𝒟 fun k => f k (x k)) ρ (𝒟₀ k (f k (x k)) (f k t))
      (σ₀ k (f k (x k)) (f k t))) {x y : ∀ k, 𝓒 k} {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F}
    (hab : ∀ T ∈ 𝒟 fun k => f k (x k),
      b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈ 𝒟 fun k => f k (y k))
    (hρg : IsMultiple 1 (𝒟 fun k => f k (x k)) ρ (ρ.carried a.symm b.symm)) :
    IsMultiple 1 (𝒟 fun k => f k (x k)) (σ fun k => f k (x k))
      ((σ fun k => f k (y k)).carried a.symm b.symm) := by
  obtain ⟨c, -, h1⟩ := (h.comp f).exists_isMultiple (fun _ _ _ => hσ₀ _ _ _)
    (fun _ _ _ => hχ _ _ _) hρ (fun _ => hσ _) hρm fun x k t => by
      simp only [apply_update f]
      exact hm (fun k => f k (x k)) k (f k t)
  intro p q S hS i
  refine (h1 y (carried a b S) (corner_carried (a := a) (b := b) S ▸ hab _ hS)
    (isInvertible_carried i)).trans ?_
  rw [h1 x S hS i, one_mul]
  exact congrArg (c * ·) ((hρg S hS i).trans (one_mul _))

end Abstract

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ}

open SliceDatum (Label ComplexTerm)

namespace QuaternionBundle.Ends

/-- The signs `σ x` of the operators with the limits `x` at the ends multiply when operators over
the cylinders are glued to the ends.  Gauge transformations keep the signs `σ₀` over the cylinders,
which are those of complex linear operators if the limits are complex linear. -/
structure AreLabelSigns (W : F.Ends N ε) {v : ∀ k, (N k).UnitForm}
    (σ₀ : ∀ k, Label (v k) → Label (v k) →
      BorderFunction (N k).bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume))
    (χ : (∀ k, Label (v k)) → ∀ k, Label (v k) → ℤ)
    (σ : (∀ k, Label (v k)) → T.Metric →
      BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)) : Prop where
  orients (k : κ) (s t : Label (v k)) : Orients ((N k).lines (ε k) s.term t.term) (σ₀ k s t)
  isMultiple_smul (k : κ) (g : (N k).bundle.gaugeGroup) (s t : Label (v k)) :
    IsMultiple 1 ((N k).lines (ε k) s.term t.term) (σ₀ k s t)
      ((σ₀ k (g • s) (g • t)).carried ((N k).conjugateJets g).symm ((N k).conjugateLp g).symm)
  isMultiple_complexSigns (k : κ) (C C' : ComplexTerm (v k)) :
    IsMultiple 1 ((N k).lines (ε k) C.1 C'.1) (σ₀ k (.inr C) (.inr C'))
      (complexSigns (v k).jetStructure (v k).lpStructure)
  mul_self (x : ∀ k, Label (v k)) (k : κ) (t : Label (v k)) : χ x k t * χ x k t = 1
  smul (g : ∀ k, (N k).bundle.gaugeGroup) (x : ∀ k, Label (v k)) (k : κ) (t : Label (v k)) :
    χ (fun k => g k • x k) k (g k • t) = χ x k t
  eq_one (C : ∀ k, ComplexTerm (v k)) (k : κ) (t : ComplexTerm (v k)) :
    χ (fun k => .inr (C k)) k (.inr t) = 1
  orientsMoving (x : ∀ k, Label (v k)) : OrientsMoving F.metricOperator (W.labelClass x) (σ x)
  multiplies (x : ∀ k, Label (v k)) (k : κ) (t : Label (v k)) (G : T.Metric) :
    Multiplies atTop (W.pieces k) (χ x k t) (W.labelClass (update x k t) G) (σ (update x k t) G)
      (W.labelClass x G) (σ x G) ((N k).lines (ε k) (x k).term t.term) (σ₀ k (x k) t)

namespace AreLabelSigns

variable {W : F.Ends N ε} {v : ∀ k, (N k).UnitForm}
  {σ₀ : ∀ k, Label (v k) → Label (v k) → BorderFunction (N k).bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
  {χ : (∀ k, Label (v k)) → ∀ k, Label (v k) → ℤ}
  {σ : (∀ k, Label (v k)) → T.Metric →
    BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
  (h : W.AreLabelSigns σ₀ χ σ) (hN : ∀ k, (N k).term.IsRegular)

include h hN

/-- Gauge transformations which are constant far out keep the signs for complex linear limits and
the metric of the ends. -/
private theorem isMultiple_one {g : F.boundedGaugeGroup} {C C' : ∀ k, ComplexTerm (v k)}
    (hg : ∀ T ∈ W.labelClass (fun k => .inr (C k)) 1, (F.lpAction g).toContinuousLinearMap ∘L T ∘L
      (F.jetAction g).symm.toContinuousLinearMap ∈ W.labelClass (fun k => .inr (C' k)) 1) :
    IsMultiple 1 (W.labelClass (fun k => .inr (C k)) 1) (σ (fun k => .inr (C k)) 1)
      ((σ (fun k => .inr (C' k)) 1).carried (F.jetAction g).symm (F.lpAction g).symm) :=
  W.exists_complexClassSigns.elim fun _ hρ => ((W.hasEnds_isMoving hN).1 1).isMultiple_one_carried
    (f := fun _ => Sum.inr) h.orients h.mul_self (fun x => (h.orientsMoving x).orients 1)
    (fun x k t => h.multiplies x k t 1) hρ.1
    (fun C k t => (hρ.2.1 C k t).of_isMultiple (h.eq_one C k t)
      (h.isMultiple_complexSigns k (C k) t)) hg (hρ.2.2 g C)

/-- **Gauge transformations which are constant far out** keep the signs. -/
private theorem carriesSigns {g : F.boundedGaugeGroup} {s : ∀ k, (N k).bundle.gaugeGroup}
    (hg : ∃ R, ∀ k t y, R < ε k * t → g.1.1 ((W.endAt k).map (t, y)) = (s k).1 y)
    {x y : ∀ k, Label (v k)} (hy : y = fun k => s k • x k) (G : T.Metric) :
    CarriesSigns (W.labelClass x G) (σ x G) (W.labelClass y G) (σ y G) (F.jetAction g)
      (F.lpAction g) := by
  subst hy
  have h1 (G : T.Metric) := W.isEndSymmetry (G := G) g s hg (fun k => h.isMultiple_smul k (s k))
    (h.smul s)
  let C : ∀ k, ComplexTerm (v k) := fun _ => Classical.arbitrary _
  exact IsEndSymmetry.carriesSigns h1 (W.hasEnds_isMoving hN).1 h.orients h.mul_self
    h.orientsMoving h.multiplies (x₀ := fun k => .inr (C k))
    (h.isMultiple_one hN (C' := fun k => s k • C k)
      fun _ hT => (h1 1).mem (x := fun k => .inr (C k)) hT) x G

omit h in
private theorem isClosed_labelClass (x : ∀ k, Label (v k)) (G : T.Metric) :
    IsClosed (W.labelClass x G) :=
  isClosed_endClass fun k =>
    (((W.hasEnds_isMoving (v := v) hN).1 G).isGlueing x k (x k)).isExhausting

omit [Fintype κ] [DecidableEq κ] h hN in
private theorem inl_eq_smul {B C : ∀ k, {B // (N k).term.IsCritical B}}
    {s : ∀ k, (N k).bundle.gaugeGroup}
    (hs : ∀ k, (C k).1 = (N k).bundle.gaugeTransform (fun y => ((s k).1 y)⁻¹) (B k).1) :
    (fun k => (.inl (C k) : Label (v k))) = fun k => s k • .inl (B k) := by
  refine funext fun k => ?_
  obtain ⟨B', h1, h2⟩ := Label.smul_inl (v := v k) (s k) (B k)
  rw [h1]
  exact congrArg _ (Subtype.ext ((hs k).trans h2.symm))

/-- **Gauge transformations between connections with limits** keep the signs. -/
theorem areGaugeSigns :
    AreGaugeSigns F.jetAction F.lpAction (fun B => {A : F.Field | A.1 ∈ W.near B}) F.metricOperator
      (fun B => W.labelClass fun k => (.inl (B k) : Label (v k)))
      fun B => σ fun k => .inl (B k) := by
  refine ⟨fun _ => h.orientsMoving _, fun g G hA hA' => ?_⟩
  refine (W.exists_norm_conjugateJets_sub_le hN hA g hA').elim fun s hs => ?_
  exact carriesSigns_of_limit ((h.orientsMoving _).orients G)
    ((h.orientsMoving _).isOperatorClass G) (isClosed_labelClass hN _ G) fun δ hδ =>
      (hs.2 δ hδ).elim fun g' hg => ⟨F.jetAction g', F.lpAction g',
        h.carriesSigns hN hg.1 (inl_eq_smul hs.1) G, hg.2.1,
        ContinuousLinearMap.opNorm_le_bound _ hδ.le hg.2.2⟩

end AreLabelSigns

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
