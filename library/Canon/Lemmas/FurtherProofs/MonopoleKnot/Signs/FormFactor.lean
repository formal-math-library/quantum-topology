/-
The factors of the signs of operators on forms over unions along necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedWhole
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FormSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.UnionFactor
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.UnionParts

/-!
# The factors for one-forms

Two manifolds are joined along longer and longer necks.  The signs of operators on one-forms over
the unions are products of signs over the halves, up to a factor for each neck.  These factors can
be chosen once for all gauges and subsequences.

## Main results

* `FurtherProofs.MonopoleKnot.FormSigns.AgreesAlong.hasParity`: parities in other gauges.
* `FurtherProofs.MonopoleKnot.FormSigns.exists_forall_multipliesAlong`: **the factors**.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (valueTurn)

noncomputable section

namespace FurtherProofs.MonopoleKnot.FormSigns

open InstantonKnot MetricBundle

section Gauges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T T₁ : MetricFrame I M 4}

/-- One-forms correspond if only the gauges of a metric change. -/
private theorem exists_isCarriedAlong (h : T₁.IsIdentification T (.refl M)) :
    ∃ (a : (trivial T ℝ).forms.jets ≃L[ℝ] (trivial T₁ ℝ).forms.jets)
      (b : Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume ≃L[ℝ]
        Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T₁.volume),
      IsCarriedAlong a b (OpenPartialHomeomorph.refl M) (fun _ => .id ℝ _) (fun _ => .id ℝ _) ∧
        ∀ {o : FormSigns T} {o₁ : FormSigns T₁}, o.AgreesAlong o₁ (.refl M) 1 →
          (∀ D ∈ o.operators 1,
            b.toContinuousLinearMap ∘L D ∘L a.symm.toContinuousLinearMap ∈ o₁.operators 1) ∧
          IsMultiple 1 (o.operators 1) (o.sign 1) ((o₁.sign 1).carried a.symm b.symm) := by
  have h1 : (trivial T₁ ℝ).IsEquivalence (trivial T ℝ) (.refl M) (fun _ => .refl ℝ ℝ) ∅ :=
    ⟨rfl, rfl, h.isPositive,
      fun _ _ _ _ _ _ => contMDiffAt_const (c := ContinuousLinearMap.id ℝ ℝ), isCompact_empty,
      by simpa using h.trivial (V := ℝ), fun _ => rfl⟩
  have h2 (x : M) : T₁.derivMatrix T (OpenPartialHomeomorph.refl M) x = 1 :=
    h1.derivMatrix_eq_one (notMem_empty x)
  have h3 : (T₁.stretch (1 : T₁.Metric).toStretch).IsIsometry (T.stretch (1 : T.Metric).toStretch)
      (.refl M) :=
    ⟨h.contMDiffOn, h.contMDiffOn_symm, fun x _ => ⟨1, one_mem _,
      MetricFrame.mfderiv_stretch_eq_iff.2 (by rw [h2]; rfl)⟩⟩
  have h4 := (h.trivial (V := ℝ)).forms.isCarriedAlong rfl rfl (PiLp 2 fun _ : Fin 4 => ℝ)
  have h5 (x : M) : (1 : T₁.Metric).toStretch.turnAlong (1 : T.Metric).toStretch
      (OpenPartialHomeomorph.refl M) x = 1 := by
    rw [MetricFrame.Stretch.turnAlong, h2]
    change (1 * 1 * 1⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) = 1
    rw [inv_one, mul_one, mul_one]
  have h6 : CarriesForms (F := trivial T ℝ) (F' := trivial T₁ ℝ) _ _ (OpenPartialHomeomorph.refl M)
      (fun _ => .refl ℝ ℝ) (1 : T.Metric) (1 : T₁.Metric) :=
    (congrArg₂ (IsCarriedAlong _ _ (OpenPartialHomeomorph.refl M))
      (funext fun x => ((congrArg (formMap · _) (h2 x)).trans formMap_one_id).symm)
      (funext fun x => ((congrArg (formMap · _)
        ((congrArg valueTurn (h5 x)).trans valueTurn_one)).trans formMap_one_id).symm)).mp h4
  exact ⟨_, _, h4, fun ho => ⟨ho.comp_comp_mem h3 h6, ho.isMultiple h3 h6⟩⟩

/-- **The parity** of the operators on one-forms does not see the gauges of a metric. -/
theorem AgreesAlong.hasParity {o : FormSigns T} {o₁ : FormSigns T₁}
    (ho : o.AgreesAlong o₁ (.refl M) 1) (h : T₁.IsIdentification T (.refl M)) {e : ZMod 2}
    (he : HasParity (o.operators 1) e) : HasParity (o₁.operators 1) e := by
  obtain ⟨a, b, -, k⟩ := exists_isCarriedAlong h
  obtain ⟨p, q, S, hS, i⟩ := (o.orientsMoving.isOperatorClass 1).exists_isInvertible
  obtain ⟨f, hf⟩ := (o₁.orientsMoving.isOperatorClass 1).exists_hasParity
  have h1 : corner (carried a b S) ∈ o₁.operators 1 := by
    rw [corner_carried]
    exact (k ho).1 _ hS
  rwa [← he hS i, hf h1 (isInvertible_carried i)]

end Gauges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L] {T' : MetricFrame I' L 4}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T'' : MetricFrame I'' R 4} {s : L → ℝ} {s' : R → ℝ}
  {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
  [∀ n, IsManifold I ∞ (M n)] [∀ n, MeasurableSpace (M n)] [∀ n, BorelSpace (M n)]
  [∀ n, BoundarylessManifold I (M n)] [∀ n, SigmaCompactSpace (M n)] [∀ n, T2Space (M n)]
  {T : ∀ n, MetricFrame I (M n) 4} {r : ℕ → ℝ}

/-- **One choice of the factors** by which the signs of operators on one-forms multiply, for all
gauges and subsequences. -/
theorem exists_forall_multipliesAlong (o' : FormSigns T') (o'' : FormSigns T'')
    (o : ∀ n, FormSigns (T n)) (ho : ∀ n, hull ((o n).operators 1) = (o n).operators 1)
    (hr : Tendsto r atTop atTop) (X : ∀ n, LongNeck T' s T'' s' (T n) (r n)) :
    ∃ ρ : ℕ → ℤ, (∀ n, ρ n * ρ n = 1) ∧ ∀ {ψ : ℕ → ℕ}, Tendsto ψ atTop atTop →
      ∀ {T₁' : MetricFrame I' L 4} {T₁'' : MetricFrame I'' R 4}
        {T₁ : ∀ n, MetricFrame I (M (ψ n)) 4} {X₁ : ∀ n, LongNeck T₁' s T₁'' s' (T₁ n) (r (ψ n))}
        {o₁' : FormSigns T₁'} {o₁'' : FormSigns T₁''} {o₁ : ∀ n, FormSigns (T₁ n)},
      T₁'.IsIdentification T' (.refl L) → T₁''.IsIdentification T'' (.refl R) →
      (∀ n, (T₁ n).IsIdentification (T (ψ n)) (.refl (M (ψ n)))) →
      (∀ n, (X₁ n).left = (X (ψ n)).left ∧ (X₁ n).right = (X (ψ n)).right) →
      o'.AgreesAlong o₁' (.refl L) 1 → o''.AgreesAlong o₁'' (.refl R) 1 →
      (∀ n, (o (ψ n)).AgreesAlong (o₁ n) (.refl (M (ψ n))) 1) →
      IsGlueingAlong atTop (fun n => (X₁ n).formPieces) (fun n => (o₁ n).operators 1)
        (o₁'.operators 1) (o₁''.operators 1) →
      MultipliesAlong atTop (fun n => (X₁ n).formPieces) (fun n => ρ (ψ n))
        (fun n => (o₁ n).operators 1) (fun n => (o₁ n).sign 1) (o₁'.operators 1) (o₁'.sign 1)
        (o₁''.operators 1) (o₁''.sign 1) := by
  obtain ⟨ρ, hρ, key⟩ := exists_forall_eventuallyEq (fun n => (X n).formPieces)
    (fun n => (o n).operators 1) (fun n => (o n).sign 1) (o'.operators 1) (o'.sign 1)
    (o''.operators 1) (o''.sign 1)
  refine ⟨ρ, hρ, fun {ψ} hψ {T₁' T₁'' T₁ X₁ o₁' o₁'' o₁} hT' hT'' hT hX ha' ha'' ha h => ?_⟩
  obtain ⟨χ, -, m⟩ := h.exists_multipliesAlong (fun n => (o₁ n).orientsMoving.orients 1)
    (o₁'.orientsMoving.orients 1) (o₁''.orientsMoving.orients 1)
  obtain ⟨a', b', h', k'⟩ := exists_isCarriedAlong hT'
  obtain ⟨a'', b'', h'', k''⟩ := exists_isCarriedAlong hT''
  choose a b h0 k using fun n => exists_isCarriedAlong (hT n)
  refine m.congr (key hψ (m.of_carried (a := a) (b := b) (a' := a') (b' := b') (a'' := a'')
    (b'' := b'') ?_ (.of_forall fun n => ?_) (fun n => (o (ψ n)).orientsMoving.orients 1)
    (o'.orientsMoving.orients 1) (o''.orientsMoving.orients 1)
    (fun n => (o (ψ n)).orientsMoving.isOperatorClass 1) (o'.orientsMoving.isOperatorClass 1)
    (o''.orientsMoving.isOperatorClass 1) (fun n => ho (ψ n)) (fun n => (k n (ha n)).1) (k' ha').1
    (k'' ha'').1 (fun n => (k n (ha n)).2) (k' ha').2 (k'' ha'').2))
  · exact LongNeck.isExhausting_pieces _ (fun n => X (ψ n)) (hr.comp hψ)
      (X 0).isNeckTime_left.contMDiff.continuous.measurable
      (X 0).isNeckTime_right.contMDiff.continuous.measurable _ _
  · exact LongNeck.isCarried_pieces (h0 n) h' h'' (fun _ => rfl) (fun _ => rfl)
      (fun x _ => ⟨congrArg (· x) (hX n).1, rfl, rfl⟩)
      fun x _ => ⟨congrArg (· x) (hX n).2, rfl, rfl⟩

end FurtherProofs.MonopoleKnot.FormSigns
