/-
Families of zeros of the equation with gauge fixing on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NearZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ZeroFamily

/-!
# Zeros of the equation with gauge fixing on long necks

Two matched solutions on the halves of longer and longer necks are glued.  If the small zeros of the
equations with gauge fixing on the halves are parametrised by spaces of finite dimension, then so
are those near the glued solutions, by pairs of parameters.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_isZeroFamily`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ''] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] [FiniteDimensional ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  [FiniteDimensional ℝ Φ'']
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
  {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}
  {z' : Λ' × (L → FormSpace)} {z'' : Λ'' × (R → FormSpace)}

omit [J.Boundaryless] [Finite η] [Finite κ] [Finite κ'] in
/-- **Families of zeros near glued solutions.** -/
theorem IsStretching.exists_isZeroFamily [l.NeBot]
    (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
    (hz' : (Q'.problem c').IsSolution z') (hz'' : (Q''.problem c'').IsSolution z'')
    (hab : W'.AreMatched W'' z'.2 z''.2)
    {S : ∀ i, (Λ' × Λ'') × (F i).imaginaryForms.jets →
      Lp (ImaginaryForm 4) 2 (T i).volume × (Φ' × Φ'')}
    (hS : ∀ᶠ i in l, ContDiff ℝ 2 (S i) ∧
      ((Q i).problem (c i)).IsSliceMap ((z'.1, z''.1), (X i).glue z'.2 z''.2) (S i))
    {S' : Λ' × F'.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T'.volume × Φ'}
    (hS' : ContDiff ℝ 2 S' ∧ (Q'.problem c').IsSliceMap z' S')
    {S'' : Λ'' × F''.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T''.volume × Φ''}
    (hS'' : ContDiff ℝ 2 S'' ∧ (Q''.problem c'').IsSliceMap z'' S'')
    {Θ' Θ'' : Type*} [NormedAddCommGroup Θ'] [NormedSpace ℝ Θ'] [FiniteDimensional ℝ Θ']
    [NormedAddCommGroup Θ''] [NormedSpace ℝ Θ''] [FiniteDimensional ℝ Θ'']
    {j' : Θ' → Λ' × F'.imaginaryForms.jets} {j'' : Θ'' → Λ'' × F''.imaginaryForms.jets} {a : Θ'}
    {b : Θ''} (hj' : IsRegularFamily S' j' a) (hj'' : IsRegularFamily S'' j'' b) :
    ∃ U θ, (a, b) ∈ U ∧
      IsZeroFamily l X (fun i => (h.isGluedProblem i).left.isIdentification_imaginaryForms)
        (fun i => (h.isGluedProblem i).right.isIdentification_imaginaryForms) S j' j'' U θ ∧
      ∀ N ∈ 𝓝 (a, b), ∃ ρ > 0, ∀ᶠ i in l, ∀ y, ‖y‖ ≤ ρ → S i y = 0 → ∃ p ∈ N ∩ U, θ i p = y := by
  obtain ⟨h1, h2⟩ := isSlicewise_of_isGluedProblem h.isGluedProblem h.tendsto h.joinsEnds
  obtain ⟨hA', hA''⟩ := hab.exists_isNear_glue h.tendsto h.joinsEnds
  have hA (i : ι) := isField_glue (X i) (h.joinsEnds i).isIdentification_left
    (h.joinsEnds i).isIdentification_right hz'.isField hz''.isField
  obtain ⟨δ', hδ', h3⟩ := TendsToHalf.exists_isHalfMap (fun i => (h.isGluedProblem i).left) h1 hA'
    hA hz'.isField (hS.mono fun _ => And.right) hS'.2
  obtain ⟨δ'', hδ'', h4⟩ := TendsToHalf.exists_isHalfMap (X := fun i => (X i).swap)
    (fun i => (h.isGluedProblem i).right) h2 hA'' hA hz''.isField (hS.mono fun _ => And.right)
      hS''.2
  have i₀ := l.nonempty_of_neBot.some
  have hs : Continuous s := (X i₀).isNeckTime_left.contMDiff.continuous
  have hs' : Continuous s' := (X i₀).isNeckTime_right.contMDiff.continuous
  exact LongNeck.exists_isZeroFamily h3 h4 hδ' hδ'' h.tendsto hs.measurable hs'.measurable
    (hS.mono fun i hi => hi.1.of_le one_le_two) (hS'.1.of_le one_le_two) (hS''.1.of_le one_le_two)
    (h1.commutesWithTime hs hz'.isField.1 (Family.isLinearization hz'.isField hS'.2
      (hS'.1.contDiffAt.differentiableAt two_ne_zero)))
    (h2.commutesWithTime hs' hz''.isField.1 (Family.isLinearization hz''.isField hS''.2
      (hS''.1.contDiffAt.differentiableAt two_ne_zero))) hj' hj''

end FurtherProofs.InstantonKnot.LongNeck
