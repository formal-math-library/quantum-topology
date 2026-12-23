/-
Linearised equations on four-manifolds with long necks, with given limits at the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedConstant
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedSlicewise
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Stretching
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.UnionCuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FieldSplitting
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LimitSigns

/-!
# Linearised equations on long necks

Let the neck of a four-manifold become longer and longer.  The linearised equations at connections
which are glued from connections without time on the ends split into those on the two halves.  So
operators with given limits at the ends are glued from operators on the halves.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.isSplitting_glue`: the linearised equations.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.isGlueingAlong`: **operators with given
  limits**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I₁ L] [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I₂ R] [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {ρ : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (ρ i)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ'']
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
  {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}
  {B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
  {B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}} {A' : L → FormSpace} {A'' : R → FormSpace}

/-- **The linearised equations at glued connections** split, locally uniformly in the parameter. -/
theorem IsStretching.isSplitting_glue [l.NeBot] [Finite η] [Finite κ] [Finite κ']
    (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c) (hA' : A' ∈ W'.constant B)
    (hA'' : A'' ∈ W''.constant B') (hB : ∀ k, B (.inl k) = B' (.inl k)) (z : Λ' × Λ'') :
    IsSplitting (l ×ˢ 𝓝 z) (fun y => (X y.1).pieces (ImaginaryForm 4)
        (h.isGluedProblem y.1).left.isIdentification_imaginaryForms
        (h.isGluedProblem y.1).right.isIdentification_imaginaryForms)
      (fun y => (Q y.1).operator y.2 ((X y.1).glue A' A''))
      ((Q'.operator z.1 A').prodMap (Q''.operator z.2 A'')) := by
  obtain ⟨hs, hs'⟩ := isSlicewise_of_isGluedProblem h.isGluedProblem h.tendsto h.joinsEnds
  obtain ⟨c₁, hc₁⟩ := hA'.2
  obtain ⟨c₂, hc₂⟩ := hA''.2
  have h1 : ∀ᶠ y : ι × (Λ' × Λ'') in l ×ˢ 𝓝 z, 4 * max c₁ c₂ ≤ ρ y.1 :=
    tendsto_fst.eventually (h.tendsto.eventually_ge_atTop _)
  have h2 (k t y) (ht : max c₁ c₂ < t) : A' ((W'.endAt (.inl k)).map (t, y)) =
      liftForm ((B (.inl k)).1 y) :=
    hc₁ (.inl k) t y (((le_max_left _ _).trans_lt ht).trans_eq (one_mul t).symm)
  have h3 (k t y) (ht : max c₁ c₂ < -t) : A'' ((W''.endAt (.inl k)).map (t, y)) =
      liftForm ((B' (.inl k)).1 y) :=
    hc₂ (.inl k) t y (((le_max_right _ _).trans_lt ht).trans_eq (neg_one_mul t).symm)
  exact isSplitting_operator (l := l ×ˢ 𝓝 z) (X := fun y => X y.1) (P := fun y => Q y.1)
    (m := fun y => y.2) (fun y => (h.isGluedProblem y.1).left)
    (fun y => (h.isGluedProblem y.1).right) (h.tendsto.comp tendsto_fst) hs hs'
    (fun y => (W y.1).exists_isEmbedded) W'.exists_isEmbedded W''.exists_isEmbedded
    (.of_forall fun y => isField_of_mem_constant
      ((h.hasOuterEnds y.1).glue_mem_constant (h.joinsEnds y.1) hA' hA''))
    (isField_of_mem_constant hA')
    (isField_of_mem_constant hA'')
    ((continuous_fst.tendsto z).comp tendsto_snd) ((continuous_snd.tendsto z).comp tendsto_snd)
    (h1.mono fun y hy x => (h.joinsEnds y.1).glue_constant_left hy h2 h3 hB)
    (h1.mono fun y hy x => (h.joinsEnds y.1).glue_constant_right hy h2 h3 hB)

section Glueing

variable [l.NeBot] [Fintype η] [Fintype κ] [Fintype κ'] [DecidableEq η] [DecidableEq κ]
  [DecidableEq κ'] (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
  (hQ : ∀ i, (Q i).IsCylindrical (W i)) (hK : ∀ k, (K k).term.IsRegular)
  (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ k, (N' k).term.IsRegular)
  (hm' : ∀ l x, ((Q'.metric l).toFun x).PosDef) (hm'' : ∀ l x, ((Q''.metric l).toFun x).PosDef)
  (hm : ∀ i l x, (((Q i).metric l).toFun x).PosDef)
include h hQ hK hN hN' hm' hm'' hm

/-- The operators with given limits on the halves are glued. -/
theorem IsStretching.isGlueingAlong (hB : ∀ k, B (.inl k) = B' (.inl k)) (z : Λ' × Λ'') :
    IsGlueingAlong l (fun i => (X i).pieces (ImaginaryForm 4)
        (h.joinsEnds i).isIdentification_forms_left (h.joinsEnds i).isIdentification_forms_right)
      (fun i => (W i).limitClass (Q i) z (outerLimits B B')) (W'.limitClass Q' z.1 B)
      (W''.limitClass Q'' z.2 B') := by
  obtain ⟨i₀⟩ : Nonempty ι := l.nonempty_of_neBot
  obtain ⟨A', hA'⟩ := W'.exists_mem_constant B
  obtain ⟨A'', hA''⟩ := W''.exists_mem_constant B'
  have hs := fun ε hε => (h.isSplitting_glue hA' hA'' hB z ε hε).curry.mono
    fun _ hi => hi.self_of_nhds
  have hA (i : ι) := (h.hasOuterEnds i).glue_mem_constant (h.joinsEnds i) hA' hA''
  exact (isExhausting_pieces (ImaginaryForm 4) X h.tendsto
    (X i₀).isNeckTime_left.contMDiff.continuous.measurable
    (X i₀).isNeckTime_right.contMDiff.continuous.measurable _ _).isGlueingAlong
    (fun i => (hasEnds (Sum.rec hN hN') (hQ i) (hm i z)).isOperatorClass _)
    ((hasEnds (Sum.rec hK hN) h.isCylindrical_left (hm' z.1)).isOperatorClass B)
    ((hasEnds (Sum.rec hK hN') h.isCylindrical_right (hm'' z.2)).isOperatorClass B')
    (operator_mem_limitClass h.isCylindrical_left (isField_of_mem_constant hA')
      (constant_subset_near hA'))
    (operator_mem_limitClass h.isCylindrical_right (isField_of_mem_constant hA'')
      (constant_subset_near hA''))
    (.of_forall fun i C hC => add_mem_limitClass (operator_mem_limitClass (hQ i)
      (isField_of_mem_constant (hA i)) (constant_subset_near (hA i))) hC) hs

end Glueing

end FurtherProofs.InstantonKnot.LongNeck
