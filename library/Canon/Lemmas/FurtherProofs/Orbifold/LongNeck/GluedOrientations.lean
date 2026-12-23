/-
Signs which multiply for one parameter give orientations which are glued for all others.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GluedOrientations
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.GivenLimitSigns

/-!
# Orientations which are glued for all parameters

## Main results

* `FurtherProofs.Orbifold.LongNeck.IsStretching.exists_isGlued_of_multipliesAlong`: signs which
  multiply for one parameter give orientations which are glued for all others.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory Module
open FurtherProofs.InstantonKnot
  (AreJoinedLimits BorderFunction ImaginaryForm MultipliesAlong Orientation Orients
  neg_one_pow_mul_self)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ}
  {s' : R → ℝ} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type*} {l : Filter ι}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {ρ : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (ρ i)} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ'']
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
  {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}
  {B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
  {B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}}

variable [l.NeBot] [Fintype η] [Fintype κ] [Fintype κ']

section Signs

variable (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c) (hQ : ∀ i, (Q i).IsCylindrical (W i))
  (hK : ∀ k, (K k).term.IsRegular) (hN : ∀ k, (N k).term.IsRegular)
  (hN' : ∀ k, (N' k).term.IsRegular) (hm' : ∀ l x, IsStraight ((Q'.metric l).toFun x))
  (hm'' : ∀ l x, IsStraight ((Q''.metric l).toFun x))
  (hm : ∀ i l x, IsStraight (((Q i).metric l).toFun x)) {o' : ∀ x, Q'.Signs (W'.withLimits x)}
  {o'' : ∀ x, Q''.Signs (W''.withLimits x)} {o : ∀ i x, (Q i).Signs ((W i).withLimits x)}
include hQ hK hN hN' hm' hm'' hm

/-- **Signs which multiply for one parameter** give orientations which are glued for all others. -/
theorem IsStretching.exists_isGlued_of_multipliesAlong {χ : ι → ℤ}
    {σ' : BorderFunction F'.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T'.volume)}
    {σ'' : BorderFunction F''.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T''.volume)}
    {σ : ∀ i, BorderFunction (F i).imaginaryForms.jets (Lp (ImaginaryForm 4) 2 (T i).volume)}
    (hσ' : W'.AreSigns o' 0 B σ') (hσ'' : W''.AreSigns o'' 0 B' σ'')
    (hσ : ∀ i, (W i).AreSigns (o i) 0 (outerLimits B B') (σ i))
    (hB : ∀ k, B (.inl k) = B' (.inl k))
    (hχ : MultipliesAlong l (fun i => (X i).pieces (ImaginaryForm 4)
        (h.joinsEnds i).isIdentification_forms_left (h.joinsEnds i).isIdentification_forms_right) χ
      (fun i => (W i).limitClass (Q i) 0 (outerLimits B B')) σ (W'.limitClass Q' 0 B) σ'
      (W''.limitClass Q'' 0 B') σ'') (l₁ : Λ') (l₂ : Λ'') :
    ∃ U₁ ∈ 𝓝 l₁, ∃ U₂ ∈ 𝓝 l₂, Orientation.IsGlued l (fun i => (X i).pieces (ImaginaryForm 4)
        (h.joinsEnds i).isIdentification_forms_left (h.joinsEnds i).isIdentification_forms_right)
      (fun i _ _ => χ i) (fun i => (W i).nearSigns (o i) (U₁ ×ˢ U₂) (outerLimits B B'))
      (W'.nearSigns o' U₁ B) (W''.nearSigns o'' U₂ B') := by
  obtain ⟨A', hA'⟩ := W'.exists_mem_constant B
  obtain ⟨A'', hA''⟩ := W''.exists_mem_constant B'
  have hA (i : ι) := (h.hasOuterEnds i).glue_mem_constant (h.joinsEnds i) hA' hA''
  obtain ⟨s', hs', t'⟩ := exists_orientsMoving h.isCylindrical_left (Sum.rec hK hN) hm' o'
    (isField_of_mem_constant hA') (constant_subset_near hA')
  obtain ⟨s'', hs'', t''⟩ := exists_orientsMoving h.isCylindrical_right (Sum.rec hK hN') hm'' o''
    (isField_of_mem_constant hA'') (constant_subset_near hA'')
  choose s hs t using fun i => exists_orientsMoving (hQ i) (Sum.rec hN hN') (hm i) (o i)
    (isField_of_mem_constant (hA i)) (constant_subset_near (hA i))
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := hχ.exists_multipliesOver hs hs' hs''
    (fun z => h.isSplitting_glue hA' hA'' hB z) (z₀ := 0)
    (fun i => operator_mem_limitClass (hQ i) (isField_of_mem_constant (hA i))
      (constant_subset_near (hA i)))
    (operator_mem_limitClass h.isCylindrical_left (isField_of_mem_constant hA')
      (constant_subset_near hA'))
    (operator_mem_limitClass h.isCylindrical_right (isField_of_mem_constant hA'')
      (constant_subset_near hA''))
    (fun i _ _ S hS hi => (t i 0 (isField_of_mem_constant (hA i)) (constant_subset_near (hA i)) S hS
      hi).trans (hσ i (isField_of_mem_constant (hA i)) (constant_subset_near (hA i)) S hS hi).symm)
    (fun S hS hi => (t' 0 (isField_of_mem_constant hA') (constant_subset_near hA') S hS hi).trans
      (hσ' (isField_of_mem_constant hA') (constant_subset_near hA') S hS hi).symm)
    (fun S hS hi => (t'' 0 (isField_of_mem_constant hA'') (constant_subset_near hA'') S hS hi).trans
      (hσ'' (isField_of_mem_constant hA'') (constant_subset_near hA'') S hS hi).symm) l₁ l₂
  refine ⟨U₁, hU₁, U₂, hU₂, hU.isGlued hχ.isExhausting (f := fun _ z => z.1.1) (fun _ z => z.2.1)
    (g := fun z z' => (z.1.1, z'.1.1)) (fun z z' => ⟨z.2.1, z'.2.1⟩) (fun i z _ _ S hS hi => ?_)
      (fun z z' _ _ S hS hi => ?_) fun z z' _ _ S hS hi => ?_⟩
  · exact AreSigns.eq_sign_nearSigns (isField_of_mem_constant (hA i)) (constant_subset_near (hA i))
      (t i) z S hS hi
  · exact AreSigns.eq_sign_nearSigns (isField_of_mem_constant hA') (constant_subset_near hA') t' z
      S hS hi
  · exact AreSigns.eq_sign_nearSigns (isField_of_mem_constant hA'') (constant_subset_near hA'') t''
      z' S hS hi

end Signs

end FurtherProofs.Orbifold.LongNeck
