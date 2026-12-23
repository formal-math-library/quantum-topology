/-
Tangent vectors at glued solutions on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CoordinateChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedRegular
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.TangentLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FrameCoordinates

/-!
# Tangent spaces at glued solutions

Two matched regular solutions on the halves of longer and longer necks are glued.  Then connections
near the glued ones are regular in the end, and their dimension is the sum of the dimensions.  The
orthonormal bases of the tangent spaces on the halves give bases of the glued tangent spaces.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.fieldOperator_family`: constant families.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.isSplitting_linearEquation`: the linearised
  equations split in the limit.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_tangentBasis`: the bases.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.eventually_isRegularPoint`: the dimension.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Operators with parameters and conditions which split in the limit, without these. -/
private theorem IsSplitting.withoutParameters {ι : Type*} {l : Filter ι} {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℝ (F i)] {E₁ F₁ E₂ F₂ Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup Λ']
    [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ']
    [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
    {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)} {L' : Λ' × E₁ →L[ℝ] F₁ × Φ'}
    {L'' : Λ'' × E₂ →L[ℝ] F₂ × Φ''} {L : ∀ i, (Λ' × Λ'') × E i →L[ℝ] F i × (Φ' × Φ'')}
    (h : IsSplitting l (fun i => (P i).extend (Λ' × Λ'') (Φ' × Φ''))
      (fun i => L i ∘L (ContinuousLinearEquiv.prodComm ℝ (E i) (Λ' × Λ'') : _ →L[ℝ] _))
      (beside (L' ∘L (ContinuousLinearEquiv.prodComm ℝ E₁ Λ' : _ →L[ℝ] _))
        (L'' ∘L (ContinuousLinearEquiv.prodComm ℝ E₂ Λ'' : _ →L[ℝ] _))))
    {T : ∀ i, E i →L[ℝ] F i} {S' : E₁ →L[ℝ] F₁} {S'' : E₂ →L[ℝ] F₂}
    (hT : ∀ᶠ i in l, .fst ℝ (F i) (Φ' × Φ'') ∘L L i ∘L .inr ℝ (Λ' × Λ'') (E i) = T i)
    (hS' : .fst ℝ F₁ Φ' ∘L L' ∘L .inr ℝ Λ' E₁ = S')
    (hS'' : .fst ℝ F₂ Φ'' ∘L L'' ∘L .inr ℝ Λ'' E₂ = S'') : IsSplitting l P T (S'.prodMap S'') := by
  subst hS' hS''
  have h1 := h.corner
  rw [corner_beside] at h1
  intro ε hε
  filter_upwards [h1 ε hε, hT] with i h1 h2
  rw [← h2]
  exact h1

/-- The linearised equation of a constant family. -/
theorem Perturbation.fieldOperator_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} (P : Perturbation F) (A : M → FormSpace) :
    ((P.family (Unit × Unit)).problem fun _ _ => ()).fieldOperator (((), ()), A) =
      P.problem.fieldOperator ((), A) := by
  have h1 : ((P.family (Unit × Unit)).problem fun _ _ => ()) =
      P.problem.change (.prodUnique ℝ Unit Unit) (.refl ℝ Unit) := by
    unfold Problem.change Family.problem
    congr 1
  rw [h1]
  exact Problem.fieldOperator_change _ _

namespace LongNeck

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

/-- The linearised equations in the direction of the forms split in the limit. -/
theorem IsStretching.isSplitting_fieldOperator
    (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
    (hz' : (Q'.problem c').IsSolution z') (hz'' : (Q''.problem c'').IsSolution z'')
    (hab : W'.AreMatched W'' z'.2 z''.2)
    {z : ∀ i, (Λ' × Λ'') × (M i → FormSpace)} {x : ∀ i, (Λ' × Λ'') × (F i).imaginaryForms.jets}
    (hx : Tendsto (fun i => ‖x i‖) l (𝓝 0)) (hz : ∀ᶠ i in l,
      (F i).theory.IsTranslate ((z'.1, z''.1), (X i).glue z'.2 z''.2) (x i) (z i) ∧
        (F i).theory.IsField (z i).2) :
    IsSplitting l (fun i => (X i).pieces (ImaginaryForm 4)
        (h.isGluedProblem i).left.isIdentification_imaginaryForms
        (h.isGluedProblem i).right.isIdentification_imaginaryForms)
      (fun i => ((Q i).problem fun _ _ => ()).fieldOperator (z i))
      (((Q'.problem fun _ _ => ()).fieldOperator z').prodMap
        ((Q''.problem fun _ _ => ()).fieldOperator z'')) := by
  obtain ⟨C', hC'⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨C'', hC''⟩ := W''.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨D', hD'⟩ := Family.exists_isLinearization h.isCondition_left hz'.isField
    (F'.imaginaryForms.isEmbedded hC')
  obtain ⟨D'', hD''⟩ := Family.exists_isLinearization h.isCondition_right hz''.isField
    (F''.imaginaryForms.isEmbedded hC'')
  have h1 := h.eventually_isLinearization hz
  have h2 := h.isSplitting hz' hz'' hab hx hz hD' hD'' h1
  exact h2.withoutParameters
    ((hz.and h1).mono fun i hi => Family.fst_comp_eq_fieldOperator hi.2 hi.1.2)
    (Family.fst_comp_eq_fieldOperator hD' hz'.isField)
    (Family.fst_comp_eq_fieldOperator hD'' hz''.isField)

variable {P' : Perturbation F'} {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    {a : L → FormSpace} {b : R → FormSpace} (ha : P'.problem.IsSolution ((), a))
    (hb : P''.problem.IsSolution ((), b)) (hab : W'.AreMatched W'' a b)
    {A : ∀ i, M i → FormSpace} {x : ∀ i, (F i).imaginaryForms.jets}
    (hx : Tendsto (fun i => ‖x i‖) l (𝓝 0))
    (hA : ∀ᶠ i in l, (F i).theory.IsTranslate ((), (X i).glue a b) ((), x i) ((), A i) ∧
      (F i).theory.IsField (A i))
include h ha hb hab hx hA

/-- The linearised equations at connections near glued solutions split in the limit. -/
theorem IsStretching.isSplitting_linearEquation :
    IsSplitting l (fun i => (X i).pieces (ImaginaryForm 4)
        (h.isGluedProblem i).left.isIdentification_imaginaryForms
        (h.isGluedProblem i).right.isIdentification_imaginaryForms)
      (fun i => (P i).linearEquation (A i))
      ((P'.linearEquation a).prodMap (P''.linearEquation b)) := by
  have h1 := h.isSplitting_fieldOperator ha hb hab (x := fun i => (((), ()), x i))
    (z := fun i => (((), ()), A i)) (hx.congr fun i => by simp [Prod.norm_def]) <| by
      filter_upwards [hA] with i ⟨⟨w, hw, hwA⟩, hi⟩
      exact ⟨⟨w, hw, Prod.ext rfl (congrArg Prod.snd hwA :)⟩, hi⟩
  simp only [Perturbation.fieldOperator_family] at h1
  exact h1

variable {k k' : ℕ} (hk : P'.IsRegularPoint k a) (hk' : P''.IsRegularPoint k' b)
  (hs : Measurable s) (hs' : Measurable s') {C' C'' : ℝ≥0}
  (hC' : F'.imaginaryForms.IsEmbedded C') (hC'' : F''.imaginaryForms.IsEmbedded C'')
include hk hk' hs hs' hC' hC''

/-- **Bases of the tangent spaces** at connections near glued solutions. -/
theorem IsStretching.exists_tangentBasis :
    ∃ u : ∀ i, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k') →L[ℝ]
        (F i).imaginaryForms.jets,
      (∀ᶠ i in l, (((P i).linearEquation (A i)).prod ((P'.frameCoordinates k a).prodMap
          (P''.frameCoordinates k' b) ∘L ((X i).pieces (ImaginaryForm 4)
            (h.isGluedProblem i).left.isIdentification_imaginaryForms
            (h.isGluedProblem i).right.isIdentification_imaginaryForms).cut)).IsInvertible ∧
        ∀ w, (P i).linearEquation (A i) (u i w) = 0 ∧
          (P'.frameCoordinates k a).prodMap (P''.frameCoordinates k' b)
            (((X i).pieces (ImaginaryForm 4)
              (h.isGluedProblem i).left.isIdentification_imaginaryForms
              (h.isGluedProblem i).right.isIdentification_imaginaryForms).cut (u i w)) = w) ∧
      ∀ w, Tendsto (fun i => ((X i).pieces (ImaginaryForm 4)
        (h.isGluedProblem i).left.isIdentification_imaginaryForms
        (h.isGluedProblem i).right.isIdentification_imaginaryForms).cut (u i w)) l
          (𝓝 (P'.frameJet k a w.1, P''.frameJet k' b w.2)) := by
  simp only [← hk.inverse_apply ha.isField hC', ← hk'.inverse_apply hb.isField hC'']
  exact exists_kernel h.tendsto hs hs' (h.isSplitting_linearEquation ha hb hab hx hA)
    (hk.isInvertible_fieldOperator_prod ha.isField hC')
    (hk'.isInvertible_fieldOperator_prod hb.isField hC'')

/-- **Connections near glued solutions are regular**, and the dimensions add. -/
theorem IsStretching.eventually_isRegularPoint :
    ∀ᶠ i in l, (P i).IsRegularPoint (k + k') (A i) := by
  obtain ⟨u, hu, -⟩ := h.exists_tangentBasis ha hb hab hx hA hk hk' hs hs' hC' hC''
  filter_upwards [hu, hA] with i hi hi'
  obtain ⟨C, hC⟩ := (W i).isEndSystem.exists_isSobolevPiece_univ
  have h1 := Perturbation.isRegularPoint_of_isInvertible_prod hi'.2
    ((F i).imaginaryForms.isEmbedded hC) hi.1
  rwa [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h1

end LongNeck

end FurtherProofs.InstantonKnot
