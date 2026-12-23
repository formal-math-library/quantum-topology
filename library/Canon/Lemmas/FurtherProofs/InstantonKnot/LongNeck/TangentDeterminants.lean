/-
Orthonormal bases of the tangent spaces at glued solutions in the limit.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.DensityLimit

/-!
# Orthonormal bases at glued solutions

On longer and longer necks the bases of the tangent spaces which come from the orthonormal ones on
the halves are orthonormal in the limit.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.tendsto_abs_det_frameCoordinates`: their determinants.
-/

open scoped Manifold ContDiff Topology NNReal RealInnerProductSpace
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Inner products of tangent vectors are those of their coordinates. -/
theorem Perturbation.IsRegularPoint.inner_frameJet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace} {k : ℕ} {C : ℝ≥0}
    (h : P.IsRegularPoint k A) (hA : F.theory.IsField A) (hC : F.imaginaryForms.IsEmbedded C)
    (v w : EuclideanSpace ℝ (Fin k)) : ⟪F.imaginaryForms.jetValue (P.frameJet k A v),
      F.imaginaryForms.jetValue (P.frameJet k A w)⟫ = ⟪v, w⟫ := by
  have h1 (v : EuclideanSpace ℝ (Fin k)) : F.imaginaryForms.jetValue (P.frameJet k A v) =
      ∑ i, v i • P.frameValue k A i := by
    simp only [frameJet_apply, map_sum, map_smul]
    rfl
  rw [h1, h1, (h.orthonormal hA hC).inner_sum, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Inner products of the two parts of vectors. -/
private theorem inner_add_inner {k j : ℕ} (v w : EuclideanSpace ℝ (Fin (k + j))) :
    ⟪(EuclideanSpace.finAddEquivProd v).1, (EuclideanSpace.finAddEquivProd w).1⟫ +
      ⟪(EuclideanSpace.finAddEquivProd v).2, (EuclideanSpace.finAddEquivProd w).2⟫ = ⟪v, w⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_add]
  rfl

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
  {hF' : ∀ i, F'.imaginaryForms.IsIdentification (F i).imaginaryForms (X i).left}
  {hF'' : ∀ i, F''.imaginaryForms.IsIdentification (F i).imaginaryForms (X i).right}
  {P' : Perturbation F'} {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}
  {a : L → FormSpace} {b : R → FormSpace} {A : ∀ i, M i → FormSpace} {k j : ℕ} {C' C'' : ℝ≥0}

/-- **The determinants of the bases** of the tangent spaces which come from the orthonormal bases on
the halves. -/
theorem tendsto_abs_det_frameCoordinates (hk : P'.IsRegularPoint k a) (ha : F'.theory.IsField a)
    (hC' : F'.imaginaryForms.IsEmbedded C') (hj : P''.IsRegularPoint j b)
    (hb : F''.theory.IsField b) (hC'' : F''.imaginaryForms.IsEmbedded C'')
    {u : ∀ i, EuclideanSpace ℝ (Fin (k + j)) →L[ℝ] (F i).imaginaryForms.jets}
    (hA : ∀ᶠ i in l, (P i).IsRegularPoint (k + j) (A i) ∧ (F i).theory.IsField (A i) ∧
      (∃ C, (F i).imaginaryForms.IsEmbedded C) ∧ ∀ w, (P i).linearEquation (A i) (u i w) = 0)
    (hu : ∀ w, Tendsto (fun i => ((X i).pieces (ImaginaryForm 4) (hF' i) (hF'' i)).cut (u i w)) l
      (𝓝 (P'.frameJet k a (EuclideanSpace.finAddEquivProd w).1,
        P''.frameJet j b (EuclideanSpace.finAddEquivProd w).2))) :
    Tendsto (fun i => |((P i).frameCoordinates (k + j) (A i) ∘L u i).det|) l (𝓝 1) := by
  have h1 (m n : Fin (k + j)) : Tendsto (fun i =>
      ⟪(F i).imaginaryForms.jetValue (u i (EuclideanSpace.single m 1)),
        (F i).imaginaryForms.jetValue (u i (EuclideanSpace.single n 1))⟫) l
          (𝓝 (if m = n then 1 else 0)) := by
    have h1 := tendsto_inner_jetValue (hu (EuclideanSpace.single m 1))
      (hu (EuclideanSpace.single n 1))
    rw [hk.inner_frameJet ha hC', hj.inner_frameJet hb hC'', inner_add_inner,
      EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply] at h1
    exact h1
  have h2 := tendsto_abs_det_innerCoordinates (f := fun i => (P i).frameValue (k + j) (A i))
    (C := .id ℝ _) (u := fun i => (F i).imaginaryForms.jetValue ∘L u i)
    (v := fun i => (F i).imaginaryForms.jetValue ∘L u i) (hA.mono fun i hi => ?_) h1 fun m n => ?_
  · have h3 : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (k + j)))).det = 1 :=
      LinearMap.det_id
    rw [h3, abs_one] at h2
    exact h2
  · obtain ⟨h2, h3, ⟨C, hC⟩, h4⟩ := hi
    exact ⟨h2.orthonormal h3 hC, fun w => h2.jetValue_mem_span h3 hC (h4 _)⟩
  · simpa [PiLp.single_apply] using h1 m n

end LongNeck

end FurtherProofs.InstantonKnot
