/-
Coordinates of variations in the orthonormal basis of the tangent space.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FrameChange

/-!
# Coordinates in the frame at a regular solution

At a regular connection the linearised equation, together with the coordinates in the orthonormal
basis of the tangent space, is invertible.  Conversely, a connection is regular of dimension `k` if
the linearised equation becomes invertible with `k` further conditions.

## Main definitions

* `FurtherProofs.InstantonKnot.Perturbation.frameCoordinates P k A`: the coordinates.
* `FurtherProofs.InstantonKnot.Perturbation.frameJet P k A`: the variation with given coordinates.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.IsRegularPoint.isInvertible_fieldOperator_prod`,
  `FurtherProofs.InstantonKnot.Perturbation.isRegularPoint_of_isInvertible_prod`: regular points.
-/

open scoped Manifold ContDiff NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Function Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- An operator which becomes invertible with finitely many conditions is a Fredholm operator. -/
theorem isFredholm_of_isInvertible_prod {X Y Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] {D : X →L[ℝ] Y} {φ : X →L[ℝ] Θ} (h : (D.prod φ).IsInvertible) :
    D.IsFredholm ∧ D.toLinearMap.index = finrank ℝ Θ ∧ Surjective D := by
  obtain ⟨e, he⟩ := h
  have h1 (x : X) : e x = (D x, φ x) := DFunLike.congr_fun he x
  have h2 (y : Y) (w : Θ) : D (e.symm (y, w)) = y ∧ φ (e.symm (y, w)) = w :=
    Prod.ext_iff.1 ((h1 _).symm.trans (e.apply_symm_apply _))
  have hs : Surjective D := fun y => ⟨_, (h2 y 0).1⟩
  have hker : D.toLinearMap.ker = (e.symm.toLinearMap ∘ₗ LinearMap.inr ℝ Y Θ).range := by
    refine Submodule.ext fun x => ⟨fun hx => ⟨φ x, ?_⟩, ?_⟩
    · have h3 : ((0 : Y), φ x) = e x := by rw [h1, show D x = 0 from hx]
      exact (congrArg e.symm h3).trans (e.symm_apply_apply x)
    · rintro ⟨w, rfl⟩
      exact (h2 0 w).1
  have hinj : Injective (e.symm.toLinearMap ∘ₗ LinearMap.inr ℝ Y Θ) :=
    e.symm.injective.comp fun w w' h => congrArg Prod.snd h
  refine ⟨.of_isQuasiInverse (v := (e.symm : Y × Θ →L[ℝ] X) ∘L .inl ℝ Y Θ) ⟨?_, ?_⟩, ?_, hs⟩
  · refine LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_
    have h3 : ((e.symm : Y × Θ →L[ℝ] X) ∘L .inl ℝ Y Θ).toLinearMap ∘ₗ D.toLinearMap - .id =
        -((e.symm.toLinearMap ∘ₗ LinearMap.inr ℝ Y Θ) ∘ₗ φ.toLinearMap) := by
      refine LinearMap.ext fun x => ?_
      have h4 : x = e.symm (D x, φ x) := by rw [← h1, e.symm_apply_apply]
      have h5 : e.symm (D x, 0) - e.symm (D x, φ x) = -e.symm (0, φ x) := by
        rw [← map_sub, ← map_neg]
        simp
      exact (congrArg (e.symm (D x, 0) - ·) h4).trans h5
    rw [h3]
    exact (LinearMap.HasFiniteRange.of_finite_dom.comp_right _).neg
  · refine LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_
    have h3 : D.toLinearMap ∘ₗ ((e.symm : Y × Θ →L[ℝ] X) ∘L .inl ℝ Y Θ).toLinearMap - .id = 0 :=
      LinearMap.ext fun y => sub_eq_zero.2 (h2 y 0).1
    rw [h3]
    exact .zero
  · rw [LinearMap.index_of_surjective hs, hker, LinearMap.finrank_range_of_inj hinj]

namespace Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  {A : M → FormSpace} {k : ℕ} {C : ℝ≥0}

/-- The linearised equation at `A`, with gauge fixing. -/
def linearEquation (P : Perturbation F) (A : M → FormSpace) :
    F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume :=
  P.problem.fieldOperator ((), A)

theorem linearEquation_apply {L : Unit × F.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 T.volume × Unit} (hL : P.problem.IsLinearization ((), A) L)
    (hA : F.theory.IsField A) (v : F.imaginaryForms.jets) :
    P.linearEquation A v = (L ((), v)).1 :=
  DFunLike.congr_fun (hL.fieldOperator_eq hA) v

/-- The coordinates of variations in the orthonormal basis of the tangent space at `A`. -/
def frameCoordinates (P : Perturbation F) (k : ℕ) (A : M → FormSpace) :
    F.imaginaryForms.jets →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  innerCoordinates (P.frameValue k A) ∘L F.imaginaryForms.jetValue

/-- The tangent vector at `A` with given coordinates. -/
def frameJet (P : Perturbation F) (k : ℕ) (A : M → FormSpace) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] F.imaginaryForms.jets :=
  ∑ i, (EuclideanSpace.proj i).smulRight
    (F.imaginaryForms.smoothJet (P.problem.frameAt ((), A) k i).2)

theorem frameJet_apply (w : EuclideanSpace ℝ (Fin k)) : P.frameJet k A w =
    ∑ i, w i • F.imaginaryForms.smoothJet (P.problem.frameAt ((), A) k i).2 := by
  simp [frameJet]

theorem frameJet_single (i : Fin k) : P.frameJet k A (EuclideanSpace.single i 1) =
    F.imaginaryForms.smoothJet (P.problem.frameAt ((), A) k i).2 := by
  simp [frameJet_apply]

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **A connection is regular** if the linearised equation is invertible with further
conditions. -/
theorem isRegularPoint_of_isInvertible_prod (hA : F.theory.IsField A)
    (hC : F.imaginaryForms.IsEmbedded C) {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] {φ : F.imaginaryForms.jets →L[ℝ] Θ}
    (h : ((P.linearEquation A).prod φ).IsInvertible) :
    P.IsRegularPoint (finrank ℝ Θ) A := by
  obtain ⟨h1, h2, h3⟩ := isFredholm_of_isInvertible_prod h
  obtain ⟨L, hL⟩ : ∃ L : Unit × F.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × Unit, P.problem.IsLinearization ((), A) L :=
    Family.exists_isLinearization
      (F.theory.isCondition_of_contDiff (contDiff_const (c := ()))) hA hC
  have h4 : L = ((ContinuousLinearEquiv.prodUnique ℝ (Lp (ImaginaryForm 4) 2 T.volume) Unit).symm :
      _ →L[ℝ] _ × Unit) ∘L P.linearEquation A ∘L
        (ContinuousLinearEquiv.uniqueProd ℝ F.imaginaryForms.jets Unit : _ →L[ℝ] _) :=
    ContinuousLinearMap.ext fun v => Prod.ext (linearEquation_apply hL hA v.2).symm rfl
  obtain ⟨h5, h6⟩ := FloerAnalysis.isFredholm_equiv_comp h1
    (ContinuousLinearEquiv.uniqueProd ℝ F.imaginaryForms.jets Unit)
    (ContinuousLinearEquiv.prodUnique ℝ (Lp (ImaginaryForm 4) 2 T.volume) Unit).symm
  rw [← h4] at h5 h6
  exact ⟨L, hL, h5, h6.trans h2, fun y => (h3 y.1).imp' (Prod.mk ()) fun v hv =>
    Prod.ext ((linearEquation_apply hL hA v).symm.trans hv) rfl⟩

variable (h : P.IsRegularPoint k A) (hA : F.theory.IsField A) (hC : F.imaginaryForms.IsEmbedded C)
include h hA hC

/-- The linearised equation with the coordinates is invertible. -/
theorem IsRegularPoint.isInvertible_fieldOperator_prod :
    ((P.linearEquation A).prod (P.frameCoordinates k A)).IsInvertible := by
  have h1 := h.isInvertible hA hC
  obtain ⟨L, hL, -⟩ := h
  have h2 : (P.linearEquation A).prod (P.frameCoordinates k A) =
      ((ContinuousLinearEquiv.refl ℝ (Lp (ImaginaryForm 4) 2 T.volume)).prodCongr
        (ContinuousLinearEquiv.uniqueProd ℝ (EuclideanSpace ℝ (Fin k)) Unit) : _ →L[ℝ] _) ∘L
        P.problem.framedLinearization ((), A) k ∘L
          ((ContinuousLinearEquiv.uniqueProd ℝ F.imaginaryForms.jets Unit).symm : _ →L[ℝ] _) := by
    refine ContinuousLinearMap.ext fun v => ?_
    refine Eq.trans ?_ (congrArg (((ContinuousLinearEquiv.refl ℝ _).prodCongr
      (ContinuousLinearEquiv.uniqueProd ℝ (EuclideanSpace ℝ (Fin k)) Unit)))
        (framedLinearization_apply ((), v)).symm)
    rw [hL.linearization_eq]
    exact Prod.ext (linearEquation_apply hL hA v) (innerCoordinates_apply _ _)
  rw [h2]
  exact .comp ⟨_, rfl⟩ (h1.comp ⟨_, rfl⟩)

/-- The coordinates of the tangent vectors. -/
theorem IsRegularPoint.frameCoordinates_frameJet (w : EuclideanSpace ℝ (Fin k)) :
    P.frameCoordinates k A (P.frameJet k A w) = w := by
  refine (innerCoordinates_apply _ _).trans (PiLp.ext fun i => ?_)
  rw [frameJet_apply, map_sum]
  simp only [map_smul]
  exact (h.orthonormal hA hC).inner_right_fintype w i

/-- The tangent vectors. -/
theorem IsRegularPoint.inverse_apply (w : EuclideanSpace ℝ (Fin k)) :
    ((P.linearEquation A).prod (P.frameCoordinates k A)).inverse (0, w) =
      P.frameJet k A w := by
  have h1 := h.isInvertible_fieldOperator_prod hA hC
  have h2 := h.frameCoordinates_frameJet hA hC w
  have h3 := h.isFrameAt hA hC
  have h4 : P.linearEquation A (P.frameJet k A w) = 0 := by
    rw [frameJet_apply, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h5 : P.problem.frameAt ((), A) k i ∈
        Submodule.span ℝ (range (P.problem.frameAt ((), A) k)) :=
      Submodule.subset_span (mem_range_self i)
    rw [h3.span_eq] at h5
    have h6 : P.problem.linearization ((), A) ((P.problem.frameAt ((), A) k i).1,
      F.imaginaryForms.smoothJet (P.problem.frameAt ((), A) k i).2) = 0 := h5
    obtain ⟨L, hL, -⟩ := h
    rw [hL.linearization_eq] at h6
    rw [map_smul, linearEquation_apply hL hA]
    exact (congrArg (w i • ·) (congrArg Prod.fst h6)).trans (smul_zero _)
  have h5 : (P.linearEquation A).prod (P.frameCoordinates k A) (P.frameJet k A w) = (0, w) :=
    Prod.ext h4 h2
  rw [← h5, h1.inverse_apply_self]

/-- The values of the solutions of the linearised equation are spanned by those of the basis. -/
theorem IsRegularPoint.jetValue_mem_span {v : F.imaginaryForms.jets}
    (hv : P.linearEquation A v = 0) :
    F.imaginaryForms.jetValue v ∈ Submodule.span ℝ (range (P.frameValue k A)) := by
  rw [h.span_frameValue hA hC]
  obtain ⟨L, hL, -⟩ := h
  rw [hL.linearization_eq]
  exact ⟨((), v), Prod.ext ((linearEquation_apply hL hA v).symm.trans hv) rfl, rfl⟩

end Perturbation

end FurtherProofs.InstantonKnot
