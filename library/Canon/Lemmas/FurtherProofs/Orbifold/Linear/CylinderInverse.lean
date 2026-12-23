/-
The linearised equation at a constant connection on a cylinder over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Count.EndsIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.BoundedBelow
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndEquation

/-!
# Constant connections on a cylinder over orbifolds

A non-degenerate critical connection on a closed three-orbifold is a solution on the cylinder which
is constant in time.  The linearised equation there has the form `d/dt + H` everywhere, with the
Hessian `H`.  So it is an isomorphism.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.translated`: the cylinder with translated ends.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.isInvertible_sliceDeriv`: the linearised equation.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

open InstantonKnot (isDiracSymbol_imaginarySymbol)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] (N : SliceDatum J)

/-- The cylinder with its ends, translated by the time `c`. -/
def translated (c : ℝ) : N.bundle.cylinder.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N :=
  N.cylinder.carry (N.bundle.toMetricBundle.isIdentification_translate c) rfl rfl

omit [J.Boundaryless] in
/-- Every compact part of the cylinder is far out on an end of a translate. -/
theorem exists_subset_time {K : Set (ℝ × N.Slice)} (hK : IsCompact K) (R : ℝ) :
    ∃ c, K ⊆ {p | R < (N.translated c).time p} := by
  obtain ⟨m, hm⟩ := (hK.image continuous_fst).bddBelow
  refine ⟨m - |R| - 2, fun p hp => ?_⟩
  have h1 : |R| + 2 ≤ p.1 + -(m - |R| - 2) := by linarith [hm (mem_image_of_mem Prod.fst hp)]
  have h2 : N.cylinder.time (p.1 + -(m - |R| - 2) + -1 + 1, p.2) =
      1 * (p.1 + -(m - |R| - 2) + -1) :=
    N.cylinder.isEndSystem.apply_map (.inr 0) (p.1 + -(m - |R| - 2) + -1, p.2)
      ((MetricFrame.End.mem_source_map _ _).2 (show 0 < 1 * (_ + -1) by linarith [abs_nonneg R]))
  rw [neg_add_cancel_right, one_mul] at h2
  show R < N.cylinder.time (p.1 + -(m - |R| - 2), p.2)
  rw [h2]
  linarith [le_abs_self R]

variable {N}

/-- The perturbation on the ends of a translate. -/
theorem isSliceTermAfter_translated (c R : ℝ) (k : Fin 1 ⊕ Fin 1) :
    ((N.translated c).toEnd k).IsSliceTermAfter N.perturbation.toFun R := by
  intro A _ t y _
  rcases k with k | k
  · exact one_smul ℝ _
  · exact one_smul ℝ _

/-- **The linearised equation at a constant connection** is an isomorphism if the connection on the
slice is non-degenerate. -/
theorem isInvertible_sliceDeriv {b : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : N.bundle.IsConnection b) (hker : ∀ v, N.term.hessian hb v = 0 → v = 0)
    {A : ℝ × N.Slice → FormSpace} (hA : N.bundle.cylinder.IsConnection A)
    (hA' : ∃ K, ∀ p, ‖A p‖ ≤ K) (hAb : ∀ p, A p = liftForm (b p.2)) {C : ℝ≥0}
    (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C) :
    (N.perturbation.sliceDeriv hA hA' hC 0).IsInvertible := by
  obtain ⟨c, hc, hD⟩ := SliceTerm.exists_isSliceOperator_hessian hb hker
  let b' (s : ℝ) (k : Fin 1 ⊕ Fin 1) :
    ((N.translated s).toEnd k).toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
    Sum.rec (fun _ => b) (fun _ => b) k
  have hb' (s : ℝ) (k : Fin 1 ⊕ Fin 1) :
      ((N.translated s).toEnd k).bundle.IsConnection (b' s k) := by
    rcases k with k | k <;> exact hb
  have hD' (s : ℝ) (k : Fin 1 ⊕ Fin 1) : IsSliceOperator
      (((N.translated s).toEnd k).term.hessian (hb' s k))
      (((N.translated s).toEnd k).term.hessian (hb' s k)) c := by
    rcases k with k | k <;> exact hD
  have h1 (s : ℝ) := (N.translated s).isEndSystem.isEndOperator_sliceDeriv
    (Φ := (N.translated s).toEnd) one_pos (isSliceTermAfter_translated s 1) hA hC (hb' s)
    hA' (fun k t y _ => by rcases k with k | k <;> exact hAb _)
  obtain ⟨hm, e⟩ := N.perturbation.exists_sliceDeriv_eq hA hC hA'
  rw [e] at h1 ⊢
  have hF (s : ℝ) (k : Fin 1 ⊕ Fin 1) := ((N.translated s).toEnd k).isSliceBundle_imaginaryForms
  have hF' (s : ℝ) (k : Fin 1 ⊕ Fin 1) := ((N.translated s).toEnd k).isSliceBundle_imaginaryValues
  have h2 := QuaternionBundle.isParallelSymbol_imaginarySymbol.isFredholm_of_isEndOperator
    isDiracSymbol_imaginarySymbol (N.translated 0).isEndSystem (hF 0) (hF' 0)
      ((isLayered_fieldMulL hm _).add ((N.translated 0).isEndSystem.isLayered_valueDeriv
        (Φ := (N.translated 0).toEnd) one_pos (isSliceTermAfter_translated 0 1) hA hC))
      (h1 0) one_pos (hD' 0) hc
  refine MetricBundle.isInvertible_diracOperator h2 hc (fun K u hK hu => ?_) fun K u hK hu => ?_
  · obtain ⟨s, hs⟩ := N.exists_subset_time hu.isCompact 1
    exact (h1 s).mul_norm_jetValue_le (N.translated s).isEndSystem (hF s) one_pos (hD' s) hc.le hK
      hu hs
  · obtain ⟨s, hs⟩ := N.exists_subset_time hu.isCompact 1
    exact (h1 s).mul_norm_jetValue_le_adjoint (N.translated s).isEndSystem (hF s) (hF' s) one_pos
      (hD' s) hc.le hK hu hs QuaternionBundle.isParallelSymbol_imaginarySymbol.inner_diracOperator

end FurtherProofs.Orbifold.SliceDatum
