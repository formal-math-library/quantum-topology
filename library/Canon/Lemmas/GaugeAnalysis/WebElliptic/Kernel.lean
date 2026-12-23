/-
Finite dimensionality of the kernel of the extended Hessian on a closed bifold without singular
set.
-/
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.Manifold.EllipticGlobal.Adapted
import Canon.Lemmas.Manifold.EllipticGlobal.ClosedRange
import Canon.Lemmas.GaugeAnalysis.WebElliptic.FreeOperator

/-!
# The kernel of the extended Hessian

On a closed oriented bifold without singular set the extended Hessian of a connection has finite
dimensional kernel among the smooth pairs of forms, also after adding an operator that is bounded
in the norm of order zero, as the linearised holonomy perturbations are.

## Main results

* `GaugeAnalysis.exists_atlas_freeOperator`: an atlas adapted to the operator.
* `GaugeAnalysis.finiteDimensional_ker_freeOperator_add`: the kernel of a bounded perturbation.
* `GaugeAnalysis.finiteDimensional_ker_freeHessian`: the kernel of the unperturbed operator.
* `GaugeAnalysis.extendedHessian_eq_freePart_add`: the extended Hessian is the unperturbed one plus
  the linearised perturbation.
-/

open Filter Set InstantonWeb GaugeAnalysis.Marking Manifold
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

section Bounded

variable {n m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (Bundle.TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] {T : EllipticPatch.Atlas n M}
  {D K : contMDiffSections (𝓡 n) ℝ F V →ₗ[ℝ] contMDiffSections (𝓡 n) ℝ F V}

/-- An elliptic operator plus an operator bounded in the size of order zero has finite dimensional
kernel. -/
theorem finiteDimensional_ker_add_of_isAdapted (hT : T.IsAdapted (m + 1) D) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hK : ∀ s, T.size 0 (K s) ≤ C * T.size 0 s) :
    FiniteDimensional ℝ (LinearMap.ker (D + K)) := by
  obtain ⟨C₁, C₀, h1, h2, h3, h4⟩ := hT.seminorm_data
  have hK' := fun s => EllipticPatch.Atlas.sizeSeminorm_le (𝕜 := ℝ) hT.fits hT.fits' hC (hK s)
  set p := EllipticPatch.Atlas.sizeSeminorm ℝ hT.fits ((m + 1 : ℕ) : ℤ)
  set q := EllipticPatch.Atlas.sizeSeminorm ℝ hT.fits 0
  set r := EllipticPatch.Atlas.sizeSeminorm ℝ hT.fits' 0
  refine EllipticFredholm.finiteDimensional_ker_of_seminorm (p := p) (q := q) (r := r)
    (C₁ := C₁ + C.toReal) (C₂ := 1) (C := |C₀| * (1 + C.toReal))
    (fun s => ?_) h2 (fun s => ?_) h4 fun s _ hs => ?_
  · rw [LinearMap.add_apply, add_mul]
    exact (map_add_le_add r _ _).trans (add_le_add (h1 s) ((hK' s).trans
      (mul_le_mul_of_nonneg_left (by simpa using h2 s) ENNReal.toReal_nonneg)))
  · have e : r (D s) ≤ r ((D + K) s) + C.toReal * q s := by
      refine le_trans ?_ (add_le_add le_rfl (hK' s))
      simpa [LinearMap.add_apply] using map_sub_le_add r ((D + K) s) (K s)
    have hr := apply_nonneg r ((D + K) s)
    have hq := apply_nonneg q s
    have hc := ENNReal.toReal_nonneg (a := C)
    refine (h3 s).trans ((mul_le_mul_of_nonneg_right (le_abs_self C₀)
      (add_nonneg (apply_nonneg r _) hq)).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    nlinarith
  · exact EllipticPatch.Atlas.eq_zero_of_size hT.fits
      ((ENNReal.toReal_eq_zero_iff _).1 hs |>.resolve_right
        (EllipticPatch.Atlas.size_ne_top hT.fits _ s))

end Bounded

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M] [IsManifold (𝓡 3) ∞ M]
  [CompactSpace M] [T2Space M] {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A}
  {B : FrameOneForm A}

/-- There is an atlas adapted to the unperturbed extended Hessian. -/
theorem exists_atlas_freeOperator (g : BifoldMetric A) (hA : A.IsOriented)
    (hB : P.IsConnection B) :
    ∃ T : EllipticPatch.Atlas 3 M, T.IsAdapted 1 (freeOperator g hA hB) := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨G⟩ := FloerAnalysis.exists_riemannianMetric (M := M) (E := Coord 3)
  obtain ⟨T, hT, -⟩ := EllipticPatch.exists_atlas_isAdapted G le_rfl
    (isEllipticOperator_freeOperator g hA hB) (isEllipticOperator_freeOperator g hA hB)
  exact ⟨T, hT⟩

/-- A perturbation bounded in the size of order zero keeps the kernel finite dimensional. -/
theorem finiteDimensional_ker_freeOperator_add (g : BifoldMetric A) (hA : A.IsOriented)
    (hB : P.IsConnection B) {T : EllipticPatch.Atlas 3 M}
    (hT : T.IsAdapted 1 (freeOperator g hA hB)) {K : PairSections P →ₗ[ℝ] PairSections P}
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hK : ∀ s, T.size 0 (K s) ≤ C * T.size 0 s) :
    FiniteDimensional ℝ (LinearMap.ker (freeOperator g hA hB + K)) :=
  finiteDimensional_ker_add_of_isAdapted (m := 0) hT hC hK

set_option synthInstance.maxHeartbeats 200000 in
/-- The unperturbed extended Hessian has finite dimensional kernel on pairs of forms. -/
theorem finiteDimensional_ker_freeHessian (g : BifoldMetric A) (hA : A.IsOriented)
    (hB : P.IsConnection B) :
    FiniteDimensional ℝ (LinearMap.ker (freeHessian g hA hB)) := by
  obtain ⟨T, hT⟩ := exists_atlas_freeOperator g hA hB
  have := EllipticPatch.Atlas.IsAdapted.finiteDimensional_ker (m := 0) hT
  refine Module.Finite.of_injective
    (((pairSectionsEquiv P).symm.toLinearMap.comp
      (LinearMap.ker (freeHessian g hA hB)).subtype).codRestrict
      (LinearMap.ker (freeOperator g hA hB)) fun u => ?_) fun u v h => ?_
  · rw [LinearMap.mem_ker]
    simp [freeOperator, LinearMap.mem_ker.1 u.2]
  · exact Subtype.ext ((pairSectionsEquiv P).symm.injective (congrArg Subtype.val h))

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- In the domain of a chart the extended Hessian is the unperturbed one plus the linearised
perturbation. -/
theorem extendedHessian_eq_freePart_add {U w : Set M} (g : BifoldMetric A)
    (π : Perturbation A U w) (L : SpinLift P (U \ ((∅ : Set M) ∪ w))) (B : FrameOneForm A)
    (u : FramePair A) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    (extendedHessian g π L B u).1 i x = (freePart g B u).1 i x ∧
      (extendedHessian g π L B u).2 i x =
        (freePart g B u).2 i x + π.gradientDeriv g L B u.2 i x := by
  simp only [extendedHessian, freePart, indicator_of_mem hx, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply]
  refine ⟨trivial, ?_⟩
  abel

end GaugeAnalysis

end
