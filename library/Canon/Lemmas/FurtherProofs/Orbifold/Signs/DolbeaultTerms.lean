/-
The limits of the operators `∂̄ + ∂̄*` on smooth pairs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DolbeaultHessians
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DolbeaultParts

/-!
# The limits of the operators `∂̄ + ∂̄*`

The operator `∂̄ + ∂̄*` over a four-orbifold with ends has on a slice of an end the term of order
zero which extends the operator `∂̄ + ∂̄*` of smooth pairs.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.functionPart_coe`: function parts.
* `FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth.dolbeaultPart_apply`: **the operator.**
-/

open scoped Manifold Quaternion BoundedContinuousFunction
open MeasureTheory Module Set UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm imaginaryPair)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

/-- A term of order zero which acts over the cylinder by a field of linear maps does so on smooth
sections. -/
private theorem coe_eq_of_sliceTerm {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X] {n : ℕ} {T : MetricFrame I X n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : MetricBundle T V} {b : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {Q : End ℝ V} (hb : ∀ f : Lp V 2 T.cylinder.volume,
      F.sliceTerm (.const ℝ b) f =ᵐ[T.cylinder.volume] fun p => Q (f p))
    {u u' : SmoothSection F} (hu : ∀ x, u' x = Q (u x)) : b u = u' := by
  let θ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hw (u : SmoothSection F) : F.cylinder.IsSmooth fun p => θ p.1 • u p.2 :=
    MetricBundle.IsSmooth.smul (φ := fun p : ℝ × X => θ p.1)
      (θ.contDiff.contMDiff.comp contMDiff_fst) u.isSmooth.comp_snd
  have hc (u : SmoothSection F) : HasCompactSupport fun p : ℝ × X => θ p.1 • u p.2 :=
    .intro (θ.hasCompactSupport.isCompact.prod isCompact_univ) fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hp ⟨h, mem_univ _⟩, zero_smul]
  have hm (u : SmoothSection F) := (hw u).memLp 2 (hc u)
  have h1 : F.sliceTerm (.const ℝ b) (hm u).toLp = (hm u').toLp := Lp.ext <| by
    filter_upwards [hb (hm u).toLp, (hm u).coeFn_toLp, (hm u').coeFn_toLp] with p h1 h2 h3
    rw [h1, h2, h3, hu, map_smul]
  have h2 := F.coeFn_sliceEquiv_sliceTerm (.const ℝ b) (hm u).toLp
  rw [h1] at h2
  have h3 : ∀ᵐ t : ℝ, ((hw u').path t : Completion (SmoothSection F)) = b ((hw u).path t) := by
    filter_upwards [h2, (hw u).coeFn_sliceEquiv (hm u).coeFn_toLp,
      (hw u').coeFn_sliceEquiv (hm u').coeFn_toLp] with t h4 h5 h6
    rw [← h6, h4, h5]
    rfl
  obtain ⟨t, ht, h4 : _ = _⟩ := (Measure.dense_of_ae h3).inter_open_nonempty (Ioo (-1) 1)
    isOpen_Ioo ⟨0, by simp⟩
  have h5 (u : SmoothSection F) : (hw u).path t = u := DFunLike.ext _ _ fun y => by
    have h6 : θ t = 1 := θ.one_of_mem_closedBall (by simpa [abs_le] using ⟨ht.1.le, ht.2.le⟩)
    exact (congrArg (· • u y) h6).trans (one_smul ℝ _)
  rw [h5, h5] at h4
  exact h4.symm

/-- The function of a pair over the cylinder and over a slice. -/
private theorem imaginaryPair_functionPart (a : ImaginaryForm 4) :
    imaginaryPair (functionPart a) = functionMap (imaginaryPair a) := by
  have h (i : Fin 4) : InstantonKnot.toForm (functionPart a) i =
      (Fin.cons (InstantonKnot.toForm a 0) 0 : Fin 4 → ℍ[ℝ]) i := by
    rw [toForm_functionPart, InstantonKnot.scalarPart_apply]
  exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (h 0) (PiLp.ext fun i => h i.succ)))

namespace SliceDatum

variable {N : SliceDatum I}

/-- **The function part** of a smooth pair. -/
theorem functionPart_coe (u : SmoothSection N.bundle.imaginaryPairs) :
    N.functionPart u = (N.bundle.functionPart u : Completion (SmoothSection _)) := by
  refine coe_eq_of_sliceTerm (Q := functionMap) (fun f => ?_) fun _ => rfl
  let g := (toPairs N.frame).symm f
  have hg : toPairs N.frame g = f := (toPairs N.frame).apply_symm_apply f
  have h1 : toPairs N.frame (N.valueTerm (.const ℝ N.functionPart) g) =
      N.bundle.imaginaryPairs.sliceTerm (.const ℝ N.functionPart) (toPairs N.frame g) :=
    (toPairs N.frame).apply_symm_apply _
  rw [← hg, ← h1]
  filter_upwards [coeFn_toPairs (N.valueTerm (.const ℝ N.functionPart) g),
    N.coeFn_valueTerm_functionPart g, coeFn_toPairs g] with p h2 h3 h4
  exact h2.trans ((congrArg imaginaryPair h3).trans ((imaginaryPair_functionPart _).trans
    (congrArg functionMap h4.symm)))

/-- An operator of the form `D + 2 p (D - C)` and the complex linear part `C` of `D`. -/
private theorem dolbeaultPart_eq {S : Type*} [AddCommGroup S] [Module ℝ S] {J : End ℝ S}
    (hJ : ∀ u, J (J u) = -u) (p D : End ℝ S) (u : S) :
    (1 / 2 : ℝ) • ((D + (2 : ℝ) • p ∘ₗ (D - complexHomotopy J D 1)) u -
      J ((D + (2 : ℝ) • p ∘ₗ (D - complexHomotopy J D 1)) (J u))) = dolbeaultPart J p D u := by
  simp only [dolbeaultPart, complexHomotopy, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, map_sub, map_add, map_smul, hJ, map_neg]
  module

/-- The extension of the operator `D + 2 p (D - C)`. -/
private theorem add_comp_sub_coe {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {J p D H : End ℝ S} {P β γ : Completion S →L[ℝ] Completion S} (hP : ∀ u : S, P u = p u)
    (hβ : ∀ u : S, β u = (D u - H u : S))
    (hγ : ∀ u : S, γ u = ((1 / 2 : ℝ) • (D u - J (D (J u))) - H u : S)) (u : S) :
    (β + (2 : ℝ) • P ∘L (β - γ)) u =
      ((D + (2 : ℝ) • p ∘ₗ (D - complexHomotopy J D 1)) u - H u : S) := by
  have h1 : (β + (2 : ℝ) • P ∘L (β - γ)) u = β u + (2 : ℝ) • P (β u - γ u) := rfl
  rw [h1, hβ, hγ, ← Completion.coe_sub, hP, ← Completion.coe_smul, ← Completion.coe_add]
  refine congrArg _ ?_
  simp only [complexHomotopy, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_sub, map_smul]
  module

/-- **The limit of the operator `∂̄ + ∂̄*`** on smooth pairs. -/
theorem UnitForm.IsSmooth.dolbeaultPart_apply {v : N.UnitForm} (hv : v.IsSmooth) {β : N.ZeroTerm}
    {D : End ℝ (SmoothSection N.bundle.imaginaryPairs)}
    (hβ : ∀ u : SmoothSection N.bundle.imaginaryPairs, β u =
      ((D u - N.bundle.isParallelSymbol_imaginaryPairs.operator u :
        SmoothSection N.bundle.imaginaryPairs) :
          Completion (SmoothSection N.bundle.imaginaryPairs)))
    (u : SmoothSection N.bundle.imaginaryPairs) : v.dolbeaultPart β u =
      ((Orbifold.dolbeaultPart hv.isComplexField.sections.toLinearMap N.bundle.functionPart D u -
          N.bundle.isParallelSymbol_imaginaryPairs.operator u :
        SmoothSection N.bundle.imaginaryPairs) :
          Completion (SmoothSection N.bundle.imaginaryPairs)) :=
  (hv.complexPart_apply (add_comp_sub_coe functionPart_coe hβ (hv.complexPart_apply hβ)) u).trans
    (congrArg (fun w : SmoothSection N.bundle.imaginaryPairs =>
      ((w - N.bundle.isParallelSymbol_imaginaryPairs.operator u :
        SmoothSection N.bundle.imaginaryPairs) :
          Completion (SmoothSection N.bundle.imaginaryPairs)))
      (dolbeaultPart_eq hv.sections_sections _ D u))

end SliceDatum

end FurtherProofs.Orbifold
