/-
The linearised equations at a trajectory on which an equivariant function vanishes at time zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FurtherParameter
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Condition
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.GaugedEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.SliceDerivative

/-!
# Zeros of equivariant functions: the linearised equations

Let `f` and `g` be functions of the pairs on a slice which gauge transformations multiply by the
same character, and let `f` vanish at time zero of a path.  There the derivative of the condition
`f * conj g` is that of `f`, up to the factor `conj g`.  The problem with the further parameter `r`
has the same linearised equations, and the further condition becomes `|g|² r`.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.linearization_apply_snd`: the derivative of `f * conj g`.
* `FurtherProofs.MonopoleKnot.SliceDatum.isLinearization_cutCondition`: the further parameter.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum}

/-- The slices of a path. -/
theorem slice_pathEquiv (c : ℝ → D.Slice → ℝ) (z : ℝ → MonopoleFloer.Field D.Slice) (t : ℝ) :
    D.neck.slice (D.pathEquiv (c, z)) t = z t :=
  congrFun (congrArg Prod.snd (D.pathEquiv.symm_apply_apply (c, z))) t

variable {χ : (D.Slice → ℂ) → ℂ} {f g : MonopoleFloer.Field D.Slice → ℂ}

/-- Equivariant functions are differentiable along lines of smooth pairs. -/
theorem IsEquivariantFunction.differentiable (hf : D.IsEquivariantFunction χ f)
    {x h : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (hh : IsSmoothField h) :
    Differentiable ℝ fun s : ℝ => f (x + s • h) := by
  have hp : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : (Fin 1 → ℝ) × D.Slice =>
      q.1 0 := (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ).contMDiff.comp contMDiff_fst
  have h1 := hf.contDiff (z := fun a : Fin 1 → ℝ => x + a 0 • h)
    ⟨(hx.1.comp contMDiff_snd).add (hp.smul (hh.1.comp contMDiff_snd)),
      (hx.2.comp contMDiff_snd).add (hp.smul (hh.2.comp contMDiff_snd))⟩
  exact (h1.comp (contDiff_pi.2 fun _ : Fin 1 => contDiff_id)).differentiable (by simp)

/-- The derivative of the second condition in `cutCondition` at a zero of `f`. -/
private theorem hasDerivAt_cutCondition_snd (hf : D.IsEquivariantFunction χ f)
    (hg : D.IsEquivariantFunction χ g) {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsSmoothField (z 0)) (h0 : f (z 0) = 0) {w : ℝ × D.Slice → PairSpace}
    (hw : D.spinc.pairs.IsSmooth w) (l : Unit × ℝ) : HasDerivAt (fun s : ℝ => (cutCondition f g
      (((), 0) + s • l) (D.pathEquiv (0, z) + s • w)).2) (‖g (z 0)‖ ^ 2 * l.2) 0 := by
  obtain ⟨⟨c, κ⟩, rfl⟩ := D.pathEquiv.surjective w
  have hκ := isSmoothField_slice (isSmooth_path.1 hw).2 0
  have h1 := (hasDerivAt_id (0 : ℝ)).mul_const l.2
  have h2 := (hf.differentiable hz hκ 0).hasDerivAt.norm_sq.add
    (h1.mul (hg.differentiable hz hκ 0).hasDerivAt.norm_sq)
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · simp [h0, mul_comm]
  · have h4 : D.neck.slice (D.pathEquiv (0, z) + s • D.pathEquiv (c, κ)) 0 = z 0 + s • κ 0 :=
      (D.neck.slice_add_smul _ _ s 0).trans (congrArg₂ (· + s • ·) (slice_pathEquiv 0 z 0)
        (slice_pathEquiv c κ 0))
    simp [cutCondition, zeroPair, h4]

variable {z : ℝ → MonopoleFloer.Field D.Slice} {L : Unit × D.spinc.pairs.jets →L[ℝ]
  Lp PairSpace 2 D.metric.cylinder.volume × ℂ}
  (hL : ((D.family Unit).problem fun _ v =>
    f (D.neck.slice v 0) * conj (g (D.neck.slice v 0))).IsLinearization ((), D.pathEquiv (0, z)) L)
  (hf : D.IsEquivariantFunction χ f) (hg : D.IsEquivariantFunction χ g)
  (hz : IsSmoothField (z 0)) (h0 : f (z 0) = 0)

include hL hf hg hz h0

/-- **The condition at a zero**: the derivative of `f` times the conjugate of `g`. -/
theorem linearization_apply_snd {J : D.spinc.pairs.jets} {c : ℝ → D.Slice → ℝ}
    {κ : ℝ → MonopoleFloer.Field D.Slice} (hκ : IsSmoothField (κ 0))
    (hJ : D.spinc.pairs.IsJet J.1 (D.pathEquiv (c, κ))) :
    (L ((), J)).2 = deriv (fun s : ℝ => f (z 0 + s • κ 0)) 0 * conj (g (z 0)) := by
  have h1 := (hf.differentiable hz hκ 0).hasDerivAt.mul
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hg.differentiable hz hκ 0).hasDerivAt)
  refine (hL () J _ hJ).2.unique
    ((h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_))
  · simp [h0]
  · refine congrArg (fun x => f x * conj (g x)) ((D.neck.slice_add_smul _ _ s 0).trans ?_)
    exact congrArg₂ (· + s • ·) (slice_pathEquiv 0 z 0) (slice_pathEquiv c κ 0)

/-- **The further parameter at a zero.** -/
theorem isLinearization_cutCondition :
    ((D.family (Unit × ℝ)).problem (cutCondition f g)).IsLinearization
      (((), 0), D.pathEquiv (0, z)) (withParameter L (‖g (z 0)‖ ^ 2)) := by
  intro l J w hJ
  have h1 := (hL l.1 J w hJ).1
  have h2 := (hL l.1 J w hJ).2
  refine ⟨?_, HasDerivAt.prodMk h2 (hasDerivAt_cutCondition_snd hf hg hz h0 hJ.isSmooth l)⟩
  filter_upwards [h1] with x h3 using h3

end FurtherProofs.MonopoleKnot.SliceDatum
