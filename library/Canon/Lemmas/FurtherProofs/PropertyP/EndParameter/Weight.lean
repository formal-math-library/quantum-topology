/-
The deformation operator with an exponential weight.
-/
import Canon.Lemmas.InstantonFloer.Closed.HolonomyFrameBounds.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.WeightedOperator

/-!
# The deformation operator with an exponential weight

Conjugation of the deformation operator of a connection with the function `exp (-(δ τ))` adds a part
of order zero.

## Main definition

* `FurtherProofs.PropertyP.weightedDeformation`: the deformation operator with the weight.

## Main results

* `FurtherProofs.PropertyP.selfDualForm_selfDualCurvature_add`: the self-dual curvature of a sum.
* `FurtherProofs.PropertyP.sliceMap_zero_eq`: the equation without perturbation.
-/

open Set MeasureTheory Manifold Filter
open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {τ : M → ℝ} {δ : ℝ} {A : Fin 4 → M → ℍ[ℝ]}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The deformation operator preserves twisted forms with imaginary values. -/
theorem isCarried_deformationAt (ht : IsTwist e q) (hA : IsConnection I q A) {w : M → FormSpace}
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (hwc : IsCarried (twistForm q) imaginaryForms w) :
    IsCarried (twistForm q) imaginaryForms (deformationAt he A w) := by
  have hs := ht.isTwistedSymbol_deformationSymbol
  have hp := ht.isTwistedField_deformationPotential (he := he) hA
  refine ⟨fun x => Submodule.add_mem _ (Submodule.sum_mem _ fun k _ =>
    deformationSymbol_mem_imaginaryForms k fun i => ?_) (hp.mem x _ (hwc.mem x)), fun g x => ?_⟩
  · have h1 := frameDeriv_clm_apply e k ((innerSL ℝ (1 : ℍ[ℝ])) ∘L
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i) (hw.mdifferentiableAt (x := x) (by simp))
    have h2 : (fun y => (innerSL ℝ (1 : ℍ[ℝ]) ∘L PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i)
        (w y)) = fun _ => (0 : ℝ) := funext fun y => by
      simpa [Quaternion.inner_def] using hwc.mem y i
    rw [h2, frameDeriv_fun_const] at h1
    simpa [Quaternion.inner_def] using h1.symm
  · have h1 : ∀ k, frameDeriv e k w (g • x) = twistForm q g (frameDeriv e k w x) := fun k => by
      have h1 := (ht.isFrameIdentification g).frameDeriv_comp (x := x) (mem_univ x) k (f := w)
        (hw.mdifferentiableAt (by simp))
      have h2 : w ∘ (ht.homeomorph g).toOpenPartialHomeomorph = fun y => twistForm q g (w y) :=
        funext (hwc.smul g)
      rw [h2, frameDeriv_clm_apply e k _ (hw.mdifferentiableAt (by simp))] at h1
      exact h1.symm
    simp only [deformationAt, h1, hs.map_map, hwc.smul, hp.smul, map_add, map_sum]

omit [Group G] in
/-- The projection to the self-dual part is compatible with the action. -/
theorem selfDualPart_twistForm (q : G → ℍ[ℝ]) (g : G) (v : FormSpace) :
    selfDualPart (twistForm q g v) = twistForm q g (selfDualPart v) := by
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [selfDualPart_apply_zero]
  · simp [selfDualPart_apply_succ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [Group G] [MulAction G M] in
/-- The deformation operator on combinations of forms. -/
theorem deformationAt_sum_smul {κ : Type*} [Fintype κ] {a : κ → M → FormSpace}
    (ha : ∀ k, ContMDiff I 𝓘(ℝ, FormSpace) ∞ (a k)) (y : κ → ℝ) (x : M) :
    deformationAt he A (∑ k, y k • a k) x = ∑ k, y k • deformationAt he A (a k) x := by
  have h1 (j : Fin 4) : frameDeriv e j (∑ k, y k • a k) x =
      ∑ k, y k • frameDeriv e j (a k) x := by
    have h1 := frameDeriv_sum (e := e) Finset.univ j (f := fun k x => y k • a k x)
      (fun k _ => (y k • ContinuousLinearMap.id ℝ FormSpace).contDiff.comp_contMDiff (ha k)) x
    have h2 : (∑ k, y k • a k) = fun x => ∑ k, y k • a k x := by
      funext x
      simp
    rw [h2, h1]
    exact Finset.sum_congr rfl fun k _ => frameDeriv_clm_apply e j
      (y k • ContinuousLinearMap.id ℝ _) ((ha k).mdifferentiableAt (by simp))
  simp only [deformationAt, h1, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, smul_add,
    Finset.sum_add_distrib, Finset.smul_sum]
  rw [Finset.sum_comm]

/-- **The self-dual curvature of a sum.** -/
theorem selfDualForm_selfDualCurvature_add
    (hA : IsConnection I q A) {w : M → FormSpace} (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (x : M) :
    selfDualForm (selfDualCurvature he (A + components w)) x =
      selfDualForm (selfDualCurvature he A) x +
        selfDualPart (deformationAt he A w x + (1 / 2 : ℝ) • formBracket (w x) (w x)) := by
  have h1 := congrArg selfDualPart
    (sliceEquation_eq (he := he) (P := (0 : Perturbation (I := I) e q)) hA hw x)
  have h2 (v : M → FormSpace) :
      selfDualPart (sliceEquation he (0 : Perturbation (I := I) e q) A v x) =
        selfDualForm (selfDualCurvature he (A + components v)) x := by
    ext i : 1
    refine Fin.cases rfl (fun i => ?_) i
    exact add_zero _
  have h3 : A + components (0 : M → FormSpace) = A := add_zero A
  have h4 : variation (0 : Perturbation (I := I) e q) A w x = 0 := by
    ext i : 1
    exact Fin.cases rfl (fun i => sub_zero _) i
  rw [h2, map_add, h2, h3, h4, add_zero] at h1
  exact h1

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]

/-- The deformation operator with the weight `exp (δ τ)`: the conjugate of the deformation operator
with this function. -/
def weightedDeformation (ht : IsTwist e q) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (δ : ℝ) :
    TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  deformationOperator ht hA hm +
    weightTerm ht he hτ hτG (-δ) ∘L twistedValue (twistForm q) imaginaryForms he

/-- **The equation without perturbation** on forms of class `L²_1`. -/
theorem sliceMap_zero_eq (ht : IsTwist e q) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) {C : ℝ≥0} (hC : IsEmbedded he q C)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (J : TwistedJets (twistForm q) imaginaryForms he) :
    sliceMap 0 ht hA hm hC hd J =
      deformationOperator ht hA hm J + (1 / 2 : ℝ) • bracketMap hC ht J J := by
  have h1 : perturbationMap 0 hA hC ht hd = fun _ => 0 := by
    refine hd.equalizer (continuous_iff_continuousAt.2 fun J =>
      (hasFDerivAt_perturbationMap hA hC ht hd J).continuousAt) continuous_const
      (funext fun w => Subtype.ext (Lp.ext ?_))
    filter_upwards [coeFn_perturbationMap (P := 0) hA hC ht hd (isSmoothJet_smoothJet w),
      Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x h1 h2
    refine h1.trans (Eq.trans ?_ h2.symm)
    ext i : 1
    exact Fin.cases rfl (fun i => sub_zero _) i
  rw [sliceMap, h1, add_zero]

end FurtherProofs.PropertyP
