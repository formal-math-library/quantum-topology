/-
The perturbed equation of anti-self-duality in a slice, on forms of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Bracket
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Deformation
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.PerturbationMap
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Calculus

/-!
# The equation on forms of class `L²_1`

Near a smooth connection `A` the perturbed equation of anti-self-duality with gauge fixing is the
deformation operator plus half of the bracket of the form with itself plus the variation of the
perturbation.  The three parts are defined on twisted forms of class `L²_1` with values in `L²`, and
the sum is differentiable with a Lipschitz derivative.

## Main definitions

* `FurtherProofs.PropertyP.sliceEquation he P A w`: the equation for the smooth form `w`.
* `FurtherProofs.PropertyP.sliceMap`: the equation on forms of class `L²_1`, without the constant
  term.
* `FurtherProofs.PropertyP.sliceDeriv`: its derivative.

## Main results

* `FurtherProofs.PropertyP.coeFn_sliceMap`: the values at smooth forms.
* `FurtherProofs.PropertyP.hasFDerivAt_sliceMap`: the derivative.
* `FurtherProofs.PropertyP.norm_sliceDeriv_sub_le`: its Lipschitz constant.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The derivative of a map with a linear and a quadratic part. -/
private theorem hasFDerivAt_add_bilinear {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) {R : X → Y}
    {R' : X →L[ℝ] Y} {x : X} (hR : HasFDerivAt R R' x) :
    HasFDerivAt (fun x => D x + (1 / 2 : ℝ) • B x x + R x)
      (D + (1 / 2 : ℝ) • (B x + B.flip x) + R') x := by
  have h1 := B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)
  refine ((D.hasFDerivAt.add (h1.const_smul (1 / 2 : ℝ))).add hR).congr_fderiv ?_
  ext v
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

section Equation

variable (he : IsLocalFrameOn I E ∞ e univ) (P : Perturbation (I := I) e q)
  (A : Fin 4 → M → ℍ[ℝ])

/-- The perturbed equation of anti-self-duality for `A + w`, with the divergence of `w` for the
connection `A` as first component. -/
def sliceEquation (w : M → FormSpace) (x : M) : FormSpace :=
  WithLp.toLp 2 (Fin.cons (covDivergence he A (components w) x) fun i =>
    selfDualCurvature he (A + components w) i x + P.toFun (A + components w) i x)

variable {he P A} {w : M → FormSpace}

/-- **The parts of the equation.** -/
theorem sliceEquation_eq (hA : IsConnection I q A) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (x : M) :
    sliceEquation he P A w x = sliceEquation he P A 0 x +
      (∑ k, deformationSymbol k (frameDeriv e k w x) + deformationPotential he A x (w x) +
        (1 / 2 : ℝ) • formBracket (w x) (w x) + variation P A w x) := by
  have hw' : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (components w i) x := fun i =>
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contDiff.comp_contMDiff hw).mdifferentiableAt
      (by simp)
  have h1 : ∑ k, deformationSymbol k (frameDeriv e k w x) + deformationPotential he A x (w x) =
      WithLp.toLp 2 fun i => deformation he A (components w) i x := by
    have hd : ∀ k, frameDeriv e k w x =
        WithLp.toLp 2 fun i => frameDeriv e k (components w i) x := fun k => by
      ext i : 1
      exact (frameDeriv_clm_apply e k (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i)
        (hw.mdifferentiableAt (by simp))).symm
    rw [toLp_deformation]
    simp only [hd]
    rfl
  have h0 : A + components (0 : M → FormSpace) = A := add_zero A
  rw [h1]
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · have h2 : covDivergence he A (components (0 : M → FormSpace)) x = 0 := by
      have h3 : ∀ i, components (0 : M → FormSpace) i = fun _ => 0 := fun i => rfl
      simp [covDivergence, h3, frameDeriv_fun_const, Ring.lie_def]
    simp only [sliceEquation, variation, selfDualForm, deformation, PiLp.add_apply,
      PiLp.smul_apply, Fin.cons_zero, h2, formBracket_apply_zero, Ring.lie_def, sub_self,
      Finset.sum_const_zero, smul_zero, add_zero, zero_add]
  · have h2 := selfDualCurvature_add he (fun i => (hA i).1.mdifferentiableAt (by simp)) hw' i
    have h3 : (1 / 2 : ℝ) • formBracket (w x) (w x) i.succ =
        selfDual (fun j k => ⁅components w j x, components w k x⁆) i := by
      rw [formBracket_apply_succ]
      simp only [selfDual, components, Ring.lie_def]
      module
    simp only [sliceEquation, variation, selfDualForm, PiLp.add_apply, PiLp.smul_apply,
      Fin.cons_succ, h0, h2, h3, Pi.sub_apply]
    abel

end Equation

section Map

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {he : IsLocalFrameOn I E ∞ e univ} (P : Perturbation (I := I) e q) {A : Fin 4 → M → ℍ[ℝ]}
  {C : ℝ≥0} (ht : IsTwist e q) (hA : IsConnection I q A)
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- **The equation on forms of class `L²_1`** near the connection `A`, without the constant
term. -/
def sliceMap (J : TwistedJets (twistForm q) imaginaryForms he) :
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  deformationOperator ht hA hm J + (1 / 2 : ℝ) • bracketMap hC ht J J +
    perturbationMap P hA hC ht hd J

/-- The derivative of the equation. -/
def sliceDeriv (J : TwistedJets (twistForm q) imaginaryForms he) :
    TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  deformationOperator ht hA hm + (1 / 2 : ℝ) • (bracketMap hC ht J + (bracketMap hC ht).flip J) +
    perturbationDeriv P hA hC ht hd J

variable {P} {J J' : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace}

/-- **The values at smooth forms.** -/
theorem coeFn_sliceMap (h : IsSmoothJet J w) :
    (sliceMap P ht hA hm hC hd J).1 =ᵐ[frameVolume e] fun x =>
      sliceEquation he P A w x - sliceEquation he P A 0 x := by
  set D := deformationOperator ht hA hm J
  set B := bracketMap hC ht J J
  set R := perturbationMap P hA hC ht hd J
  filter_upwards [Lp.coeFn_add (D.1 + (1 / 2 : ℝ) • B.1) R.1, Lp.coeFn_add D.1 ((1 / 2 : ℝ) • B.1),
    Lp.coeFn_smul (1 / 2 : ℝ) B.1, coeFn_deformationOperator ht hA hm J, coeFn_bracketMap hC ht J J,
    coeFn_perturbationMap hA hC ht hd h, h.ae_eq] with x h1 h2 h3 h4 h5 h6 h7
  refine h1.trans ?_
  rw [Pi.add_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, h6, h7,
    sliceEquation_eq hA h.contMDiff, add_sub_cancel_left]

/-- **The equation is differentiable.** -/
theorem hasFDerivAt_sliceMap (J : TwistedJets (twistForm q) imaginaryForms he) :
    HasFDerivAt (sliceMap P ht hA hm hC hd) (sliceDeriv P ht hA hm hC hd J) J :=
  hasFDerivAt_add_bilinear _ _ (hasFDerivAt_perturbationMap hA hC ht hd J)

variable (P C) in
/-- The Lipschitz constant of the derivative of the equation. -/
def sliceBound : ℝ≥0 := 32 * C ^ 2 + perturbationBound P C

/-- **The derivative is Lipschitz**, with a constant which only depends on the perturbation and the
embedding in `L⁴`. -/
theorem norm_sliceDeriv_sub_le (J J' : TwistedJets (twistForm q) imaginaryForms he) :
    ‖sliceDeriv P ht hA hm hC hd J - sliceDeriv P ht hA hm hC hd J'‖ ≤
      sliceBound P C * ‖J - J'‖ := by
  have h1 : sliceDeriv P ht hA hm hC hd J - sliceDeriv P ht hA hm hC hd J' =
      (1 / 2 : ℝ) • (bracketMap hC ht (J - J') + (bracketMap hC ht).flip (J - J')) +
        (perturbationDeriv P hA hC ht hd J - perturbationDeriv P hA hC ht hd J') := by
    simp only [sliceDeriv, map_sub]
    module
  have h2 : ‖bracketMap hC ht (J - J')‖ ≤ 32 * C ^ 2 * ‖J - J'‖ :=
    ((bracketMap hC ht).le_opNorm _).trans (by gcongr; exact norm_bracketMap_le hC ht)
  have h3 : ‖(bracketMap hC ht).flip (J - J')‖ ≤ 32 * C ^ 2 * ‖J - J'‖ := by
    refine ((bracketMap hC ht).flip.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    gcongr
    exact norm_bracketMap_le hC ht
  rw [h1]
  refine (norm_add_le_of_le (r₁ := 32 * C ^ 2 * ‖J - J'‖) ?_
    (norm_perturbationDeriv_sub_le hA hC ht hd J J')).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_add_le_of_le h2 h3]
  · simp only [sliceBound, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]
    ring

end Map

end FurtherProofs.PropertyP
