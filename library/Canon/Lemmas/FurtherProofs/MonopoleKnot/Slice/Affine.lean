/-
The extended Hessians of a constant perturbation are affine in the pair.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ExactPerturbation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Flow
import Canon.Lemmas.SeibergWitten.VortexLine.Massive

/-!
# The dependence on the pair

For a constant perturbation the extended Hessian at a pair is a system of Dirac type whose term of
order zero is affine in the pair.  So on a segment of pairs its bounded part is affine.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.coeFn_zeroPart_sub`
* `FurtherProofs.MonopoleKnot.SliceDatum.zeroPart_lineMap`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer AffineMap Module
open FarTopology.InstantonClosed
open SeibergWitten (direction contMDiff_direction)
open SeibergWitten.VortexLine (sliceTerm_eq_add)

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Parts

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {σ : Fin 3 → F →L[ℝ] F}

/-- The bounded parts of two systems with the same symbol differ by a multiplication. -/
theorem IsZeroPart.coeFn_sub {Z Z' : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)}
    {D D' : End ℝ (FrameFields he F)} (hZ : IsZeroPart σ Z D) (hZ' : IsZeroPart σ Z' D')
    {X X' : M → F →L[ℝ] F} (hX : Continuous X) (hX' : Continuous X')
    (hD : ∀ v, ⇑(D v) = systemApply σ X e ⇑v) (hD' : ∀ v, ⇑(D' v) = systemApply σ X' e ⇑v)
    (f : Lp F 2 (frameVolume e)) :
    ⇑((Z - Z') f) =ᵐ[frameVolume e] fun p => (X p - X' p) (f p) := by
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := SeibergWitten.secondCountableTopology_of_compact he
  let B : C(M, F →L[ℝ] F) := ⟨fun p => X p - X' p, hX.sub hX'⟩
  have h : ⇑(Z - Z') = fieldOp (frameVolume e) B :=
    (denseRange_toLpIsometry (he := he)).equalizer (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _) <| funext fun v => by
    have h1 := hZ v
    have h2 := hZ' v
    rw [perturbed_apply, jetValue_smoothJet] at h1 h2
    have h3 : Z v.toLp - Z' v.toLp = (D v).toLp - (D' v).toLp := by
      rw [← h1, ← h2]
      abel
    refine h3.trans (Lp.ext ?_)
    filter_upwards [Lp.coeFn_sub (D v).toLp (D' v).toLp, coeFn_toLp (D v), coeFn_toLp (D' v),
      coeFn_fieldOp (frameVolume e) B v.toLp, coeFn_toLp v] with p a1 a2 a3 a4 a5
    refine a1.trans (Eq.trans ?_ a4.symm)
    rw [Pi.sub_apply, a2, a3, a5, hD, hD']
    simp [B, systemApply]
  rw [h]
  exact coeFn_fieldOp (frameVolume e) B f

end Parts

section Hessian

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x : MonopoleFloer.Field Y}

/-- A constant perturbation does not enter the extended Hessian. -/
theorem coe_sliceOperator_of_eq_const {c : MonopoleFloer.Field Y} (hc : q = fun _ => c)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : IsSmoothMap q)
    (hx : IsSmoothField x) (v : FrameFields he SpinorPair) :
    ⇑(sliceOperator hn hq hx v) = systemApply sliceSymbol (sliceTerm u x he) e ⇑v := by
  subst hc
  have h : ⇑(perturbationOperator (he := he) hq hx v) = 0 := by
    show extendedSection (0, fieldDerivative (fun _ => c) ![(extendedSection.symm ⇑v).2] x) = 0
    rw [fieldDerivative_const_succ]
    exact map_zero _
  rw [sliceOperator_eq_add, LinearMap.add_apply, FrameFields.coe_add, h, add_zero,
    coe_sliceOperator_zero hn hx]

/-- The term of order zero is affine in the pair. -/
theorem sliceTerm_lineMap_sub (y : MonopoleFloer.Field Y) (t : ℝ) (p : Y) :
    sliceTerm u (lineMap x y t) he p - sliceTerm u x he p =
      t • (sliceTerm u y he p - sliceTerm u x he p) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : (lineMap x y t).1 p = x.1 p + t • (y.1 p - x.1 p) := by
    rw [lineMap_apply_module', add_comm]
    rfl
  have h2 : (lineMap x y t).2 p = x.2 p + t • (y.2 p - x.2 p) := by
    rw [lineMap_apply_module', add_comm]
    rfl
  show sliceTerm u (lineMap x y t) he p v - sliceTerm u x he p v =
    t • (sliceTerm u y he p v - sliceTerm u x he p v)
  rw [sliceTerm_eq_add v p, sliceTerm_eq_add v p (x := x), sliceTerm_eq_add v p (x := y), h1, h2,
    add_mul, smul_mul_assoc, sub_mul, map_add, map_smul, map_sub]
  have h3 : SeibergWitten.imQ (y.1 p - x.1 p) =
      SeibergWitten.imQ (y.1 p) - SeibergWitten.imQ (x.1 p) := map_sub SeibergWitten.imQCLM _ _
  refine (WithLp.ofLp_injective 2) (Prod.ext (by simp) ?_)
  simp [SeibergWitten.imQ_add, SeibergWitten.imQ_smul, h3, add_mul, sub_mul]
  module

end Hessian

namespace SliceDatum

variable {D : SliceDatum} {c x y : MonopoleFloer.Field D.Slice}

/-- The bounded parts of the extended Hessians at two pairs differ by a multiplication. -/
theorem coeFn_zeroPart_sub (hc : D.perturbation = fun _ => c) (hx : IsSmoothField x)
    (hy : IsSmoothField y) (f : Lp SpinorPair 2 (frameVolume D.frame)) :
    ⇑((D.zeroPart x - D.zeroPart y) f) =ᵐ[frameVolume D.frame] fun p =>
      (sliceTerm D.field x D.isLocalFrameOn p - sliceTerm D.field y D.isLocalFrameOn p) (f p) :=
  (isZeroPart_zeroPart hx).coeFn_sub (isZeroPart_zeroPart hy)
    (contMDiff_sliceTerm D.contMDiff_field D.field_ne_zero hx).continuous
      (contMDiff_sliceTerm D.contMDiff_field D.field_ne_zero hy).continuous
        (coe_sliceOperator_of_eq_const hc _ _ hx) (coe_sliceOperator_of_eq_const hc _ _ hy) f

/-- **The bounded part is affine in the pair.** -/
theorem zeroPart_lineMap (hc : D.perturbation = fun _ => c) (hx : IsSmoothField x)
    (hy : IsSmoothField y) {t : ℝ} (ht : IsSmoothField (lineMap x y t)) :
    D.zeroPart (lineMap x y t) = lineMap (D.zeroPart x) (D.zeroPart y) t := by
  have h : D.zeroPart (lineMap x y t) - D.zeroPart x = t • (D.zeroPart y - D.zeroPart x) := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    rw [_root_.smul_apply]
    filter_upwards [coeFn_zeroPart_sub hc ht hx f, coeFn_zeroPart_sub hc hy hx f,
      Lp.coeFn_smul t ((D.zeroPart y - D.zeroPart x) f)] with p h1 h2 h3
    rw [h1, h3, Pi.smul_apply, h2, sliceTerm_lineMap_sub, _root_.smul_apply]
  exact (eq_add_of_sub_eq h).trans (lineMap_apply_module' _ _ _).symm

end SliceDatum

end FurtherProofs.MonopoleKnot
