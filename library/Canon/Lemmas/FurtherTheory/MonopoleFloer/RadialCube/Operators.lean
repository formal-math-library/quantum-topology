/-
The operators along irreducible paths of constant data on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.RadialCube.Extended
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Datum
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.MeanZero

/-!
# The operators along irreducible paths

At constant data with a positive radius the extended Hessian differs from the free operator by a
linear map of the value and one of the mean, as on the boundary of the blow-up.

## Main definition

* `RadialCube.fixingCoeff`: what the radius adds to the linear map of the value.

## Main results

* `RadialCube.haveOperators_radialCube`: the operators.
* `RadialCube.exists_haveOperators_datum`: they converge with the radius.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)
open FurtherTheory.TorusCube

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory.RadialCube

/-- What a positive radius adds to the gauge fixing. -/
def fixingCoeff (p : ℍ[ℝ]) : SpinorPair →L[ℝ] SpinorPair :=
  extendedValue.toContinuousLinearMap ∘L LinearMap.toContinuousLinearMap
    { toFun := fun x : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] =>
        ((-⟪p * unitI, x.2.2⟫, 0, 0) : ℝ × (Fin 3 → ℝ) × ℍ[ℝ])
      map_add' := fun x x' => by simp [inner_add_right, add_comm]
      map_smul' := fun c x => by simp [real_inner_smul_right] } ∘L
        extendedValue.symm.toContinuousLinearMap

/-- The values of the map. -/
theorem fixingCoeff_apply (p : ℍ[ℝ]) (x : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :
    fixingCoeff p (extendedValue x) = extendedValue (-⟪p * unitI, x.2.2⟫, 0, 0) := by
  simp [fixingCoeff]

/-- The map is bounded by one. -/
theorem norm_fixingCoeff_apply_le {p : ℍ[ℝ]} (hp : ‖p‖ = 1) (x : SpinorPair) :
    ‖fixingCoeff p x‖ ≤ ‖x‖ := by
  obtain ⟨⟨ξ, b, Φ⟩, rfl⟩ := extendedValue.surjective x
  have h1 : ‖extendedValue (-⟪p * unitI, Φ⟫, 0, 0)‖ = |⟪p * unitI, Φ⟫| := by
    refine (WithLp.prod_norm_eq_of_L2 _).trans ?_
    show √(‖(1 / 2 : ℝ) • imQ 0 - ((-⟪p * unitI, Φ⟫ : ℝ) : ℍ[ℝ])‖ ^ 2 + ‖(0 : ℍ[ℝ])‖ ^ 2) = _
    have h2 : imQ 0 = 0 := by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    simp [h2, Real.sqrt_sq_eq_abs]
  rw [fixingCoeff_apply, h1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_mul, hp, show ‖unitI‖ = 1 from norm_imQ_single 0, one_mul, one_mul]
  exact WithLp.norm_snd_le (α := ℍ[ℝ]) (extendedValue (ξ, b, Φ))

/-- The linear map of the values is small if the radius is. -/
theorem norm_coeff_apply_le {p : ℍ[ℝ]} (hp : ‖p‖ = 1) {r R : ℝ} (hr : r ^ 2 ≤ R) (x : SpinorPair) :
    ‖(valueCoeff p + r ^ 2 • fixingCoeff p) x‖ ≤ (3 + R) * ‖x‖ := by
  rw [add_mul]
  refine (norm_add_le _ _).trans (add_le_add (norm_valueCoeff_apply_le hp x) ?_)
  show ‖r ^ 2 • fixingCoeff p x‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul hr (norm_fixingCoeff_apply_le hp x) (norm_nonneg _) ((sq_nonneg _).trans hr)

variable {β κ s : ℝ} {m : Fin 3 → ℝ} {p : ℍ[ℝ]} {r : EReal → ℝ} (hr : ∀ a, 0 ≤ r a) (hp : ‖p‖ = 1)
  (hs : unitI * p * unitI = s • p)
include hr hp hs

/-- **The operators of the points** of a path of constant data whose radius moves. -/
theorem haveOperators_radialCube {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (direction isLocalFrameOn_torus (torusFrame 0))} :
    HaveOperators (radialCube β κ) (fun a => cubePoint m (r a) p) hn 0 fun a =>
      valueTerm isLocalFrameOn_torus (valueCoeff p + r a ^ 2 • fixingCoeff p) +
        valueTerm isLocalFrameOn_torus (meanCoeff 0 (β + 3 * κ * r a ^ 2) m p) *
          meanTerm isLocalFrameOn_torus := fun a v => by
  have h := haveOperators_cube (ν := 0) (β := β + 3 * κ * r a ^ 2) (hn := hn) (m := fun _ => m)
    (p := fun _ => p) (fun _ => hp) a v
  have hw : IsSmoothExtended (extendedSection.symm ⇑v) := isSmoothExtended_symm v.contMDiff
  set w := extendedSection.symm ⇑v with hw'
  have e : deformedHessian isLocalFrameOn_torus (torusFrame 0) (radialCube β κ) 0
      (cubePoint m (r a) p) w = deformedHessian isLocalFrameOn_torus (torusFrame 0)
        (cubePerturbation 0 (β + 3 * κ * r a ^ 2)) 0 (cubePoint m 0 p) w +
          (fun y => -(r a ^ 2 * ⟪p * unitI, w.2.2 y⟫), 0) := by
    simp [deformedHessian, extendedHessian_radialCube (hr a) hp hs hw.2]
  rw [e, map_add, h]
  funext y
  have hv : v y = extendedValue (w.1 y, w.2.1 y, w.2.2 y) :=
    congrFun (extendedSection.apply_symm_apply ⇑v).symm y
  have h1 : extendedSection (fun y => -(r a ^ 2 * ⟪p * unitI, w.2.2 y⟫), 0) y =
      r a ^ 2 • fixingCoeff p (v y) := by
    rw [hv, fixingCoeff_apply, ← map_smul, extendedSection_eq]
    simp
  rw [Pi.add_apply, h1]
  dsimp only
  rw [map_add, map_smul]
  simp only [FrameFields.coe_sub, Pi.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    FrameFields.coe_add, FrameFields.coe_smul, Pi.add_apply, Pi.smul_apply]
  show _ = _ + r a ^ 2 • fixingCoeff p (v y) + _ - _
  abel

/-- The operators and the complex linear ones converge at both ends. -/
private theorem exists_haveOperators_radialCube [i : MeasurableSpace (FlatTorus 3)]
    [BorelSpace (FlatTorus 3)] {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (direction isLocalFrameOn_torus (torusFrame 0))} {hT : SolvableOperator (freeOperator hn)}
    (hrc : IsConverging r) : ∃ K ∈ convergingTerms hT, ∃ N ∈ convergingTerms hT,
      HaveOperators (radialCube β κ) (fun a => cubePoint m (r a) p) hn 0 K ∧
        HaveOperators (radialCube β κ) (fun a => cubePoint m (r a) p) hn 1 N := by
  obtain rfl : i = FlatTorus.instMeasurableSpace :=
    BorelSpace.measurable_eq.trans BorelSpace.measurable_eq.symm
  have hu := contMDiff_torusFrame (d := 3) 0
  have hu0 := torusFrame_ne_zero (d := 3) 0
  have h1 : ContDiff ℝ ∞ fun x : ℝ => meanCoeff 0 (β + 3 * κ * x ^ 2) m p :=
    contDiff_clm_apply_iff.2 fun v => by
      obtain ⟨v, rfl⟩ := extendedValue.surjective v
      simp only [meanCoeff_apply]
      exact extendedValue.contDiff.comp
        (contDiff_const.prodMk (contDiff_const.prodMk (by fun_prop)))
  have hK := valueTerm_add_mem_convergingTerms (hT := hT) hu hu0
    (isConverging_comp hrc (g := fun x => valueCoeff p + x ^ 2 • fixingCoeff p) (by fun_prop))
    (isConverging_comp hrc h1)
  have h := haveOperators_radialCube (β := β) (κ := κ) (m := m) (hn := hn) hr hp hs
  obtain ⟨N, hN, hN'⟩ := exists_haveOperators_one hu hu0 hK h
  exact ⟨_, hK, N, hN, h, hN'⟩

/-- **The operators along a path** and the complex linear ones, for the measurable space of the
slice. -/
theorem exists_haveOperators_datum {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (direction datum.isLocalFrameOn datum.field)} {hT : SolvableOperator (freeOperator hn)}
    (hrc : IsConverging r) : ∃ K ∈ convergingTerms hT, ∃ N ∈ convergingTerms hT,
      HaveOperators (Y := datum.Slice) (radialCube β κ) (fun a => cubePoint m (r a) p) hn 0 K ∧
        HaveOperators (Y := datum.Slice) (radialCube β κ) (fun a => cubePoint m (r a) p) hn 1
          N := by
  obtain ⟨K, hK, N, hN, h, h'⟩ := @exists_haveOperators_radialCube β κ s m p r hr hp hs
    (borel (FlatTorus 3)) (@BorelSpace.mk _ _ (borel _) rfl) hn hT hrc
  exact ⟨K, hK, N, hN, h, h'⟩

end FurtherTheory.RadialCube
