/-
The Hessian of a monopole from other forms of its operators and spaces.
-/
import Canon.Lemmas.FurtherNotions.MonopoleHessian

/-!
# Other forms of the Hessian of a monopole

The operator `F` at a configuration `c` is the derivative of each map with the values of the
Seiberg-Witten map, and the gauge directions at `c` are the pairs with the values of the operator
`G`.  An operator composed from such data in the way of the Hessian is invertible exactly when the
Hessian `FurtherNotions.MonopoleHessian.hessian` is.

## Main results

* `FurtherNotions.MonopoleHessian.memLp_seibergWittenAt`: the Seiberg-Witten map has square integrable
  values.
* `FurtherNotions.MonopoleHessian.hasFDerivAt_of_coeFn`: its derivative is `F`.
* `FurtherNotions.MonopoleHessian.isInvertible_comp_iff`: the two Hessians.
-/

open Set MeasureTheory Module Quaternion Manifold SeibergWitten
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.MonopoleHessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}
  (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  (c : Configuration he)

include hE hu in
/-- On a closed manifold the Seiberg-Witten map has square integrable values. -/
theorem memLp_seibergWittenAt :
    MemLp (fun x => pairEquiv (seibergWittenAt he u 0 x (c.1 x))) 2 (frameVolume e) := by
  obtain ⟨S, hS, -⟩ := exists_hasFDerivAt_differential hE he hu 0 MemLp.zero'
  exact (Lp.memLp (S c)).ae_eq (hS c)

/-- A map with the values of the Seiberg-Witten map has the derivative `F`. -/
theorem hasFDerivAt_of_coeFn {S : Configuration he → Lp PairSpace 2 (frameVolume e)}
    (hS : ∀ a, S a =ᵐ[frameVolume e] fun x => pairEquiv (seibergWittenAt he u 0 x (a.1 x))) :
    HasFDerivAt S (differential hE he hu c) c := by
  obtain ⟨S', hS', hd⟩ := exists_hasFDerivAt_differential hE he hu 0 MemLp.zero'
  exact (funext fun a => Lp.ext ((hS a).trans (hS' a).symm) : S = S') ▸ hd c

/-- The pairs with the values of `G` form its range. -/
theorem eq_range_gaugeDirection {N : Submodule ℝ (Lp PairSpace 2 (frameVolume e))}
    (hN : ∀ z, z ∈ N ↔ ∃ f : ↥(frameSobolevJets ℝ he), z =ᵐ[frameVolume e] fun x => pairEquiv
      (-((f.1 x).1 • spinorSMul (direction he u x) Complex.I (c.1 x).1.1), (2 : ℝ) • (f.1 x).2)) :
    N = (gaugeDirection hE he hu c).range := by
  ext z
  refine (hN z).trans (exists_congr fun f => ⟨fun hf => Lp.ext ?_, ?_⟩)
  · exact (coeFn_gaugeDirection hE he hu c f).trans hf.symm
  · rintro rfl
    exact coeFn_gaugeDirection hE he hu c f

/-- **The Hessian from other forms of its operators and spaces.**  Let `S` have the values of the
Seiberg-Witten map, `N` consist of the pairs with the values of `G`, and `j` be the inclusion of
`L²_1` in `L²`.  The derivative of `S` from the part of `L²_1` orthogonal to `N`, projected to the
orthogonal complement of `N`, is invertible if and only if the Hessian is. -/
theorem isInvertible_comp_iff {S : Configuration he → Lp PairSpace 2 (frameVolume e)}
    (hS : ∀ a, S a =ᵐ[frameVolume e] fun x => pairEquiv (seibergWittenAt he u 0 x (a.1 x)))
    {N : Submodule ℝ (Lp PairSpace 2 (frameVolume e))} [Nᗮ.HasOrthogonalProjection]
    (hN : ∀ z, z ∈ N ↔ ∃ f : ↥(frameSobolevJets ℝ he), z =ᵐ[frameVolume e] fun x => pairEquiv
      (-((f.1 x).1 • spinorSMul (direction he u x) Complex.I (c.1 x).1.1), (2 : ℝ) • (f.1 x).2))
    {j : Configuration he →L[ℝ] Lp PairSpace 2 (frameVolume e)}
    (hj : ∀ h, j h =ᵐ[frameVolume e] fun x => pairEquiv (h.1 x).1) :
    (Nᗮ.orthogonalProjectionOnto ∘L fderiv ℝ S c ∘L
        (Nᗮ.comap j.toLinearMap).subtypeL).IsInvertible ↔ (hessian hE he hu c).IsInvertible := by
  obtain rfl := eq_range_gaugeDirection hE he hu c hN
  obtain rfl : j = pairIncl he :=
    ContinuousLinearMap.ext fun h => Lp.ext ((hj h).trans (coeFn_pairIncl he h).symm)
  rw [(hasFDerivAt_of_coeFn hE he hu c hS).fderiv]
  have hs : (gaugeDirection hE he hu c).rangeᗮ.comap (pairIncl he).toLinearMap =
      slice hE he hu c := Submodule.ext fun h => pairIncl_mem_weakSlice_iff hE he hu c h
  rw [hs]
  rfl

end FurtherNotions.MonopoleHessian
