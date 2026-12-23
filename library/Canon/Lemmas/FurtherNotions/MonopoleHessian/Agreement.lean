/-
Non-degenerate monopoles: the definition by the Hessian and the definition by the operator with
gauge fixing agree.
-/
import Canon.Lemmas.FurtherNotions.MonopoleHessian.Recognition
import Canon.FurtherNotions.Agreement.MonopoleHessian

/-!
# The two definitions of non-degenerate monopoles

`FurtherNotions.IsNondegenerateMonopole` asks that the Hessian of the Chern-Simons-Dirac functional on
gauge classes be invertible, `SeibergWitten.IsNondegenerate` that the linearised operator with gauge
fixing be invertible.  On a closed manifold the derivative of the Seiberg-Witten map, the gauge
directions and the kernel of `G^*` are the operators and spaces of `FurtherNotions.MonopoleHessian`, so
the two definitions agree.

## Main results

* `FurtherNotions.coeFn_seibergWittenMap`, `FurtherNotions.hasFDerivAt_seibergWittenMap`: the Seiberg-Witten
  map and its derivative.
* `FurtherNotions.gaugeDirections_eq_range`: the gauge directions are the range of `G`.
* `FurtherNotions.comap_orthogonal_gaugeDirections`: the kernel of `G^*` in `L²_1`.
* `FurtherNotions.isNondegenerate_iff_isNondegenerateMonopole`: the two definitions agree.
-/

open Set Module Quaternion Manifold MeasureTheory SeibergWitten
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

section Closed

variable [CompactSpace M] (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  (c : Configuration he)

include hE hu in
/-- On a closed manifold the Seiberg-Witten map has the values of its formula. -/
theorem coeFn_seibergWittenMap : seibergWittenMap he u c =ᵐ[frameVolume e]
    fun x => spinorForm (seibergWittenAt he u 0 x (c.1 x)) := by
  have h : MemLp (fun x => spinorForm (seibergWittenAt he u 0 x (c.1 x))) 2 (frameVolume e) :=
    MonopoleHessian.memLp_seibergWittenAt hE he hu c
  rw [seibergWittenMap, dif_pos h]
  exact h.coeFn_toLp

/-- On a closed manifold the operator `F` is the derivative of the Seiberg-Witten map. -/
theorem hasFDerivAt_seibergWittenMap :
    HasFDerivAt (seibergWittenMap he u) (MonopoleHessian.differential hE he hu c) c :=
  MonopoleHessian.hasFDerivAt_of_coeFn hE he hu c (coeFn_seibergWittenMap hE he hu)

/-- The gauge directions are the range of the operator `G`. -/
theorem gaugeDirections_eq_range :
    gaugeDirections he u c = (MonopoleHessian.gaugeDirection hE he hu c).range :=
  MonopoleHessian.eq_range_gaugeDirection hE he hu c fun _ => Iff.rfl

omit [T2Space M] [CompactSpace M] in
/-- The inclusion of the pairs of class `L²_1` in the square integrable pairs. -/
theorem coeFn_configurationInclusion (h : Configuration he) :
    configurationInclusion he h =ᵐ[frameVolume e] fun x => spinorForm (h.1 x).1 :=
  ((spinorForm : ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] SpinorForm) ∘L
    ContinuousLinearMap.fst ℝ _ (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))).coeFn_compLp h.1

omit [T2Space M] [CompactSpace M] in
/-- The two forms of the inclusion. -/
theorem configurationInclusion_eq_pairIncl :
    configurationInclusion he = MonopoleHessian.pairIncl he :=
  ContinuousLinearMap.ext fun h => Lp.ext ((coeFn_configurationInclusion he h).trans
    (MonopoleHessian.coeFn_pairIncl he h).symm)

/-- The pairs of class `L²_1` orthogonal to the gauge directions are the kernel of `G^*`. -/
theorem comap_orthogonal_gaugeDirections :
    (gaugeDirections he u c)ᗮ.comap (configurationInclusion he).toLinearMap =
      MonopoleHessian.slice hE he hu c := by
  ext h
  rw [gaugeDirections_eq_range hE he hu, configurationInclusion_eq_pairIncl]
  exact MonopoleHessian.pairIncl_mem_weakSlice_iff hE he hu c h

/-- The two Hessians are invertible at the same configurations. -/
theorem isInvertible_monopoleHessian_iff :
    (monopoleHessian he u c).IsInvertible ↔
      (MonopoleHessian.hessian hE he hu c).IsInvertible :=
  haveI : (gaugeDirections he u c)ᗮ.HasOrthogonalProjection := .ofCompleteSpace _
  MonopoleHessian.isInvertible_comp_iff hE he hu c (coeFn_seibergWittenMap hE he hu)
    (fun _ => Iff.rfl) (coeFn_configurationInclusion he)

end Closed

/-- **The two definitions of non-degenerate monopoles agree.** -/
theorem isNondegenerate_iff_isNondegenerateMonopole (he : IsLocalFrameOn I E ∞ e univ)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he) :
    IsNondegenerate he u η c ↔ IsNondegenerateMonopole he u η c := by
  refine and_congr_right fun hm => and_congr_right fun hirr => ?_
  obtain ⟨_, hu, -⟩ := id hirr
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · have hL : ∀ V [NormedAddCommGroup V], Subsingleton (Lp V 2 (frameVolume e)) := fun V _ =>
      ⟨fun f g => Lp.ext (ae_of_all _ isEmptyElim)⟩
    have hG : Subsingleton ((ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :=
      inferInstanceAs (Subsingleton (Quotient _))
    exact iff_of_true ⟨Function.injective_of_subsingleton _, Subsingleton.elim _ _⟩
      (Subsingleton.elim (monopoleHessian he u c) 0 ▸
        ContinuousLinearMap.isInvertible_zero_iff.2 ⟨inferInstance, inferInstance⟩)
  · have hE : finrank ℝ E = 3 :=
      (finrank_eq_card_basis (he.toBasisAt (mem_univ x))).trans (Fintype.card_fin 3)
    have h := MonopoleHessian.isNondegenerate_iff_isInvertible_hessian hE he hu c η
    rw [← isInvertible_monopoleHessian_iff hE he hu c] at h
    exact ⟨fun h' => (h.1 ⟨hm, hirr, h'⟩).2.2, fun h' => (h.2 ⟨hm, hirr, h'⟩).2.2⟩

end FurtherNotions

end
