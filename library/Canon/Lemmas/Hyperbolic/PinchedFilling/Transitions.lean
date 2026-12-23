import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.PinchedFilling.MetricTransitions

/-!
# Transition maps between the coordinates of a filled cusped manifold

Let `S` be a complete hyperbolic structure on a space `X`, with projection `S.proj` from
hyperbolic space.  The filled manifold is covered by parametrisations of three kinds; this file
constructs the changes of parameter between those that pass through the projection `S.proj`:

* two points of horospherical coordinates with the same projection are related by a smooth map
  of three-space that commutes with the projection and preserves the hyperbolic metric
  (`exists_transition_horo`);
* a point of the coordinates of a cusp, read through the affine map `cuspAffine e R` and the
  Möbius coordinate `g` of the cusp, and a point of horospherical coordinates with the same
  projection are related, in both directions, by smooth maps that commute with the projection
  and exchange the metric of the tube, far from the core, with the hyperbolic metric
  (`exists_transition_cuspAffine_horo`, `exists_transition_horo_cuspAffine`).
-/

open scoped Topology ContDiff
open Riemannian

noncomputable section

namespace Hyperbolic

namespace PinchedFilling

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- **Thick part to thick part.**  Two points of horospherical coordinates with the same
projection are related by a smooth map of three-space that commutes with the projection and
preserves the hyperbolic metric. -/
theorem exists_transition_horo {y y' : E3}
    (h : S.proj (UpperHalfSpace.horo.symm y) = S.proj (UpperHalfSpace.horo.symm y')) :
    ∃ τ : E3 → E3, ContDiff ℝ ∞ τ ∧ τ y = y' ∧
      (∀ z, S.proj (UpperHalfSpace.horo.symm (τ z)) = S.proj (UpperHalfSpace.horo.symm z)) ∧
      ∀ z, PullsBackNear (warpedMetric Real.exp Real.exp) (warpedMetric Real.exp Real.exp) τ z := by
  obtain ⟨γ, hγ, hγy⟩ := S.proj_eq_iff_exists_mem.1 h
  refine ⟨fun z => UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm z)),
    contDiff_horo_isometry γ, ?_, fun z => ?_, pullsBackNear_horo_isometry γ⟩
  · change UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm y)) = y'
    rw [hγy, Homeomorph.apply_symm_apply]
  · change S.proj (UpperHalfSpace.horo.symm (UpperHalfSpace.horo
      (γ (UpperHalfSpace.horo.symm z)))) = _
    rw [Homeomorph.symm_apply_apply]
    exact S.proj_apply_of_mem hγ _

/-- **Cusp to thick part.**  Let a point `y` of the coordinates of a cusp with Möbius coordinate
`g`, read through the affine map `cuspAffine e R`, and a point `y'` of horospherical coordinates
have the same projection.  Then a smooth map of three-space sends `y` to `y'`, commutes with the
projections, and pulls the hyperbolic metric back to the metric of the tube at the points at
distance more than `ρ + 1` from the core. -/
theorem exists_transition_cuspAffine_horo (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) {e : ℂ}
    (he : ‖e‖ = 1) (ρ : ℝ) {c R : ℝ} (hc : c = 2 * Real.exp (-R)) {y y' : E3}
    (h : S.proj (g • UpperHalfSpace.horo.symm (cuspAffine e R y)) =
      S.proj (UpperHalfSpace.horo.symm y')) :
    ∃ τ : E3 → E3, ContDiff ℝ ∞ τ ∧ τ y = y' ∧
      (∀ z, S.proj (UpperHalfSpace.horo.symm (τ z)) =
        S.proj (g • UpperHalfSpace.horo.symm (cuspAffine e R z))) ∧
      ∀ z, ρ + 1 < z 0 →
        PullsBackNear (warpedMetric (fun r => c * tubeF ρ r) fun r => c * tubeH ρ r)
          (warpedMetric Real.exp Real.exp) τ z := by
  obtain ⟨γ, hγ, hγy⟩ := S.proj_eq_iff_exists_mem.1 h
  refine ⟨fun z => UpperHalfSpace.horo ((γ * moebius g) (UpperHalfSpace.horo.symm
    (cuspAffine e R z))), (contDiff_horo_isometry (γ * moebius g)).comp (contDiff_cuspAffine e R),
    ?_, fun z => ?_, fun z hz => pullsBackNear_tube_horo hc he (γ * moebius g) hz⟩
  · change UpperHalfSpace.horo (γ (g • UpperHalfSpace.horo.symm (cuspAffine e R y))) = y'
    rw [hγy, Homeomorph.apply_symm_apply]
  · change S.proj (UpperHalfSpace.horo.symm (UpperHalfSpace.horo
      (γ (g • UpperHalfSpace.horo.symm (cuspAffine e R z))))) = _
    rw [Homeomorph.symm_apply_apply]
    exact S.proj_apply_of_mem hγ _

/-- **Thick part to cusp.**  Let a point `y` of horospherical coordinates and a point `y'` of
the coordinates of a cusp with Möbius coordinate `g`, read through the affine map
`cuspAffine e R`, have the same projection.  Then a smooth map of three-space sends `y` to
`y'`, commutes with the projections, and pulls the metric of the tube back to the hyperbolic
metric at the points whose images are at distance more than `ρ + 1` from the core. -/
theorem exists_transition_horo_cuspAffine (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) {e : ℂ}
    (he : ‖e‖ = 1) (ρ : ℝ) {c R : ℝ} (hc : c = 2 * Real.exp (-R)) {y y' : E3}
    (h : S.proj (UpperHalfSpace.horo.symm y) =
      S.proj (g • UpperHalfSpace.horo.symm (cuspAffine e R y'))) :
    ∃ τ : E3 → E3, ContDiff ℝ ∞ τ ∧ τ y = y' ∧
      (∀ z, S.proj (g • UpperHalfSpace.horo.symm (cuspAffine e R (τ z))) =
        S.proj (UpperHalfSpace.horo.symm z)) ∧
      ∀ z, ρ + 1 < τ z 0 →
        PullsBackNear (warpedMetric Real.exp Real.exp)
          (warpedMetric (fun r => c * tubeF ρ r) fun r => c * tubeH ρ r) τ z := by
  obtain ⟨γ, hγ, hγy⟩ := S.proj_eq_iff_exists_mem.1 h
  have he' : ‖starRingEnd ℂ e‖ = 1 := by rw [RCLike.norm_conj, he]
  have hinv : ∀ w : E3, cuspAffine e R (cuspAffine (starRingEnd ℂ e) (-R) w) = w := fun w => by
    have := cuspAffine_conj_cuspAffine he' (-R) w
    rwa [Complex.conj_conj, neg_neg] at this
  refine ⟨fun z => cuspAffine (starRingEnd ℂ e) (-R)
    (UpperHalfSpace.horo (((moebius g)⁻¹ * γ) (UpperHalfSpace.horo.symm z))),
    (contDiff_cuspAffine _ _).comp (contDiff_horo_isometry ((moebius g)⁻¹ * γ)), ?_, fun z => ?_,
    fun z hz => pullsBackNear_horo_tube hc he ((moebius g)⁻¹ * γ) hz⟩
  · change cuspAffine (starRingEnd ℂ e) (-R) (UpperHalfSpace.horo ((moebius g)⁻¹
      (γ (UpperHalfSpace.horo.symm y)))) = y'
    rw [hγy]
    change cuspAffine (starRingEnd ℂ e) (-R) (UpperHalfSpace.horo ((moebius g).symm
      (moebius g (UpperHalfSpace.horo.symm (cuspAffine e R y'))))) = y'
    rw [IsometryEquiv.symm_apply_apply, Homeomorph.apply_symm_apply,
      cuspAffine_conj_cuspAffine he]
  · change S.proj (g • UpperHalfSpace.horo.symm (cuspAffine e R (cuspAffine (starRingEnd ℂ e)
      (-R) (UpperHalfSpace.horo ((moebius g).symm (γ (UpperHalfSpace.horo.symm z))))))) = _
    rw [hinv, Homeomorph.symm_apply_apply]
    change S.proj (moebius g ((moebius g).symm (γ (UpperHalfSpace.horo.symm z)))) = _
    rw [IsometryEquiv.apply_symm_apply]
    exact S.proj_apply_of_mem hγ _

end PinchedFilling

end Hyperbolic
