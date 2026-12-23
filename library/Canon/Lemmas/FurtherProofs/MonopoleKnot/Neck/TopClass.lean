/-
The classes of critical points on a closed three-manifold with a parallel unit field.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Nondegenerate

/-!
# Critical classes along a parallel field

On a closed three-manifold with a parallel unit field `N` the functional with the perturbation
`FurtherProofs.MonopoleKnot.productPerturbation` has no critical points on the blow-up above the
top degree.  In top degree they are irreducible, non-degenerate and gauge equivalent, and for the
spin-c structure of `N` there is one.

## Main results

* `FurtherProofs.MonopoleKnot.IsParallelUnit.not_isCriticalPoint`: above the top degree.
* `FurtherProofs.MonopoleKnot.IsParallelUnit.isNondegenerate`,
  `FurtherProofs.MonopoleKnot.IsParallelUnit.subsingleton_criticalClass`: in top degree.
* `FurtherProofs.MonopoleKnot.IsParallelUnit.nonempty_criticalClass`: the class of the vacuum.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold Manifold.FrameHodge MeasureTheory SeibergWitten MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {N : Y → ℍ[ℝ]} {c : ℝ}

/-- The perturbation is a smooth map. -/
theorem IsParallelUnit.isSmoothMap_productPerturbation (hN : IsParallelUnit he N) (c : ℝ) :
    IsSmoothMap (productPerturbation he N c) := by
  intro n z hz
  refine isSmoothFamily_const ⟨contMDiff_pi_space.2 fun k => ?_, contMDiff_const⟩
  exact (contMDiff_const.add (contMDiff_const.mul (contMDiff_quarterScalar he))).mul
    ((imCoord k).contMDiff.comp hN.contMDiff)

variable [MeasurableSpace Y] [BorelSpace Y] {p p' : BlownUp Y}

/-- The gradient vanishes below a critical point, on the boundary of the blow-up as well. -/
theorem gradient_blowDown_eq_zero (hp : IsCriticalPoint he u (productPerturbation he N c) p) :
    gradient he u (productPerturbation he N c) p.blowDown = 0 := by
  by_cases hr : p.radius = 0
  · have h1 : p.blowDown = (p.form, fun _ => 0) :=
      Prod.ext rfl (funext fun y => by simp [BlownUp.blowDown, hr])
    refine Prod.ext (congrArg (fun v : Tangent Y => v.1) hp.2) (funext fun y => ?_)
    simp [h1, gradient, productPerturbation, diracOperator_eq, nabla, spinorDeriv,
      frameDeriv_constant]
  · exact (blownGradient_eq_zero_iff hr hp.1.1.2).1 hp.2

variable [CompactSpace Y] [T2Space Y] (hN : IsParallelUnit he N) (hu : ∀ y, u y ≠ 0)
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))

include hN hu hdir in
/-- **Above the top degree there are no critical points.** -/
theorem IsParallelUnit.not_isCriticalPoint (hc : 0 ≤ c)
    (hflux : 0 < chernFlux he u N + 2 * ∫ y, quarterScalar he y ∂frameVolume e) :
    ¬ IsCriticalPoint he u (productPerturbation he N c) p := fun hp => by
  have hx : IsSmoothField p.blowDown :=
    ⟨hp.1.1.1, (p.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hp.1.1.2⟩
  exact hflux.ne' (hN.eq_of_gradient_eq_zero hu hdir hc hx (gradient_blowDown_eq_zero hp)
    hflux.le).2

variable (hc : 0 < c)
  (hflux : 0 ≤ chernFlux he u N + 2 * ∫ y, quarterScalar he y ∂frameVolume e)

include hN hu hdir hc hflux in
/-- **In top degree critical points are irreducible and non-degenerate.** -/
theorem IsParallelUnit.isNondegenerate
    (hp : IsCriticalPoint he u (productPerturbation he N c) p) :
    p.radius ≠ 0 ∧ IsNondegenerate he u (productPerturbation he N c) p := by
  have hx : IsSmoothField p.blowDown :=
    ⟨hp.1.1.1, (p.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hp.1.1.2⟩
  obtain ⟨h1, -⟩ := hN.eq_of_gradient_eq_zero hu hdir hc.le hx (gradient_blowDown_eq_zero hp) hflux
  have hr : p.radius ≠ 0 := fun hr => by
    obtain ⟨y⟩ : Nonempty Y := by
      by_contra hY
      rw [not_nonempty_iff] at hY
      simpa [Measure.eq_zero_of_isEmpty] using hp.1.2.2
    have h2 := (h1 y).1
    simp only [BlownUp.blowDown, hr, zero_smul, Pi.zero_apply, norm_zero] at h2
    simp [← h2] at hc
  refine ⟨hr, (isNondegenerate_iff hdir (hN.isSmoothMap_productPerturbation c) hp hr).2 ?_⟩
  rintro h hh ⟨f, hf, hD⟩
  exact exists_eq_orbitDirection_of_parallel hdir hu hc hx (fun y => (h1 y).1)
    (fun y => (h1 y).2.2) hh hf hD

include hN hu hdir hc hflux in
/-- **In top degree there is at most one class of critical points.** -/
theorem IsParallelUnit.subsingleton_criticalClass :
    Subsingleton (CriticalClass he u (productPerturbation he N c)) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨⟨p, hp⟩, rfl⟩ := Quot.exists_rep a
  obtain ⟨⟨p', hp'⟩, rfl⟩ := Quot.exists_rep b
  have hs : ∀ {p : BlownUp Y}, IsCriticalPoint he u (productPerturbation he N c) p →
      IsSmoothField p.blowDown := fun {p} hp =>
    ⟨hp.1.1.1, (p.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hp.1.1.2⟩
  exact Quot.sound ((areGaugeEquivalent_iff hu hp.1 (hN.isNondegenerate hu hdir hc hflux hp).1
    hp'.1 (hN.isNondegenerate hu hdir hc hflux hp').1).2 (hN.exists_gaugeField_eq hu hdir hc hflux
      (hs hp) (hs hp') (gradient_blowDown_eq_zero hp) (gradient_blowDown_eq_zero hp')))

omit [T2Space Y] hu in
include hN hdir hc in
/-- **For the spin-c structure of the parallel field there is a critical point.** -/
theorem IsParallelUnit.nonempty_criticalClass [Nonempty Y]
    (hu : ∀ y, imQ (direction he u y) = N y) :
    Nonempty (CriticalClass he u (productPerturbation he N c)) :=
  ⟨Quot.mk _ ⟨_, (hN.isMonopole_vacuum hdir hu hc).isCriticalPoint⟩⟩

end FurtherProofs.MonopoleKnot

end
