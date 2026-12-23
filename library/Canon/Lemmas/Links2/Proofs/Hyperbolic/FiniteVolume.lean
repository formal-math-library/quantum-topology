/-
Two notions of a hyperbolic 3-manifold of finite volume.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Hyperbolic.FiniteVolume
import Canon.Hyperbolic.ManifoldSpace
import Canon.Lemmas.Hyperbolic.FiniteOrder
import Canon.Lemmas.Hyperbolic.StructureHausdorff
import Canon.Lemmas.Manifold3.BoundaryPlaneManifold

/-!
# Hyperbolic 3-manifolds of finite volume

`Canon.IsFiniteVolumeHyperbolicThreeManifold X` asks for a group of isometries of hyperbolic
3-space that acts freely and properly discontinuously, with orbit space `X` and with a fundamental
domain of finite volume. The isometries may reverse orientation.

* For every space `X` this says that `X` has a complete hyperbolic structure of finite volume,
  `Hyperbolic.CompleteStructure`, so that `X` is homeomorphic to one of the manifolds
  `Hyperbolic.FiniteVolumeManifold`.
* `Hyperbolic.CarriesFiniteVolumeStructure X` asks in addition that the isometries preserve
  orientation. It is the same notion for orientable `X`, and it is false for all other `X`.
-/

open Hyperbolic

namespace Published2.Links.Hyperbolic

/-- A space is a hyperbolic 3-manifold of finite volume, by a fundamental domain of a uniformizing
group, exactly when it has a complete hyperbolic structure of finite volume. -/
theorem isFiniteVolumeHyperbolicThreeManifold_iff_exists_volume_lt_top {X : Type*}
    [TopologicalSpace X] : Canon.IsFiniteVolumeHyperbolicThreeManifold X ↔
      ∃ S : CompleteStructure X, S.volume < ⊤ :=
  ⟨fun ⟨_, h⟩ => (CompleteStructure.exists_volume_eq_of_hasHyperbolicVolume h).imp
      fun _ hS => hS.trans_lt ENNReal.ofReal_lt_top,
    fun ⟨S, hS⟩ => ⟨_, S.hasHyperbolicVolume hS⟩⟩

/-- A space is a hyperbolic 3-manifold of finite volume in the sense of uniformizing groups exactly
when it is homeomorphic to a complete hyperbolic 3-manifold of finite volume. -/
theorem isFiniteVolumeHyperbolicThreeManifold_iff_finiteVolumeManifold {X : Type}
    [TopologicalSpace X] : Canon.IsFiniteVolumeHyperbolicThreeManifold X ↔
      ∃ M : FiniteVolumeManifold, Nonempty (X ≃ₜ M.Carrier) := by
  rw [isFiniteVolumeHyperbolicThreeManifold_iff_exists_volume_lt_top]
  refine ⟨fun ⟨S, hS⟩ => ⟨⟨X, S, hS⟩, ⟨.refl X⟩⟩, fun ⟨M, ⟨e⟩⟩ => ?_⟩
  exact ⟨M.hyperbolicStructure.transport e, M.volume_lt_top⟩

/-- The spaces that carry a complete hyperbolic structure of finite volume, with a group of
isometries that preserve orientation, are exactly the orientable ones among the hyperbolic
3-manifolds of finite volume in the sense of uniformizing groups. -/
theorem carriesFiniteVolumeStructure_iff {X : Type} [TopologicalSpace X] :
    CarriesFiniteVolumeStructure X ↔
      Canon.IsFiniteVolumeHyperbolicThreeManifold X ∧ Nonempty (TopManifold.Orientation 3 X) := by
  rw [isFiniteVolumeHyperbolicThreeManifold_iff_exists_volume_lt_top]
  constructor
  · rintro ⟨S, hS, -, -, hv⟩
    refine ⟨⟨S, hv⟩, ?_⟩
    refine (Export.isOrientableManifold_iff_orientation (by norm_num)).1
      (S.isUniformizingGroup.isOrientableManifold_of_lift fun δ => ?_) |>.2
    obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
    obtain ⟨A, hA⟩ := hS γ.2
    exact ⟨A, (isometryGroupEquiv_moebius A).symm.trans (congrArg isometryGroupEquiv hA)⟩
  · rintro ⟨⟨S, hv⟩, ho⟩
    have := S.t2Space_and_secondCountableTopology.1
    have hΓ := S.le_orientationPreserving_of_isOrientableManifold
      ((Export.isOrientableManifold_iff_orientation (by norm_num)).2 ⟨S.isTopologicalManifold, ho⟩)
    exact ⟨S, hΓ, (discreteTopology_comap_moebius_iff hΓ).2 S.properlyDiscontinuous,
      fun g hg hfin => eq_one_of_isOfFinOrder_of_forall_fixed_eq_one hΓ S.free hg hfin, hv⟩

end Published2.Links.Hyperbolic
