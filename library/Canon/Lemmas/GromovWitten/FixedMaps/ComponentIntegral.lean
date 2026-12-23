/-
Integration over orbifolds whose components have different dimensions.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ProductOrbifold

/-!
# Orbifolds with components of different dimensions

An orbifold atlas has charts of one dimension.  The components of a compact space may be orbifolds
of different dimensions, and the integral over the space is the sum of those over its components.

## Main definitions

* `StableMappingClass.Moduli.IsOrbifoldIntegral`

## Main results

* `StableMappingClass.Moduli.IsOrbifoldIntegral.map`: homeomorphisms that multiply the weights.
-/

open Set Topology

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [TopologicalSpace Y]
  [T2Space Y] [CompactSpace Y]

instance (c : ConnectedComponents X) : CompactSpace {x : X // ConnectedComponents.mk x = c} :=
  isCompact_iff_compactSpace.1
    (isClosed_singleton.preimage ConnectedComponents.continuous_coe).isCompact

instance (c : ConnectedComponents X) : ConnectedSpace {x : X // ConnectedComponents.mk x = c} := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have h : {y : X | ConnectedComponents.mk y = .mk x} = connectedComponent x :=
    Set.ext fun y => ConnectedComponents.coe_eq_coe'
  exact isConnected_iff_connectedSpace.1 (show IsConnected {y : X | ConnectedComponents.mk y =
    .mk x} from h ▸ isConnected_connectedComponent)

/-- **Integration over an orbifold whose points have given weights.**  The components of the space
have orbifold atlases in which the points have these weights, and `J` is the sum of the integrals
over the components. -/
def IsOrbifoldIntegral (weight : X → ℕ) (J : ComplexCohomology X →ₗ[ℂ] ℂ) : Prop :=
  ∃ (D : ConnectedComponents X → ℕ) (chart : ∀ c, {x : X // ConnectedComponents.mk x = c} →
      OrbifoldChart (D c) {x : X // ConnectedComponents.mk x = c})
    (h : ∀ c, IsOrbifoldAtlas (fun x => weight x.1) (chart c)),
    J = ∑ᶠ c, (h c).integral ∘ₗ
      (ComplexCohomology.pullback ⟨Subtype.val, continuous_subtype_val⟩).toLinearMap

/-- **Homeomorphisms that multiply all weights** by a number divide the integral by it. -/
theorem IsOrbifoldIntegral.map [Finite (ConnectedComponents X)] {weight : X → ℕ} {weight' : Y → ℕ}
    {J : ComplexCohomology X →ₗ[ℂ] ℂ} (h : IsOrbifoldIntegral weight J) (E : X ≃ₜ Y) {m : ℕ}
    (hm : m ≠ 0) (hw : ∀ x, weight' (E x) = m * weight x) : IsOrbifoldIntegral weight'
      ((m : ℂ)⁻¹ • J ∘ₗ (ComplexCohomology.pullback (E : C(X, Y))).toLinearMap) := by
  obtain ⟨D, chart, h, rfl⟩ := h
  have : NeZero m := ⟨hm⟩
  let ε : ConnectedComponents X ≃ ConnectedComponents Y :=
    (E.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y => by
      rw [← E.image_symm, image_singleton]
      exact isConnected_singleton).toEquiv
  have key (c : ConnectedComponents Y) : ∃ (D' : ℕ)
      (chart' : {y : Y // ConnectedComponents.mk y = c} →
        OrbifoldChart D' {y : Y // ConnectedComponents.mk y = c})
      (h' : IsOrbifoldAtlas (fun y => weight' y.1) chart'), ∀ x : ComplexCohomology Y,
        h'.integral (ComplexCohomology.pullback ⟨Subtype.val, continuous_subtype_val⟩ x) =
          (m : ℂ)⁻¹ * (h (ε.symm c)).integral
            (ComplexCohomology.pullback ⟨Subtype.val, continuous_subtype_val⟩
              (ComplexCohomology.pullback (E : C(X, Y)) x)) := by
    obtain ⟨c, rfl⟩ := ε.surjective c
    let F : {x : X // ConnectedComponents.mk x = c} ≃ₜ {y : Y // ConnectedComponents.mk y = ε c} :=
      E.subtype fun x => (ε.apply_eq_iff_eq (x := .mk x)).symm
    have hK : Nat.card (Multiplicative (ZMod m)) = m := by simp
    have h' := ((h c).enlarge (Multiplicative (ZMod m))).mapHomeomorph F
    rw [show _ ∘ F.symm = fun y => weight' y.1 from funext (F.surjective.forall.2 fun x => by
      rw [Function.comp_apply, F.symm_apply_apply, hK]
      exact (hw x).symm)] at h'
    refine ⟨_, _, h', fun x => ?_⟩
    have hcomp : ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩
        (F : C({x // ConnectedComponents.mk x = c}, {y // ConnectedComponents.mk y = ε c})) =
          (E : C(X, Y)).comp ⟨Subtype.val, continuous_subtype_val⟩ := rfl
    rw [(h c).integral_mapHomeomorph_enlarge F h', ε.symm_apply_apply, hK, LinearMap.smul_apply,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, smul_eq_mul, ComplexCohomology.pullback,
      AlgebraicTopology.singularCohomologyRingMap_map, hcomp,
      ← AlgebraicTopology.singularCohomologyRingMap_map]
  choose D' chart' h' hh' using key
  refine ⟨D', chart', h', LinearMap.ext fun x => ?_⟩
  have := Fintype.ofFinite (ConnectedComponents X)
  have := Fintype.ofEquiv _ ε
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.sum_apply, Finset.smul_sum, ← ε.symm.sum_comp]
  exact Finset.sum_congr rfl fun c _ => (hh' c x).symm

end StableMappingClass.Moduli
