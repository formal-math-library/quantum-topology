/-
Deformed link structures with one parameter for all components.
-/
import Canon.Lemmas.Hyperbolic.LinkStructure.ConeStructure
import Canon.Lemmas.Hyperbolic.LinkStructure.OfConeManifold

/-!
# One parameter for all components

The deformed hyperbolic structures on the complement of a link with one parameter `a ≠ 0` for all
components are the complete cone manifolds along the link with the cone angle `2π|a|`.

## Main results

* `Hyperbolic.IsDeformedLinkStructure.exists_isConeManifold_const`
* `Hyperbolic.exists_isDeformedLinkStructure_const`
* `Hyperbolic.deformedLinkVolume_const`
-/

open Set Real

noncomputable section

namespace Hyperbolic

/-- Complete cone metrics are carried along homeomorphisms. -/
theorem exists_isConeManifold_of_homeomorph {X Z : Type*} [tX : TopologicalSpace X]
    [tZ : TopologicalSpace Z] (e : X ≃ₜ Z) (m : MetricSpace X)
    (htop : m.toUniformSpace.toTopologicalSpace = tX) (hc : @CompleteSpace _ m.toUniformSpace)
    {Sing : Set X} {α : X → ℝ} (h : @IsConeManifold _ m Sing α) :
    ∃ m' : MetricSpace Z, m'.toUniformSpace.toTopologicalSpace = tZ ∧
      @CompleteSpace _ m'.toUniformSpace ∧ @IsConeManifold _ m' (e '' Sing) (α ∘ e.symm) ∧
        @deformedVolume.metricVolume _ m' = @deformedVolume.metricVolume _ m := by
  subst htop
  let m' : MetricSpace Z := e.symm.isEmbedding.comapMetricSpace e.symm
  let E : X ≃ᵢ Z := IsometryEquiv.mk e.toEquiv (Isometry.of_dist_eq fun x y => by
    show dist (e.symm (e x)) (e.symm (e y)) = dist x y
    rw [e.symm_apply_apply, e.symm_apply_apply])
  have h1 := ConeModel.charts_of_isometryEquiv E ⟨h.1, fun y hy => (h.2 y hy).2⟩
  refine ⟨m', rfl, E.symm.completeSpace, ⟨h1.1, fun z hz => ⟨?_, h1.2 z hz⟩⟩, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hz
    rw [Function.comp_apply, e.symm_apply_apply]
    exact (h.2 x hx).1
  · exact (hausdorffVolume_eq_of_isometryEquiv E 3).symm

section Const

variable {N : Type*} [t : TopologicalSpace N] {L : Set N} {a : ℝ}

/-- With one parameter other than `0` for all components there is no cusp. -/
theorem cusps_const_eq_empty (ha : a ≠ 0) : deformedLinkVolume.cusps L (fun _ => a) = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, h⟩ => ha h

variable [SecondCountableTopology N]

/-- **The completion with one parameter** is a cone metric of the whole space. -/
theorem IsDeformedLinkStructure.exists_isConeManifold_const (ha : a ≠ 0) {m : MetricSpace ↥Lᶜ}
    (h : IsDeformedLinkStructure L (fun _ => a) m) :
    ∃ m' : MetricSpace N, m'.toUniformSpace.toTopologicalSpace = t ∧
      @CompleteSpace N m'.toUniformSpace ∧ @IsConeManifold N m' L (fun _ => 2 * π * |a|) ∧
        @deformedVolume.metricVolume N m' = @deformedVolume.metricVolume _ m := by
  let e : ↥(deformedLinkVolume.cusps L fun _ => a)ᶜ ≃ₜ N :=
    (Homeomorph.setCongr (by rw [cusps_const_eq_empty ha, compl_empty])).trans
      (Homeomorph.Set.univ N)
  obtain ⟨m', h1, h2, -, h3, h4⟩ := h.exists_isConeManifold
  obtain ⟨m₀, h5, h6, h7, h8⟩ := exists_isConeManifold_of_homeomorph e m' h1 h2 h3
  have hS : e '' {y : ↥(deformedLinkVolume.cusps L fun _ => a)ᶜ | (y : N) ∈ L} = L := by
    rw [e.image_eq_preimage_symm]
    rfl
  rw [hS] at h7
  refine ⟨m₀, h5, h6, ⟨h7.1, fun y hy => ?_⟩, h8.trans h4⟩
  have h9 := h7.2 y hy
  have h10 : (deformedLinkVolume.angle L (fun _ => a) ∘ e.symm) y = 2 * π * |a| := dif_pos hy
  rwa [h10] at h9

variable [PathConnectedSpace ↥Lᶜ]

/-- **A cone metric of finite volume** is the completion of a deformed structure with one
parameter. -/
theorem exists_isDeformedLinkStructure_const (hL : IsClosed L) (ha : a ≠ 0) (m : MetricSpace N)
    (htop : m.toUniformSpace.toTopologicalSpace = t) (hc : @CompleteSpace N m.toUniformSpace)
    (hcone : @IsConeManifold N m L fun _ => 2 * π * |a|)
    (hm : @deformedVolume.metricVolume N m < ⊤) :
    ∃ m₀, IsDeformedLinkStructure L (fun _ => a) m₀ ∧
      @deformedVolume.metricVolume _ m₀ = @deformedVolume.metricVolume N m := by
  have hcusps := cusps_const_eq_empty (L := L) ha
  let e : N ≃ₜ ↥(deformedLinkVolume.cusps L fun _ => a)ᶜ :=
    (Homeomorph.Set.univ N).symm.trans (Homeomorph.setCongr (by rw [hcusps, compl_empty]))
  obtain ⟨m', h1, h2, h3, h4⟩ := exists_isConeManifold_of_homeomorph e m htop hc hcone
  have hS : e '' L = {y : ↥(deformedLinkVolume.cusps L fun _ => a)ᶜ | (y : N) ∈ L} := by
    rw [e.image_eq_preimage_symm]
    rfl
  rw [hS] at h3
  have h5 : @IsConeManifold _ m' {y | (y : N) ∈ L} (deformedLinkVolume.angle L fun _ => a) :=
    ⟨h3.1, fun y hy => by
      have h6 : deformedLinkVolume.angle L (fun _ => a) y = 2 * π * |a| := dif_pos hy
      rw [h6]
      exact h3.2 y hy⟩
  obtain ⟨m₀, h6, h7⟩ := exists_isDeformedLinkStructure hL (by rw [hcusps]; exact isClosed_empty)
    m' h1 h2 h5 (h4.trans_lt hm) fun _ _ _ h => (ha h).elim
  exact ⟨m₀, h6, h7.trans h4⟩

/-- **One parameter for all components.** -/
theorem deformedLinkVolume_const (hL : IsClosed L) (ha : a ≠ 0) :
    deformedLinkVolume L (fun _ => a) = deformedVolume L a := by
  rw [deformedVolume, if_neg ha]
  refine le_antisymm (le_iInf fun m => ?_) (le_iInf fun m => ?_)
  · rcases (le_top : @deformedVolume.metricVolume _ m.1 ≤ ⊤).eq_or_lt with hm | hm
    · exact le_top.trans_eq hm.symm
    obtain ⟨m₀, h1, h2⟩ :=
      exists_isDeformedLinkStructure_const hL ha m.1 m.2.1 m.2.2.1 m.2.2.2 hm
    exact iInf_le_of_le ⟨m₀, h1⟩ h2.le
  · obtain ⟨m₀, h1, h2, h3, h4⟩ := m.2.exists_isConeManifold_const ha
    exact iInf_le_of_le ⟨m₀, h1, h2, h3⟩ h4.le

end Const

end Hyperbolic
