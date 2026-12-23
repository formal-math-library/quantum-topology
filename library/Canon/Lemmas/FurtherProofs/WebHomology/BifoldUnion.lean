/-
Orbifolds of a web which are parts of two given ones.
-/
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.FurtherProofs.WebHomology.GluedOrbifold

/-!
# Unions of orbifolds of webs

A 3-manifold is the union of two open sets.  On each of them let it be the orbifold of a web, and
let the sets meet off the webs.  Then the manifold is the orbifold of both webs together.

## Main result

* `FurtherProofs.WebHomology.exists_isBifold_union`
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace TightWeb

private theorem mem_union_iff {α : Type*} {O O' K K' : Set α} (h : Disjoint (O ∩ O') K') {x : α}
    (hx : x ∈ O) : x ∈ O ∩ K ∪ O' ∩ K' ↔ x ∈ K :=
  ⟨fun h1 => h1.elim And.right fun h2 => (h.notMem_of_mem_left ⟨hx, h2.1⟩ h2.2).elim,
    fun h1 => .inl ⟨hx, h1⟩⟩

section

variable {N₁ N₂ : Type*} [TopologicalSpace N₁] [ChartedSpace Space N₁] [OrbifoldSpace (𝓡 3) N₁]
  [TopologicalSpace N₂] [ChartedSpace Space N₂] [OrbifoldSpace (𝓡 3) N₂] {K₁ V₁ : Set N₁}
  {K₂ V₂ : Set N₂}

/-- The vertices lie on the web. -/
private theorem IsBifold.subset (h : IsBifold K₁ V₁) : V₁ ⊆ K₁ := fun v hv => by
  rw [← proj_lift (I := 𝓡 3) v] at hv
  obtain ⟨f, b, hf, -, hb, hfb⟩ := h.exists_vertex hv
  have h0 : vertexMap 0 = 0 := norm_eq_zero.1 (by simp [norm_vertexMap])
  have h1 : b 0 = v := by rw [← h0, ← hfb.self_of_nhds, hf, proj_lift]
  have h2 : (0 : Space) ∈ b ⁻¹' K₁ :=
    hb.preimage_web ▸ mem_tripod_iff_exists.2 ⟨0, 0, le_rfl, (zero_smul _ _).symm⟩
  exact h1 ▸ h2

/-- Off the webs diffeomorphisms of the manifolds lift to the orbifolds. -/
private theorem exists_isLift (h₁ : IsBifold K₁ V₁) (h₂ : IsBifold K₂ V₂)
    {j : OpenPartialHomeomorph N₂ N₁} {x : N₂} (hx : x ∈ j.source)
    (hj : _root_.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j x) (hx₂ : x ∉ K₂) (hx₁ : j x ∉ K₁) :
    ∃ e, IsLift (I := 𝓡 3) (I' := 𝓡 3) j x e := by
  obtain ⟨u, rfl⟩ : ∃ u : Cover (𝓡 3) N₂, proj u = x := ⟨_, proj_lift x⟩
  obtain ⟨w, hw⟩ : ∃ w : Cover (𝓡 3) N₁, proj w = j (proj u) := ⟨_, proj_lift _⟩
  rw [← hw] at hx₁
  have h3 := h₁.isLocalDiffeomorphAt hx₁
  have h4 : h3.localInverse (proj w) = w := h3.localInverse_eventuallyEq_left.self_of_nhds
  have h5 : Tendsto (fun z => j (proj z)) (𝓝 u) (𝓝 (proj w)) :=
    hw ▸ (j.continuousAt hx).comp continuous_proj.continuousAt
  have h6 : Tendsto (fun z => h3.localInverse (j (proj z))) (𝓝 u) (𝓝 w) := by
    have h7 := h3.localInverse_isLocalDiffeomorphAt.contMDiffAt.continuousAt.tendsto.comp h5
    rwa [h4] at h7
  have h7 : _root_.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h3.localInverse (j (proj u)) :=
    hw ▸ h3.localInverse_isLocalDiffeomorphAt
  refine exists_isLift_proj (g := h3.localInverse ∘ j ∘ proj) hx
    (.comp _ _ (.comp _ _ (h₂.isLocalDiffeomorphAt hx₂) hj) h7) ?_
  filter_upwards [h5.eventually h3.localInverse_eventuallyEq_right,
    isOpen_regular.eventually_mem ((h₂.mem_regular_iff u).2 hx₂),
    h6.eventually_mem (isOpen_regular.mem_nhds ((h₁.mem_regular_iff w).2 hx₁))] with z hz hz₂ hz₁
    using ⟨hz, iff_of_true hz₁ hz₂⟩

end

/-- **Unions of orbifolds of webs.**  The orbifold of the new web is a copy `M` of the manifold. -/
theorem exists_isBifold_union {N N₁ N₂ : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N] (o : Manifold.Orientation (𝓡 3) N)
    [TopologicalSpace N₁] [ChartedSpace Space N₁] [IsManifold (𝓡 3) ∞ N₁] [OrbifoldSpace (𝓡 3) N₁]
    [TopologicalSpace N₂] [ChartedSpace Space N₂] [IsManifold (𝓡 3) ∞ N₂] [OrbifoldSpace (𝓡 3) N₂]
    (g₁ : N₁ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (g₂ : N₂ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) {K₁ V₁ K₂ V₂ O₁ O₂ : Set N}
    (h₁ : IsBifold (g₁ ⁻¹' K₁) (g₁ ⁻¹' V₁)) (h₂ : IsBifold (g₂ ⁻¹' K₂) (g₂ ⁻¹' V₂))
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hO : O₁ ∪ O₂ = univ) (hne₁ : O₁.Nonempty)
    (hne₂ : O₂.Nonempty) (hK₁ : Disjoint (O₁ ∩ O₂) K₁) (hK₂ : Disjoint (O₁ ∩ O₂) K₂) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace Space M) (_ : IsManifold (𝓡 3) ∞ M)
      (_ : OrbifoldSpace (𝓡 3) M) (g : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N),
      IsBifold (g ⁻¹' (O₁ ∩ K₁ ∪ O₂ ∩ K₂)) (g ⁻¹' (O₁ ∩ V₁ ∪ O₂ ∩ V₂)) ∧
      (∀ x, g x ∈ O₁ → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) (fun x => g₁.symm (g x)) x) ∧
      ∀ x, g x ∈ O₂ → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) (fun x => g₂.symm (g x)) x := by
  have := g₁.toHomeomorph.symm.t2Space
  have := g₂.toHomeomorph.symm.t2Space
  have key {N' : Type} [TopologicalSpace N'] [ChartedSpace Space N'] [IsManifold (𝓡 3) ∞ N']
      (g : N' ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) : ∃ o' : Manifold.Orientation (𝓡 3) N', o'.Preserves o g :=
    ⟨_, Manifold.Orientation.preserves_comap o g (g.contMDiff.of_le (by simp)) fun x =>
      ((g.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective⟩
  obtain ⟨o₁, ho₁⟩ := key g₁
  obtain ⟨o₂, ho₂⟩ := key g₂
  obtain ⟨T₁, hT₁⟩ := h₁.exists_isOver o₁
  obtain ⟨T₂, hT₂⟩ := h₂.exists_isOver o₂
  let a₁ := g₁.toHomeomorph.toOpenPartialHomeomorph.restrOpen _ (hO₁.preimage g₁.continuous)
  let a₂ := g₂.toHomeomorph.toOpenPartialHomeomorph.restrOpen _ (hO₂.preimage g₂.continuous)
  have hj {x : N₂} : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (a₂.trans a₁.symm) x :=
    (g₂.trans g₁.symm).contMDiff.contMDiffAt
  have hp : T₂.IsPositive T₁ (a₂.trans a₁.symm) := by
    refine hT₂.isPositive_of_isLift hT₁
      (fun y hy => (h₂.isLocalDiffeomorphAt ((h₂.mem_regular_iff y).1 hy)).mdifferentiableAt
        (by simp))
      (fun y hy => (h₁.isLocalDiffeomorphAt ((h₁.mem_regular_iff y).1 hy)).mdifferentiableAt
        (by simp))
      (fun y _ hy => ⟨hj.mdifferentiableAt (by simp), ?_⟩) fun x hx => ?_
    · exact (ho₁ _).of_comp_left ((ho₂ _).congr_of_eventuallyEq
        (.of_forall fun z => (g₁.apply_symm_apply (g₂ z)).symm)) (g₁.mdifferentiable (by simp) _)
          (hj.mdifferentiableAt (by simp))
    · have hx1 : g₁ (g₁.symm (g₂ x)) ∈ O₁ := hx.2.2
      have hx2 : g₁ (g₁.symm (g₂ x)) ∈ O₂ := (g₁.apply_symm_apply (g₂ x)).symm ▸ hx.1.2
      refine exists_isLift h₁ h₂ hx ((g₂.trans g₁.symm).isLocalDiffeomorph x)
        (hK₂.notMem_of_mem_left ?_) (hK₁.notMem_of_mem_left ⟨hx1, hx2⟩)
      exact g₁.apply_symm_apply (g₂ x) ▸ ⟨hx1, hx2⟩
  have hm₁ {y : N} (hy : y ∈ O₁) : y ∈ a₁.target :=
    ⟨mem_univ _, ((g₁.apply_symm_apply y).symm ▸ hy : g₁ (g₁.symm y) ∈ O₁)⟩
  have hm₂ {y : N} (hy : y ∈ O₂) : y ∈ a₂.target :=
    ⟨mem_univ _, ((g₂.apply_symm_apply y).symm ▸ hy : g₂ (g₂.symm y) ∈ O₂)⟩
  obtain ⟨O₀, T₀, h3, h4⟩ := MetricFrame.exists_union (a := a₁) (a' := a₂)
    ⟨_, a₁.map_target (hm₁ hne₁.some_mem)⟩ ⟨_, a₂.map_target (hm₂ hne₂.some_mem)⟩
    (eq_univ_of_forall fun y => (hO.ge (mem_univ y)).imp hm₁ hm₂) hp
  refine ⟨N, _, _, inferInstance, O₀, .refl (𝓡 3) N ∞, .of_forall fun y => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · obtain hy | hy := hO.ge (mem_univ y)
    · refine ⟨N₁, _, _, _, _, _, g₁, g₁.symm y, h₁, g₁.apply_symm_apply y, ?_,
        g₁.isLocalDiffeomorph _, ?_⟩
      · exact (h3 _ (a₁.map_target (hm₁ hy))).choose_spec.1.isLocalDiffeomorphAt
      · filter_upwards [a₁.open_source.mem_nhds (a₁.map_target (hm₁ hy))] with z hz
        exact ⟨mem_union_iff hK₂ hz.2, mem_union_iff (hK₂.mono_right
          (g₂.surjective.preimage_subset_preimage_iff.1 h₂.subset)) hz.2⟩
    · refine ⟨N₂, _, _, _, _, _, g₂, g₂.symm y, h₂, g₂.apply_symm_apply y, ?_,
        g₂.isLocalDiffeomorph _, ?_⟩
      · exact (h4 _ (a₂.map_target (hm₂ hy))).choose_spec.1.isLocalDiffeomorphAt
      · filter_upwards [a₂.open_source.mem_nhds (a₂.map_target (hm₂ hy))] with z hz
        rw [inter_comm] at hK₁
        rw [union_comm, union_comm (O₁ ∩ V₁)]
        exact ⟨mem_union_iff hK₁ hz.2, mem_union_iff (hK₁.mono_right
          (g₁.surjective.preimage_subset_preimage_iff.1 h₁.subset)) hz.2⟩
  · exact (h3.symm x (hm₁ hx)).choose_spec.1.isLocalDiffeomorphAt
  · exact (h4.symm x (hm₂ hx)).choose_spec.1.isLocalDiffeomorphAt

end FurtherProofs.WebHomology
