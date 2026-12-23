/-
Representations whose centraliser has the dimension of the centre.
-/
import Canon.Goldman.RepresentationSpace
import Canon.Lemmas.LieGroup.ExponentialMap
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Representations whose centraliser has the dimension of the centre

For a representation `φ` of a group in a Lie group `G` let `Z(φ)` be the centraliser of its image
and `Z(G)` the centre.  The infinitesimal centraliser of `φ` is the Lie algebra of the centre
exactly when the Lie group `Z(φ) ⧸ Z(G)` has dimension zero, that is when it is discrete.

## Main results

* `Goldman.mem_minimalInfinitesimalCentralizer_iff_discreteTopology`
-/

open Set Filter LieGroup
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {π : Type*} [Group π]

variable (I) in
/-- The infinitesimal centraliser is minimal exactly when the elements near `1` that commute with
the representation are central. -/
theorem mem_minimalInfinitesimalCentralizer_iff_eventually (φ : π →* G) :
    φ ∈ minimalInfinitesimalCentralizer I G π ↔
      ∀ᶠ k in 𝓝 (1 : G), (∀ γ, Commute (φ γ) k) → k ∈ Subgroup.center G := by
  obtain ⟨e, hs, he0, he⟩ := exists_exponentialMap I G
  let A : G → E →L[ℝ] E := adjoint I G
  refine ⟨fun h => ?_, fun h (X : E) => ⟨fun hX g => ?_, fun hX γ => hX _⟩⟩
  · obtain ⟨t, ht⟩ := Finset.exists_inf_le fun γ : π =>
      LinearMap.eqLocus (A (φ γ)).toLinearMap LinearMap.id
    obtain ⟨Φ, hΦ0, hΦ⟩ := isLocalDiffeomorphAt_exponentialMap he0 he hs
    have h1 : (1 : G) ∈ Φ.target := by
      rw [← he0, hΦ hΦ0]
      exact Φ.map_source hΦ0
    have hsymm : Φ.symm 1 = 0 := by
      rw [← he0, hΦ hΦ0]
      exact Φ.left_inv hΦ0
    have hN : ∀ᶠ X in 𝓝 (0 : E), ∀ γ ∈ t, A (φ γ) X ∈ Φ.source :=
      (Finset.eventually_all t).2 fun γ _ => (A (φ γ)).continuous.continuousAt.eventually_mem
        (Φ.open_source.mem_nhds ((map_zero (A (φ γ))).symm ▸ hΦ0))
    have hc : Tendsto Φ.symm (𝓝 1) (𝓝 0) := hsymm ▸
      (Φ.contMDiffOn_invFun.continuousOn.continuousAt (Φ.open_target.mem_nhds h1)).tendsto
    filter_upwards [hc.eventually hN, Φ.open_target.mem_nhds h1] with k hk hkt hcomm
    have hsk : Φ.symm k ∈ Φ.source := Φ.map_target hkt
    have hek : e (Φ.symm k) = k := (hΦ hsk).trans (Φ.right_inv hkt)
    have hfix : ∀ γ ∈ t, A (φ γ) (Φ.symm k) = Φ.symm k := fun γ hγ => by
      refine Φ.injOn (hk γ hγ) hsk ?_
      rw [← hΦ (hk γ hγ), ← hΦ hsk, hek]
      refine (conj_exponentialMap he0 he (φ γ) (Φ.symm k)).symm.trans ?_
      rw [hek, (hcomm γ).eq, mul_inv_cancel_right]
    have hall : ∀ γ, A (φ γ) (Φ.symm k) = Φ.symm k := fun γ =>
      ht γ ((Submodule.mem_finsetInf).2 fun γ hγ => hfix γ hγ)
    refine Subgroup.mem_center_iff.2 fun g => ?_
    have h2 := commute_exponentialMap he0 he ((h (Φ.symm k)).1 hall g) 1
    rwa [one_smul, hek] at h2
  · refine adjoint_apply_eq_of_eventually_commute he0 he ?_
    have hc : Tendsto (fun t : ℝ => e (t • X)) (𝓝 0) (𝓝 1) :=
      (hs.continuous.comp (continuous_id.smul continuous_const)).tendsto' _ _ (by simp [he0])
    filter_upwards [hc.eventually h] with t ht
    exact Subgroup.mem_center_iff.1 (ht fun γ => commute_exponentialMap he0 he (hX γ) t) g

variable (I) in
/-- **Minimal centralisers.**  The infinitesimal centraliser of a representation `φ` is the Lie
algebra of the centre of `G` exactly when `Z(φ) ⧸ Z(G)` has dimension zero: it is discrete. -/
theorem mem_minimalInfinitesimalCentralizer_iff_discreteTopology (φ : π →* G) :
    φ ∈ minimalInfinitesimalCentralizer I G π ↔
      DiscreteTopology (Subgroup.centralizer (range φ) ⧸
        (Subgroup.center G).subgroupOf (Subgroup.centralizer (range φ))) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  rw [mem_minimalInfinitesimalCentralizer_iff_eventually I, QuotientGroup.discreteTopology_iff]
  have hC : ∀ k, k ∈ Subgroup.centralizer (range φ) ↔ ∀ γ, Commute (φ γ) k := fun k => by
    rw [Subgroup.mem_centralizer_iff, forall_mem_range]
    rfl
  refine ⟨fun h => Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_, fun h => ?_⟩
  · rw [nhds_subtype_eq_comap]
    exact ⟨_, h, fun k hk => Subgroup.mem_subgroupOf.2 (hk ((hC _).1 k.2))⟩
  · have h1 := h.mem_nhds (one_mem _)
    rw [nhds_subtype_eq_comap] at h1
    obtain ⟨t, ht, hts⟩ := h1
    filter_upwards [ht] with k hk hkC
    exact hts (a := ⟨k, (hC k).2 hkC⟩) hk

end Goldman
