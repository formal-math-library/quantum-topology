/-
Slice charts at representations with minimal infinitesimal centraliser, stabiliser allowed.
-/
import Canon.Lemmas.Goldman.Ergodicity.Stabiliser
import Canon.Lemmas.Goldman.Symplectic.QuotientManifold

/-!
# Slice charts

At a representation whose infinitesimal centraliser is the centre, the slice of a parametrisation
gives a family over an open set of the dimension of the space of classes: smooth families through
its classes lift to it, its points are separated by the conjugations near `1`, which fix them only
when central, and the classes of its open subsets are open.  The action need not be free.

## Main results

* `Goldman.exists_sliceChart`: the slice chart.
-/

open Set Filter Function LieGroup.ChartCalculus TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g : ℕ}
  (e : π ≃* SurfaceGroup g) (B : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)

include e B hB hsym hnd in
/-- **The slice chart** at a representation with minimal infinitesimal centraliser. -/
theorem exists_sliceChart {φ : π →* G}
    (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) :
    ∃ (D : Set (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))))
      (σ : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) → (π →* G)),
      IsOpen D ∧ 0 ∈ D ∧ σ 0 = φ ∧
      (∀ q ∈ D, σ q ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) ∧
      (∀ q ∈ D, ∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))) 𝓘(ℝ, E) ∞
        (fun z => σ z γ) q) ∧
      (∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (ρ : P → (π →* G)) (y : P),
        (∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun w => ρ w γ) y) →
          ∀ q ∈ D, ∀ k : G, conjHom k (ρ y) = σ q →
            ∃ (s : P → EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))) (κ : P → G),
              ContDiffAt ℝ ∞ s y ∧ s y = q ∧ ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ κ y ∧ κ y = 1 ∧
              ∀ᶠ w in 𝓝 y, s w ∈ D ∧ conjHom (κ w * k) (ρ w) = σ (s w) ∧ ContinuousAt κ w) ∧
      (∃ N ∈ 𝓝 (1 : G), ∀ k ∈ N, ∀ q ∈ D, ∀ q' ∈ D, conjHom k (σ q) = σ q' →
        q = q' ∧ k ∈ Subgroup.center G) ∧
      ∀ O ⊆ D, IsOpen O →
        IsOpen[homTopology π G] {ρ : π →* G | ∃ k, ∃ q ∈ O, conjHom k (σ q) = ρ} := by
  let _ := homTopology π G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (centerSubmodule 𝓘(ℝ, E) G)
  obtain ⟨n, V, ρ₀, x, hψ, hx, hW, -, -⟩ := exists_localParametrization e B hB hsym hnd φ hφ
  set ψ : V → (π →* G) := fun y => ρ₀ y with hψdef
  have hn := finrank_param_add e hφ B hB hsym hnd hψ x hx
  obtain ⟨Q, F, hdim, hF0, -, -, hFsymm, hF⟩ := exists_slice e hφ hψ x hx hC
  have hCd : Module.finrank ℝ (centerSubmodule 𝓘(ℝ, E) G) + Module.finrank ℝ C =
      Module.finrank ℝ E :=
    Submodule.finrank_add_eq_of_isCompl hC
  let L : Q ≃L[ℝ] EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace_fin, orbitSpaceDim]; omega)
  let pt : Q → EuclideanSpace ℝ (Fin n) := fun q => (x : EuclideanSpace ℝ (Fin n)) + q
  have hpt : Continuous pt := continuous_const.add continuous_subtype_val
  obtain ⟨NC, hNC, NQ, hNQ, hNsub⟩ := mem_nhds_prod_iff.1 (F.open_source.mem_nhds hF0)
  let D₀ : Set Q := interior NQ ∩ (fun q => ((0 : C), q)) ⁻¹' F.source ∩ pt ⁻¹' V
  have hD₀ : IsOpen D₀ := (isOpen_interior.inter
    (F.open_source.preimage (continuous_const.prodMk continuous_id))).inter (V.isOpen.preimage hpt)
  have hD₀0 : (0 : Q) ∈ D₀ := ⟨⟨mem_interior_iff_mem_nhds.2 hNQ, hF0⟩,
    show pt 0 ∈ (V : Set (EuclideanSpace ℝ (Fin n))) by simp [pt]⟩
  have hF0q : ∀ q ∈ D₀, F (0, q) = pt q := fun q hq => (hF (0, q) hq.1.2).2.2.2 rfl
  let σ : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) → (π →* G) := fun z =>
    extendParam ψ (pt (L.symm z))
  have hsm : ∀ q ∈ L.symm ⁻¹' D₀, ∀ γ,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))) 𝓘(ℝ, E) ∞
        (fun z => σ z γ) q := fun q hq γ =>
    (hψ.contMDiffAt_extendParam γ ⟨pt (L.symm q), hq.2⟩).comp q (f := fun z => pt (L.symm z))
      (contDiff_const.add (Q.subtypeL.contDiff.comp L.symm.contDiff)).contDiffAt.contMDiffAt
  refine ⟨L.symm ⁻¹' D₀, σ, hD₀.preimage L.symm.continuous, by simpa using hD₀0, ?_,
    fun q hq => ?_, hsm, @fun P _ _ ρ y hρ q hq k hk => ?_, ?_, fun O hO hOo => ?_⟩
  · show extendParam ψ (pt (L.symm 0)) = φ
    rw [map_zero, show pt 0 = x by simp [pt], extendParam_coe]
    exact hx
  · show extendParam ψ (pt (L.symm q)) ∈ _
    rw [show pt (L.symm q) = ((⟨pt (L.symm q), hq.2⟩ : V) : EuclideanSpace ℝ (Fin n)) from rfl,
      extendParam_coe]
    exact hW _
  · have hρ' : ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun w => conjHom k (ρ w) γ) y := fun γ =>
      (contMDiffAt_const.mul (hρ γ)).mul contMDiffAt_const
    obtain ⟨τ, hτ, hτy, hτev⟩ := hψ.exists_contDiffAt_factor e (ρ := fun w => conjHom k (ρ w))
      hρ' ⟨pt (L.symm q), hq.2⟩ (hk.trans (extendParam_coe ψ ⟨_, hq.2⟩))
    replace hτy : τ y = pt (L.symm q) := hτy
    have htgt : τ y ∈ F.target := by
      rw [hτy, ← hF0q _ hq]
      exact F.map_source hq.1.2
    have hsymm : F.symm (τ y) = (0, L.symm q) := by
      rw [hτy, ← hF0q _ hq, F.left_inv hq.1.2]
    have hFτ : ContDiffAt ℝ ∞ (fun w => F.symm (τ w)) y := (hFsymm _ htgt).comp y hτ
    obtain ⟨hts, ht0, -⟩ := rightLogDeriv_transversal (G := G) C
    refine ⟨fun w => L (F.symm (τ w)).2, fun w => (transversal E C (F.symm (τ w)).1)⁻¹,
      L.contDiff.contDiffAt.comp y (contDiff_snd.contDiffAt.comp y hFτ), by simp [hsymm], ?_,
      by simp [hsymm, ht0], ?_⟩
    · refine (ContMDiffAt.comp (I' := 𝓘(ℝ, C)) y (g := transversal E (G := G) C)
        (f := fun w => (F.symm (τ w)).1) ?_ ?_).inv
      · rw [hsymm]
        exact hts.self_of_nhds
      · exact (contDiff_fst.contDiffAt.comp y hFτ).contMDiffAt
    · have hw : ∀ᶠ w in 𝓝 y, τ w ∈ F.target ∧ (F.symm (τ w)).2 ∈ D₀ :=
        Eventually.and (hτ.continuousAt.preimage_mem_nhds (F.open_target.mem_nhds htgt))
          ((continuousAt_snd.comp hFτ.continuousAt).preimage_mem_nhds
            (hD₀.mem_nhds (by rw [comp_apply, hsymm]; exact hq)))
      have hcl : ∀ᶠ w in 𝓝 y, ContinuousAt (fun w => (F.symm (τ w)).1) w :=
        ((hFτ.of_le (m := 1) (by simp)).eventually (by simp)).mono fun w h =>
          continuousAt_fst.comp h.continuousAt
      have htw : ∀ᶠ w in 𝓝 y,
          ContMDiffAt 𝓘(ℝ, C) 𝓘(ℝ, E) ∞ (transversal E (G := G) C) (F.symm (τ w)).1 := by
        have h : Tendsto (fun w => (F.symm (τ w)).1) (𝓝 y) (𝓝 0) := by
          simpa [ContinuousAt, hsymm] using hcl.self_of_nhds
        exact h.eventually hts
      filter_upwards [hw, hτev, hcl, htw] with w hw hw' hwc hwt
      obtain ⟨-, -, heq, -⟩ := hF _ (F.map_target hw.1)
      rw [F.right_inv hw.1, hw'.2] at heq
      refine ⟨by simpa using hw.2, ?_, (ContinuousAt.comp (g := transversal E (G := G) C)
        (f := fun w => (F.symm (τ w)).1) hwt.continuousAt hwc).inv⟩
      show _ = extendParam ψ (pt (L.symm (L (F.symm (τ w)).2)))
      rw [L.symm_apply_apply, conjHom_mul, heq, ← conjHom_mul, inv_mul_cancel, conjHom_one]
  · obtain ⟨-, ht0, -⟩ := rightLogDeriv_transversal (G := G) C
    obtain ⟨U, hU, hUo, h1U⟩ := mem_nhds_iff.1 (eventually_mem_center_of_conjHom_eq hφ)
    have hcont : Tendsto (fun p : C × G => (transversal E C p.1)⁻¹ * p.2)
        (𝓝 ((0 : C), (1 : G))) (𝓝 1) := by
      have h : ContinuousAt (fun p : C × G => (transversal E C p.1)⁻¹ * p.2) (0, 1) :=
        (ContinuousAt.comp (g := transversal E (G := G) C) (f := Prod.fst) (x := ((0 : C), (1 : G)))
          (rightLogDeriv_transversal (G := G) C).1.self_of_nhds.continuousAt
          continuousAt_fst).inv.mul continuousAt_snd
      simpa [ContinuousAt, ht0] using h
    obtain ⟨M₁, hM₁, M₂, hM₂, hM⟩ := mem_nhds_prod_iff.1 (hcont (hUo.mem_nhds h1U))
    refine ⟨_, inter_mem (exists_eventually_eq_transversal_mul e hφ hC (inter_mem hNC hM₁)) hM₂,
      fun k ⟨⟨c, hc, z, hz, hkc⟩, hkM⟩ q hq q' hq' h => ?_⟩
    have hzc : z ∈ Subgroup.center G := by
      refine hU ?_ hz
      have := @hM (c, k) ⟨hc.2, hkM⟩
      simpa [hkc] using this
    rw [hkc, conjHom_mul, conjHom_eq_self_iff.2 fun γ =>
      (Subgroup.mem_center_iff.1 hzc (σ q γ)).symm] at h
    have hcq : (c, L.symm q) ∈ F.source := hNsub ⟨hc.1, interior_subset hq.1.1⟩
    obtain ⟨-, hFV, heq, -⟩ := hF _ hcq
    have hFeq : F (c, L.symm q) = pt (L.symm q') :=
      congrArg Subtype.val ((@Topology.IsEmbedding.injective _ _ _ (homTopology π G) _
        hψ.isEmbedding) ((extendParam_coe ψ ⟨_, hFV⟩).symm.trans
          ((heq.trans h).trans (extendParam_coe ψ ⟨_, hq'.2⟩))))
    have hpair := F.injOn hcq hq'.1.2 (hFeq.trans (hF0q _ hq').symm)
    refine ⟨L.symm.injective (congrArg Prod.snd hpair), ?_⟩
    have hc0 : c = 0 := congrArg Prod.fst hpair
    rwa [hkc, hc0, ht0, one_mul]
  · let T : Set V := Subtype.val ⁻¹' (F '' (F.source ∩ Prod.snd ⁻¹' (D₀ ∩ L ⁻¹' O)))
    have hT : IsOpen T := (F.isOpen_image_of_subset_source
      (F.open_source.inter ((hD₀.inter (hOo.preimage L.continuous)).preimage continuous_snd))
      fun y hy => hy.1).preimage continuous_subtype_val
    have hemb : Topology.IsOpenEmbedding ψ := ⟨hψ.isEmbedding, hψ.isOpen_range⟩
    have heq : {ρ : π →* G | ∃ k, ∃ q ∈ O, conjHom k (σ q) = ρ} =
        ⋃ k : G, conjHom k ⁻¹' (ψ '' T) := by
      ext ρ
      simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, mem_image]
      constructor
      · rintro ⟨k, q, hq, rfl⟩
        refine ⟨k⁻¹, ⟨pt (L.symm q), (hO hq).2⟩, ⟨(0, L.symm q), ⟨(hO hq).1.2, hO hq,
          show L (L.symm q) ∈ O by simpa using hq⟩, hF0q _ (hO hq)⟩, ?_⟩
        rw [← conjHom_mul, inv_mul_cancel, conjHom_one]
        exact (extendParam_coe ψ ⟨_, (hO hq).2⟩).symm
      · rintro ⟨k, v, ⟨w, ⟨hw, hwD, hwO⟩, hwv⟩, hv⟩
        refine ⟨k⁻¹ * transversal E C w.1, L w.2, hwO, ?_⟩
        have h1 := (hF w hw).2.2.1
        rw [hwv, extendParam_coe] at h1
        show conjHom _ (extendParam ψ (pt (L.symm (L w.2)))) = ρ
        rw [L.symm_apply_apply, conjHom_mul, ← h1, hv, ← conjHom_mul, inv_mul_cancel,
          conjHom_one]
    rw [heq]
    exact isOpen_iUnion fun k => (hemb.isOpenMap _ hT).preimage (continuous_conjHom k)

end Goldman
