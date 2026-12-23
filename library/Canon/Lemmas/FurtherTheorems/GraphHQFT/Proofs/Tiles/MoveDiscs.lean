/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.DiscPush
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Surface.Homogeneous

/-!
# Finitely many discs of a surface moved to others

In a closed oriented surface finitely many disjoint parametrised discs are carried to as many
others by a homeomorphism, if corresponding discs lie in one component and their centres are
smooth, with one orientation.

## Main results

* `FurtherTheorems.GraphHQFT.exists_homeomorph_transplants`: homeomorphisms of disjoint discs.
* `FurtherTheorems.GraphHQFT.exists_homeomorph_discs`: discs moved to others.
-/

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open Surface (transplantHomeomorph transplantHomeomorph_apply transplantHomeomorph_of_notMem)

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- Homeomorphisms of the plane with compact supports, read in disjoint discs of a space, make one
homeomorphism. -/
theorem exists_homeomorph_transplants {E M ι : Type*} [TopologicalSpace E] [TopologicalSpace M]
    [T2Space M] [Finite ι] {m : ι → E → M} (hm : ∀ i, IsOpenEmbedding (m i))
    (hd : Pairwise fun i j => Disjoint (range (m i)) (range (m j))) (ψ : ι → E ≃ₜ E)
    {K : ι → Set E} (hK : ∀ i, IsCompact (K i)) (hψ : ∀ i, ∀ x ∉ K i, ψ i x = x) :
    ∃ H : M ≃ₜ M, ∀ i x, H (m i x) = m i (ψ i x) := by
  classical
  cases nonempty_fintype ι
  suffices key : ∀ s : Finset ι, ∃ H : M ≃ₜ M, (∀ i ∈ s, ∀ x, H (m i x) = m i (ψ i x)) ∧
      ∀ i ∉ s, ∀ x, H (m i x) = m i x by
    obtain ⟨H, h, -⟩ := key Finset.univ
    exact ⟨H, fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl M, by simp, fun _ _ _ => rfl⟩
  | @insert a s ha ih =>
    obtain ⟨H, h, h'⟩ := ih
    have hfix : ∀ i, i ≠ a → ∀ x, transplantHomeomorph (hm a) (ψ a) (hK a) (hψ a) (m i x) = m i x :=
      fun i hi x => transplantHomeomorph_of_notMem _ _ _ _ fun hx =>
        disjoint_left.1 (hd hi) (mem_range_self x) (image_subset_range _ _ hx)
    refine ⟨H.trans (transplantHomeomorph (hm a) (ψ a) (hK a) (hψ a)), fun i hi x => ?_,
      fun i hi x => ?_⟩
    · rw [Homeomorph.trans_apply]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [h' i ha, transplantHomeomorph_apply]
      · rw [h i hi, hfix i fun e => ha (e ▸ hi)]
    · rw [Finset.mem_insert, not_or] at hi
      rw [Homeomorph.trans_apply, h' i hi.2, hfix i hi.1]

/-- Scaling of the unit disc, extended with compact support. -/
theorem exists_homeomorph_smul {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) (K : Set _),
      IsCompact K ∧ (∀ x ∉ K, ψ x = x) ∧ ∀ x ∈ closedBall 0 1, ψ x = δ • x := by
  obtain ⟨g, K, hK, hg, h⟩ :=
    Manifold.exists_compactlySupported_diffeomorph_eqOn_ball (n := 2) (f := fun v => δ • v)
      isOpen_univ (subset_univ _) (contDiff_id.const_smul δ).contDiffOn
      (smul_right_injective _ hδ.ne').injOn
      (fun x _ => by
        rw [show fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 2) => δ • v) x =
          δ • ContinuousLinearMap.id ℝ _ from
          ((hasFDerivAt_id x).const_smul δ).fderiv]
        exact ⟨smul_right_injective _ hδ.ne', fun y => ⟨δ⁻¹ • y, smul_inv_smul₀ hδ.ne' y⟩⟩)
      (by
        rw [show fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 2) => δ • v) 0 =
          δ • ContinuousLinearMap.id ℝ _ from ((hasFDerivAt_id _).const_smul δ).fderiv]
        simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
          ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one]
        exact pow_pos hδ _)
  exact ⟨g.toHomeomorph, K, hK, hg, h⟩

/-- A germ of a disc is smooth on the contraction of the plane onto every small ball. -/
theorem eventually_contMDiff_comp_univBall {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {m : EuclideanSpace ℝ (Fin 2) → S} (hm : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ m 0) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ContMDiff (𝓡 2) (𝓡 2) ∞ (m ∘ OpenPartialHomeomorph.univBall 0 ρ) := by
  obtain ⟨Φ, h0, hΦ⟩ := hm
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Φ.open_source 0 h0
  filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ
  have hs : ContMDiffOn (𝓡 2) (𝓡 2) ∞ m Φ.source := Φ.contMDiffOn_toFun.congr hΦ
  refine fun x => (hs.contMDiffAt (Φ.open_source.mem_nhds (hball ?_))).comp x
    (OpenPartialHomeomorph.contDiff_univBall.contMDiff x)
  have := (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) ρ).map_source
    (x := x) (by simp)
  rw [OpenPartialHomeomorph.univBall_target _ hρ.1] at this
  exact ball_subset_ball hρ.2.le this

variable {S ι : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [Finite ι] {o : Manifold.Orientation (𝓡 2) S}
  {m T : ι → EuclideanSpace ℝ (Fin 2) → S}

/-- Germs of discs in any components are carried to others. -/
theorem exists_homeomorph_germs (hm : ∀ i, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (m i) 0)
    (hT : ∀ i, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (T i) 0)
    (ho : ∀ i, ∃ a, (Manifold.Orientation.ofModel (𝓡 2) a).PreservesAt o (m i) 0 ∧
      (Manifold.Orientation.ofModel (𝓡 2) a).PreservesAt o (T i) 0)
    (hmi : Injective fun i => m i 0) (hTi : Injective fun i => T i 0)
    (hc : ∀ i, T i 0 ∈ connectedComponent (m i 0)) :
    ∃ H : S ≃ₜ S, ∀ i, ∀ᶠ v in 𝓝 0, H (m i v) = T i v := by
  choose a ham haT using ho
  have : LocallyConnectedSpace S :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨ρ, hρm, hρT, hρ⟩ := ((eventually_all.2 fun i => eventually_contMDiff_comp_univBall
    (hm i)).and ((eventually_all.2 fun i => eventually_contMDiff_comp_univBall
      (hT i)).and self_mem_nhdsWithin)).exists
  set u := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) ρ with hu
  have hu0 : u 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero 0 ρ
  have hud : MDifferentiableAt (𝓡 2) (𝓡 2) u 0 :=
    OpenPartialHomeomorph.contDiff_univBall.contMDiff.mdifferentiableAt (n := ∞) (by simp)
  have hor : ∀ {f : EuclideanSpace ℝ (Fin 2) → S} {b}, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f 0 →
      (Manifold.Orientation.ofModel (𝓡 2) b).PreservesAt o f 0 →
      (Manifold.Orientation.ofModel (𝓡 2) b).PreservesAt o (f ∘ u) 0 := fun {f b} hf hb =>
    Manifold.Orientation.PreservesAt.comp (by rwa [hu0])
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos b (Manifold.det_fderiv_univBall_pos hρ))
      (by rw [hu0]; exact hf.mdifferentiableAt (by simp)) hud
  have key : ∀ j : range fun i => connectedComponent (m i 0), ∃ Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S,
      Manifold.IsPush o j.1 Φ ∧ ∀ i, connectedComponent (m i 0) = j.1 →
        ∀ᶠ v in 𝓝 0, Φ (m i (u v)) = T i (u v) := by
    rintro ⟨_, i₀, rfl⟩
    obtain ⟨Φ, hΦ, h⟩ := Manifold.exists_isPush_forall_comp_eventuallyEq (o := o)
      (by simp : 1 < finrank ℝ (EuclideanSpace ℝ (Fin 2))) (isOpen_connectedComponent (x := m i₀ 0))
      isPreconnected_connectedComponent finite_empty
      (ι := {i // connectedComponent (m i 0) = connectedComponent (m i₀ 0)})
      (oE := fun i => a i) (f := fun i => m i ∘ u) (g := fun i => T i ∘ u)
      (fun i => hρm i) (fun i => hρT i) (fun i => hor (hm i) (ham i)) (fun i => hor (hT i) (haT i))
      (fun i i' e => Subtype.ext (hmi (by simpa [hu0] using e)))
      (fun i i' e => Subtype.ext (hTi (by simpa [hu0] using e)))
      (fun i => ⟨by
        show m i (u 0) ∈ _
        rw [hu0]
        exact i.2.subset mem_connectedComponent, notMem_empty _⟩)
      (fun i => ⟨by
        show T i (u 0) ∈ _
        rw [hu0]
        exact i.2.subset (hc i), notMem_empty _⟩)
    exact ⟨Φ, hΦ.mono sdiff_subset, fun i hi => h ⟨i, hi⟩⟩
  choose Φ hΦ h using key
  obtain ⟨Ψ, -, hΨ, -⟩ := Manifold.exists_isPush_pieces hΦ fun j j' hjj' => by
    obtain ⟨_, i, rfl⟩ := j
    obtain ⟨_, i', rfl⟩ := j'
    exact connectedComponent_disjoint fun e => hjj' (Subtype.ext e)
  refine ⟨Ψ.toHomeomorph, fun i => ?_⟩
  have hmap : map u (𝓝 0) = 𝓝 0 := by
    rw [u.map_nhds_eq (by simp [u]), hu0]
  rw [← hmap, eventually_map]
  have hmem : ∀ᶠ v in 𝓝 0, m i (u v) ∈ connectedComponent (m i 0) := by
    refine ((hρm i).continuous.continuousAt (x := 0)).eventually
      (isOpen_connectedComponent.mem_nhds ?_)
    show m i (u 0) ∈ _
    rw [hu0]
    exact mem_connectedComponent
  filter_upwards [h ⟨_, i, rfl⟩ i rfl, hmem] with v hv hv'
  exact (hΨ ⟨_, i, rfl⟩ _ hv').trans hv

/-- **Discs are carried to others.**  Finitely many disjoint discs, smooth at their centres, are
carried to as many others in the same components and with the same orientations. -/
theorem exists_homeomorph_discs (hme : ∀ i, IsOpenEmbedding (m i))
    (hTe : ∀ i, IsOpenEmbedding (T i))
    (hmd : Pairwise fun i j => Disjoint (range (m i)) (range (m j)))
    (hTd : Pairwise fun i j => Disjoint (range (T i)) (range (T j)))
    (hm : ∀ i, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (m i) 0)
    (hT : ∀ i, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (T i) 0)
    (ho : ∀ i, ∃ a, (Manifold.Orientation.ofModel (𝓡 2) a).PreservesAt o (m i) 0 ∧
      (Manifold.Orientation.ofModel (𝓡 2) a).PreservesAt o (T i) 0)
    (hc : ∀ i, T i 0 ∈ connectedComponent (m i 0)) :
    ∃ H : S ≃ₜ S, ∀ i, ∀ v ∈ closedBall 0 1, H (m i v) = T i v := by
  have hinj : ∀ {f : ι → EuclideanSpace ℝ (Fin 2) → S},
      (Pairwise fun i j => Disjoint (range (f i)) (range (f j))) → Injective fun i => f i 0 := by
    intro f hf i j e
    by_contra hij
    exact disjoint_left.1 (hf hij) (mem_range_self 0) ⟨0, e.symm⟩
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_germs hm hT ho (hinj hmd) (hinj hTd) hc
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 hΦ)
  obtain ⟨ψ, K, hK, hψ, hψδ⟩ := exists_homeomorph_smul (half_pos hδ)
  obtain ⟨A, hA⟩ := exists_homeomorph_transplants hme hmd (fun _ => ψ) (fun _ => hK) fun _ => hψ
  obtain ⟨B, hB⟩ := exists_homeomorph_transplants hTe hTd (fun _ => ψ) (fun _ => hK) fun _ => hψ
  refine ⟨(A.trans Φ).trans B.symm, fun i v hv => ?_⟩
  have hv' : (δ / 2) • v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
    rw [mem_closedBall_zero_iff] at hv
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (half_pos hδ).le]
    nlinarith [norm_nonneg v]
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hA, Homeomorph.symm_apply_eq, hB, hψδ v hv]
  exact h _ hv' i

end FurtherTheorems.GraphHQFT

end
