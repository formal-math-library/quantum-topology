/-
Good sides carried along moving tubes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Surgery
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LevelIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.DiffeomorphImage

/-!
# Moving domains

Good domains and their good sides pull back along diffeomorphisms of three-manifolds. The
function of tubes is determined near the closed tubes, so a diffeomorphism which carries tubes to
others carries their good sides to good sides of the others, and the good sides of a smooth family
of tubes can be moved along with it.

## Main results

* `HandleCalculus.IsGoodSide.image_tubes`: good sides of tubes under a diffeomorphism.
* `HandleCalculus.IsGoodSide.reparam_tubes`: renumbered and reparametrised tubes.
* `HandleCalculus.IsGoodSide.exists_moving`: good sides of a moving system of tubes.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon Cerf

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace M'] [ChartedSpace E3 M'] [IsManifold (𝓡 3) ∞ M'] {f g : M → ℝ} {N U : Set M}

/-- Splittings pull back along diffeomorphisms. -/
theorem isSplitting_comp_diffeomorph (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {X : M → E3}
    {k : M → ℝ} (hs : IsSplitting f X k) (ψ : M' ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    IsSplitting (f ∘ ψ) (fieldImage ψ.symm X) (k ∘ ψ) := by
  have hrate : ∀ {G : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G → ∀ y,
      differential (𝓡 3) 𝓘(ℝ, ℝ) (G ∘ ψ) y (fieldImage ψ.symm X y) =
        differential (𝓡 3) 𝓘(ℝ, ℝ) G (ψ y) (X (ψ y)) := fun {G} hG y => by
    have e : differential (𝓡 3) 𝓘(ℝ, ℝ) ((G ∘ ψ) ∘ ψ.symm) (ψ y) =
        (differential (𝓡 3) 𝓘(ℝ, ℝ) (G ∘ ψ) (ψ.symm (ψ y))).comp
          (differential (𝓡 3) (𝓡 3) ψ.symm (ψ y)) :=
      differential_comp ((hG.comp ψ.contMDiff).mdifferentiable (by simp) _)
        (ψ.symm.mdifferentiable (by simp) _)
    rw [show (G ∘ ψ) ∘ ψ.symm = G from funext fun x => by simp, ψ.symm_apply_apply] at e
    rw [e]
    rfl
  refine ⟨⟨contMDiff_fieldImage _ hs.pseudoGradient.contMDiff_field, fun p hp => ?_,
    fun p hp => ?_⟩, ⟨hs.cut.contMDiff.comp ψ.contMDiff, fun p hp => ?_⟩, fun p hp => ?_⟩
  · show differential (𝓡 3) (𝓡 3) ψ.symm (ψ p) (X (ψ p)) = 0
    rw [hs.pseudoGradient.eq_zero _ ((isCriticalPoint_comp_diffeomorph_iff ψ).1 hp), map_zero]
  · rw [hrate hf]
    exact hs.pseudoGradient.pos _ fun hc => hp ((isCriticalPoint_comp_diffeomorph_iff ψ).2 hc)
  · rw [hrate hs.cut.contMDiff]
    exact hs.cut.pos _ hp
  · exact (hs.neg_iff _ ((isCriticalPoint_comp_diffeomorph_iff ψ).1 hp)).trans
      (isLowCritical_comp_iff (ψ.isLocalDiffeomorph p) hf).symm

/-- Lower sides of splittings pull back along diffeomorphisms. -/
theorem isSplittingSet_comp_diffeomorph (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (h : IsSplittingSet f U) (ψ : M' ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : IsSplittingSet (f ∘ ψ) (ψ ⁻¹' U) := by
  obtain ⟨X, k, hs, rfl⟩ := h
  exact ⟨_, k ∘ ψ, isSplitting_comp_diffeomorph hf hs ψ, rfl⟩

/-- Good sides pull back along diffeomorphisms. -/
theorem IsGoodSide.comp_diffeomorph (h : IsGoodSide g N U) (ψ : M' ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    IsGoodSide (g ∘ ψ) (ψ ⁻¹' N) (ψ ⁻¹' U) := by
  obtain ⟨f, hfm, hf, hU, hNU⟩ := h
  refine ⟨f ∘ ψ, ⟨hfm.1.comp ψ.contMDiff, fun x hx =>
    (hfm.2 _ ((isCriticalPoint_comp_diffeomorph_iff ψ).1 hx)).comp_diffeomorph ψ⟩,
    fun x hx => ?_, isSplittingSet_comp_diffeomorph hfm.1 hU ψ, preimage_mono hNU⟩
  exact (hf _ hx).comp_tendsto ψ.contMDiff.continuous.continuousAt

variable {m : ℕ} {ρ : ℝ} {T : Fin m → ℝ × ℂ → M} {T' : Fin m → ℝ × ℂ → M'}

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ M'] in
/-- A diffeomorphism which carries tubes to others carries the closed tubes to theirs. -/
theorem image_tubeDomain {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'}
    (hΦ : ∀ l s w, ‖w‖ ≤ 1 → Φ (T l (s, w)) = T' l (s, w)) (hρ : ρ ≤ 1) :
    Φ '' tubeDomain T ρ = tubeDomain T' ρ := by
  simp only [tubeDomain, image_iUnion, image_image]
  refine iUnion_congr fun l => image_congr fun p hp => ?_
  exact hΦ l p.1 p.2 ((mem_closedBall_zero_iff.1 hp.2).trans hρ)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ M'] in
/-- A diffeomorphism which carries tubes to others carries their functions to theirs. -/
theorem IsTubeFun.image (hg : IsTubeFun T ρ g) {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'}
    (hΦ : ∀ l s w, ‖w‖ ≤ 1 → Φ (T l (s, w)) = T' l (s, w)) :
    IsTubeFun T' ρ (g ∘ Φ.symm) where
  contMDiff := hg.contMDiff.comp Φ.symm.contMDiff
  eq_germ l s w hw := by
    rw [comp_apply, ← hΦ l s w hw.le, Φ.symm_apply_apply, hg.eq_germ l s w hw]
  pos_outside x hx := hg.pos_outside _ fun l s w hw e =>
    hx l s w hw (by rw [← hΦ l s w hw.le, e, Φ.apply_symm_apply])

/-- Two functions of the same tubes agree near the closed tubes. -/
theorem IsTubeFun.eventuallyEq {g' : M → ℝ} (hT : IsTubes T) (hg : IsTubeFun T ρ g)
    (hg' : IsTubeFun T ρ g') (hρ : ρ < 1) {x : M} (hx : x ∈ tubeDomain T ρ) : g' =ᶠ[𝓝 x] g := by
  obtain ⟨l, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
  rw [EventuallyEq, ← map_nhds_tube hT l, eventually_map]
  filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
    (show ‖(s, w).2‖ < 1 from (mem_closedBall_zero_iff.1 hw).trans_lt hρ)] with p hp
  rw [← Prod.mk.eta (p := p), hg.eq_germ l p.1 p.2 hp, hg'.eq_germ l p.1 p.2 hp]

variable [T2Space M] [CompactSpace M] [T2Space M'] [CompactSpace M']

omit [T2Space M] [CompactSpace M] in
/-- A diffeomorphism which carries tubes to others carries their good sides to good sides of
these, whichever functions of the tubes are used. -/
theorem IsGoodSide.image_tubes {g' : M' → ℝ} (hT' : IsTubes T') (hg : IsTubeFun T ρ g)
    (hg' : IsTubeFun T' ρ g') (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'}
    (hΦ : ∀ l s w, ‖w‖ ≤ 1 → Φ (T l (s, w)) = T' l (s, w))
    (hU : IsGoodSide g (tubeDomain T ρ) U) : IsGoodSide g' (tubeDomain T' ρ) (Φ '' U) := by
  have hgΦ := hg.image hΦ
  have h := hU.comp_diffeomorph Φ.symm
  have hpre : ∀ S : Set M, Φ.symm ⁻¹' S = Φ '' S := fun S =>
    (Φ.toEquiv.image_eq_preimage_symm S).symm
  rw [hpre, hpre, image_tubeDomain hΦ hρ.2.le] at h
  have hd := hgΦ.isGoodDomain hT' hρ
  refine h.of_eventuallyEq_frontier hd (hg'.isGoodDomain hT' hρ) fun x hx =>
    hgΦ.eventuallyEq hT' hg' hρ.2 ?_
  rw [hd.eq_sublevel] at hx ⊢
  exact (isClosed_le hd.contMDiff.continuous continuous_const).frontier_subset hx

omit [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- Tubes renumbered and reparametrised by translations and reflections of the angle and by
isometries of the disc have the same closed tubes. -/
theorem tubeDomain_reparam {n : ℕ} {S : Fin n → ℝ × ℂ → M} (e : Fin n ≃ Fin m) {a ε : Fin n → ℝ}
    (hε : ∀ l, ε l = 1 ∨ ε l = -1) {τ : Fin n → ℂ → ℂ} (hτn : ∀ l w, ‖τ l w‖ = ‖w‖)
    (hτs : ∀ l, Surjective (τ l))
    (hS : ∀ l s w, S l (s, w) = T (e l) (a l + ε l * s, τ l w)) :
    tubeDomain S ρ = tubeDomain T ρ := by
  refine (iUnion_congr fun l => ?_).trans (e.surjective.iUnion_comp fun l =>
    T l '' (univ ×ˢ closedBall (0 : ℂ) ρ))
  ext x
  constructor
  · rintro ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩
    refine ⟨_, ⟨trivial, ?_⟩, (hS l s w).symm⟩
    rwa [mem_closedBall_zero_iff, hτn, ← mem_closedBall_zero_iff]
  · rintro ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩
    obtain ⟨w, rfl⟩ := hτs l w
    refine ⟨(ε l * (s - a l), w), ⟨trivial, ?_⟩, ?_⟩
    · rwa [mem_closedBall_zero_iff, ← hτn l w, ← mem_closedBall_zero_iff]
    · rw [hS]
      rcases hε l with h | h <;> simp [h]

/-- Renumbered and reparametrised tubes have the same good sides, whichever functions of the tubes
are used. -/
theorem IsGoodSide.reparam_tubes {n : ℕ} {S : Fin n → ℝ × ℂ → M} (hT : IsTubes T) (hS' : IsTubes S)
    (e : Fin n ≃ Fin m) {a ε : Fin n → ℝ} (hε : ∀ l, ε l = 1 ∨ ε l = -1) {τ : Fin n → ℂ → ℂ}
    (hτn : ∀ l w, ‖τ l w‖ = ‖w‖) (hτs : ∀ l, Surjective (τ l))
    (hS : ∀ l s w, S l (s, w) = T (e l) (a l + ε l * s, τ l w)) (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1)
    {g' : M → ℝ} (hg : IsTubeFun T ρ g) (hg' : IsTubeFun S ρ g')
    (hU : IsGoodSide g (tubeDomain T ρ) U) : IsGoodSide g' (tubeDomain S ρ) U := by
  have hd := tubeDomain_reparam (ρ := ρ) e hε hτn hτs hS
  have hgd := hg'.isGoodDomain hS' hρ
  rw [hd] at hgd ⊢
  refine hU.of_eventuallyEq_frontier (hg.isGoodDomain hT hρ) hgd fun x hx => ?_
  -- a point of the boundary is at the distance of the radius from its core
  rw [← hd, hg'.eq_sublevel hρ] at hx
  have h0 : g' x = 0 := frontier_le_subset_eq hg'.contMDiff.continuous continuous_const hx
  obtain ⟨l, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 ((hg'.eq_sublevel hρ).symm.subset
    (show g' x ≤ 0 from h0.le) : x ∈ tubeDomain S ρ)
  have hw1 : ‖w‖ ≤ ρ := mem_closedBall_zero_iff.1 hw
  have hw2 : 1 / 2 < ‖w‖ := by
    by_contra hlt
    rw [hg'.eq_germ l s w (hw1.trans_lt hρ.2)] at h0
    have : tubeGerm ρ (s, w) ≤ ‖w‖ ^ 2 - ρ ^ 2 := tubeGerm_le ρ (s, w)
    nlinarith [hρ.1, norm_nonneg w]
  rw [EventuallyEq, ← map_nhds_tube hS' l, eventually_map]
  filter_upwards [((isOpen_lt continuous_const continuous_snd.norm).inter
    (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds
      (show 1 / 2 < ‖(s, w).2‖ ∧ ‖(s, w).2‖ < 1 from ⟨hw2, hw1.trans_lt hρ.2⟩)]
    with ⟨t, v⟩ ⟨(hv1 : 1 / 2 < ‖v‖), (hv2 : ‖v‖ < 1)⟩
  have hv : 1 / 4 ≤ ‖v‖ ^ 2 := by nlinarith
  rw [hg'.eq_germ l t v hv2, hS, hg.eq_germ (e l) _ _ ((hτn l v).trans_lt hv2),
    tubeGerm_eq (p := (t, v)) hv, tubeGerm_eq (p := (a l + ε l * t, τ l v)) (by rwa [hτn]), hτn]

/-- **Moving domains.** The good sides of a smooth family of tubes are carried along, in a
reparametrised time, by an isotopy. -/
theorem IsGoodSide.exists_moving {H : ℝ → Fin m → ℝ × ℂ → M}
    (hH : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2)
    (hHt : ∀ u, IsTubes (H u)) (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) (hg : IsTubeFun (H 0) ρ g)
    (hU : IsGoodSide g (tubeDomain (H 0) ρ) U) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => Φ q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => (Φ q.1).symm q.2) ∧
      (∀ z, Φ 0 z = z) ∧ ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ σ 0 = 0 ∧ σ 1 = 1 ∧
        (∀ u, σ u ∈ Icc (0 : ℝ) 1) ∧
        (∀ u i s w, ‖w‖ ≤ 1 → Φ u (H 0 i (s, w)) = H (σ u) i (s, w)) ∧
        ∀ u g', IsTubeFun (H (σ u)) ρ g' →
          IsGoodSide g' (tubeDomain (H (σ u)) ρ) (Φ u '' U) := by
  obtain ⟨Φ, h1, h2, h3, σ, hσ, hσ0, hσ1, hσI, hΦ⟩ := exists_isotopy_tubes_track hH hHt
  exact ⟨Φ, h1, h2, h3, σ, hσ, hσ0, hσ1, hσI, hΦ, fun u g' hg' =>
    hU.image_tubes (hHt _) hg hg' hρ (hΦ u)⟩

end HandleCalculus

end
