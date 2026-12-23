/-
Regluing after a homeomorphism, made smooth.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.IsotopicRegluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.RegluingExists
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Regluing after a homeomorphism, made smooth

A homeomorphism of closed oriented 3-manifolds which is smooth on an open set is homotopic to a
diffeomorphism that agrees with it on a given closed part of this set.  So a manifold which is cut
along a surface and glued again after a homeomorphism is also glued after every diffeomorphism
isotopic to it, up to a homeomorphism homotopic to the identity.

## Main results

* `InstantonKnot.exists_diffeomorph_of_homeomorph`: the diffeomorphism;
* `InstantonKnot.IsReglued.exists_isSmoothlyReglued`: the smooth regluing.
-/

open Manifold Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace IsReglued

variable {S Y Z W : Type*} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W] {u : S × ℝ → Y} {v : S × ℝ → Z} {φ : S ≃ₜ S} {Ψ : Y ≃ Z}

/-- The collar goes onto the collar. -/
theorem apply_mem_range_iff (h : IsReglued u v φ Ψ) (y : Y) : Ψ y ∈ range v ↔ y ∈ range u := by
  constructor
  · rintro ⟨⟨p, t⟩, ht⟩
    obtain h' | h' := le_or_gt t 0
    · exact ⟨(p, t), Ψ.injective ((h.apply_of_nonpos p t h').trans ht)⟩
    · exact ⟨(φ.symm p, t), Ψ.injective ((h.apply_of_pos _ t h').trans (by simpa using ht))⟩
  · rintro ⟨⟨p, t⟩, rfl⟩
    obtain h' | h' := le_or_gt t 0
    exacts [⟨_, (h.apply_of_nonpos p t h').symm⟩, ⟨_, (h.apply_of_pos p t h').symm⟩]

/-- Regluing, followed by a homeomorphism. -/
theorem trans_homeomorph (h : IsReglued u v φ Ψ) (D : Z ≃ₜ W) :
    IsReglued u (D ∘ v) φ (Ψ.trans D.toEquiv) where
  isOpenEmbedding_source := h.isOpenEmbedding_source
  isOpenEmbedding_target := D.isOpenEmbedding.comp h.isOpenEmbedding_target
  apply_of_nonpos p t ht := congrArg D (h.apply_of_nonpos p t ht)
  apply_of_pos p t ht := congrArg D (h.apply_of_pos p t ht)
  continuousAt y hy := D.continuous.continuousAt.comp (h.continuousAt y hy)
  continuousAt_symm w hw := by
    refine (h.continuousAt_symm _ ?_).comp D.symm.continuous.continuousAt
    rintro ⟨p, hp⟩
    exact hw ⟨p, D.symm_apply_eq.1 hp.symm |>.symm⟩

end IsReglued

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {Z : Type} [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {oY : Manifold.Orientation (𝓡 3) Y} {oZ : Manifold.Orientation (𝓡 3) Z}

/-- A homeomorphism of closed oriented 3-manifolds, smooth and preserving the orientation on a part
of the first one, is homotopic to a diffeomorphism that preserves the orientation, and nothing is
changed on a closed set inside the part. -/
theorem exists_diffeomorph_of_homeomorph [ConnectedSpace Y] (F : Y ≃ₜ Z) {U : Set Y}
    (hU : IsOpen U) (hne : U.Nonempty) (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ F U)
    (ho : ∀ y ∈ U, oY.PreservesAt oZ F y) {K : Set Y} (hK : IsClosed K) (hKU : K ⊆ U) :
    ∃ Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z, oY.Preserves oZ Φ ∧ EqOn Φ F K ∧
      (Φ.toHomeomorph : C(Y, Z)).Homotopic (F : C(Y, Z)) := by
  have hreg : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F y := fun y hy =>
    (ho y hy).isLocalDiffeomorphAt (BoundarylessManifold.isInteriorPoint' y)
      (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => hF.contMDiffAt (hU.mem_nhds hz))
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨C, hC, hCc, hCU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hy₀)
  obtain ⟨Φ, hΦ, hh⟩ := Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn_homotopic F
    (hK.union hCc) fun y hy => hreg y (union_subset hKU hCU hy)
  refine ⟨Φ, fun y => ?_, hΦ.mono subset_union_left, hh⟩
  exact Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (by simp)
    isPreconnected_univ (fun x _ => Φ.isLocalDiffeomorph x) (mem_univ y₀)
    ((ho y₀ hy₀).congr_of_eventuallyEq
      (Filter.eventually_of_mem hC fun z hz => (hΦ (.inr hz)).symm)) (mem_univ y)

/-- Regluing after a homeomorphism is regluing after any diffeomorphism isotopic to it, up to a
homeomorphism `G` homotopic to the identity, which follows the isotopy along the collar. -/
theorem IsReglued.exists_isSmoothlyReglued [CompactSpace S] [T2Space S] [T2Space Z] [CompactSpace Z]
    [ConnectedSpace Z] {oS : Manifold.Orientation (𝓡 2) S} {u : S × ℝ → Y} {v : S × ℝ → Z}
    {φ : S ≃ₜ S} {Ψ : Y ≃ Z} (h : IsReglued u v φ Ψ)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (ho : (oS.prod Manifold3.realLine).Preserves oY u) {f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S}
    (hf : oS.Preserves oS f) {H : C(unitInterval × S, S)} (h0 : ∀ p, H (0, p) = φ p)
    (h1 : ∀ p, H (1, p) = f p) (hH : ∀ t, Function.Bijective fun p => H (t, p)) {U : Set Y}
    (hU : IsOpen U) (hne : U.Nonempty) (hd : Disjoint U (u '' (univ ×ˢ Icc 0 1)))
    (hΨ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ U) (hΨo : ∀ y ∈ U, oY.PreservesAt oZ Ψ y) {K : Set Y}
    (hK : IsClosed K) (hKU : K ⊆ U) :
    ∃ (v' : S × ℝ → Z) (Ψ' : Y ≃ Z) (G : Z ≃ₜ Z), IsSmoothlyReglued oY oZ u v' f Ψ' ∧
      (G : C(Z, Z)).Homotopic (.id Z) ∧ (∀ p, ∀ t ≤ 0, v' (p, t) = G (v (p, t))) ∧
      (∀ p t, v' (H (projIcc 0 1 zero_le_one t, p), t) = G (v (φ p, t))) ∧
      (∀ y ∉ u '' (univ ×ˢ Ioo 0 1), Ψ' y = G (Ψ y)) ∧ EqOn Ψ' Ψ K := by
  obtain ⟨W, _, _, _, oW, w, Φ, _, _, hW⟩ :=
    FurtherProofs.InstantonKnot.exists_isSmoothlyReglued oS oY h.isOpenEmbedding_source hs ho hf
  have hUr : ∀ y ∈ U, y ∉ range fun p => u (p, 0) := fun y hy ⟨p, hp⟩ =>
    disjoint_left.1 hd hy ⟨(p, 0), ⟨mem_univ _, by simp⟩, hp⟩
  have hUo : ∀ y ∈ U, y ∉ u '' (univ ×ˢ Ioo 0 1) := fun y hy hy' =>
    disjoint_left.1 hd hy (image_mono (prod_mono_right Ioo_subset_Icc_self) hy')
  obtain ⟨F, hF, hF', hFΨ⟩ := h.exists_homeomorph hW.toIsReglued
    ((isCompact_univ.prod isCompact_Icc).image h.isOpenEmbedding_source.continuous).isClosed
    h0 h1 hH
  -- the homeomorphism is smooth on the image of `U`
  have hreg : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ y := fun y hy =>
    (hΨo y hy).isLocalDiffeomorphAt (BoundarylessManifold.isInteriorPoint' y)
      (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => hΨ.contMDiffAt (hU.mem_nhds hz))
  have hΨU : IsOpen (Ψ '' U) := by
    rw [Equiv.image_eq_preimage_symm]
    refine isOpen_iff_mem_nhds.2 fun z hz => h.continuousAt_symm z (fun hz' => ?_) (hU.mem_nhds hz)
    exact hUr _ hz ((h.apply_mem_iff _).1 (by simpa using hz'))
  have hev : ∀ y ∈ U, F ∘ Ψ =ᶠ[𝓝 y] Φ := fun y hy =>
    Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => hFΨ z (hUo z hz)
  have hFreg : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (Ψ y) := fun y hy =>
    isLocalDiffeomorphAt_of_eventually_comp_eq (hreg y hy) (hW.isLocalDiffeomorphAt y (hUr y hy))
      (hev y hy)
  have hFo : ∀ y ∈ U, oZ.PreservesAt oW F (Ψ y) := fun y hy =>
    (hΨo y hy).of_comp_right ((hW.preservesAt y (hUr y hy)).congr_of_eventuallyEq (hev y hy).symm)
      ((hFreg y hy).mdifferentiableAt (by simp)) ((hreg y hy).mdifferentiableAt (by simp))
  have hΨK : IsClosed (Ψ '' K) := (hK.isCompact.image_of_continuousOn fun y hy =>
    (h.continuousAt y (hUr y (hKU hy))).continuousWithinAt).isClosed
  obtain ⟨D, hDo, hDK, hDF⟩ := exists_diffeomorph_of_homeomorph (oY := oZ) (oZ := oW) F hΨU
    (hne.image Ψ) (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := hz
      exact (hFreg y hy).contMDiffAt.contMDiffWithinAt) (by
      rintro _ ⟨y, hy, rfl⟩
      exact hFo y hy) hΨK (image_mono hKU)
  refine ⟨D.symm ∘ w, Φ.trans D.symm.toEquiv, F.trans D.symm.toHomeomorph,
    { toIsReglued := hW.toIsReglued.trans_homeomorph D.symm.toHomeomorph
      isLocalDiffeomorph_source := hs
      isLocalDiffeomorph_target := fun p =>
        IsLocalDiffeomorphAt.comp _ _ (hW.isLocalDiffeomorph_target p) (D.symm.isLocalDiffeomorph _)
      isLocalDiffeomorphAt := fun y hy =>
        IsLocalDiffeomorphAt.comp _ _ (hW.isLocalDiffeomorphAt y hy) (D.symm.isLocalDiffeomorph _)
      preservesAt := fun y hy => (hDo.diffeomorph_symm (Φ y)).comp (hW.preservesAt y hy)
        (D.symm.mdifferentiable (by simp) _)
        ((hW.isLocalDiffeomorphAt y hy).mdifferentiableAt (by simp)) }, ?_,
    fun p t ht => congrArg D.symm (hF p t ht).symm, fun p t => congrArg D.symm (hF' p t).symm,
    fun y hy => congrArg D.symm (hFΨ y hy).symm, fun y hy => ?_⟩
  · have := (ContinuousMap.Homotopic.refl (D.symm.toHomeomorph : C(W, Z))).comp hDF.symm
    refine this.trans ?_
    convert ContinuousMap.Homotopic.refl (.id Z)
    ext z
    exact D.symm_apply_apply z
  · exact (congrArg D.symm ((hFΨ y (hUo y (hKU hy))).symm.trans
      (hDK (mem_image_of_mem Ψ hy)).symm)).trans (D.symm_apply_apply _)

end FurtherProofs.InstantonKnot

end
