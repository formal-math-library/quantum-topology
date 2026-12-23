/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.Push
import Canon.Lemmas.Skein.SLnCut.Lifts
import Canon.Lemmas.Skein.SLnSkein.VertexCount
import Canon.Lemmas.Skein.SLnWeb.Ambient

/-!
# Webs moved in coordinates

Inside an open set with oriented coordinates a web is moved by any motion of a neighbourhood of
its points which rests near the frontier and does not let different points collide.

## Main statement

* `FurtherTheorems.SLnInjective.exists_isotopic_germ`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Skein FramedWeb Metric

noncomputable section

namespace FurtherTheorems.SLnInjective

section Pairs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- Maps which are equal near a point are equal on the pairs of tangent vectors there. -/
theorem tangentPairMap_congr {φ φ' : M → N} {x : TangentPair J M} (h : φ =ᶠ[𝓝 x.1] φ') :
    tangentPairMap (J' := J') φ x = tangentPairMap φ' x := by
  have hd : @Eq (E →L[ℝ] E') (mfderiv J J' φ x.1) (mfderiv J J' φ' x.1) := h.mfderiv_eq
  exact tangentPair_ext h.eq_of_nhds (congrArg (fun L : E →L[ℝ] E' => L x.2.1) hd)
    (congrArg (fun L : E →L[ℝ] E' => L x.2.2) hd)

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {J'' : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H'' P]

/-- The map on pairs of tangent vectors of a composite is at a point the composite of the maps. -/
theorem tangentPairMap_comp_apply {φ : M → N} {ψ : N → P} {x : TangentPair J M}
    (hψ : MDifferentiableAt J' J'' ψ (φ x.1)) (hφ : MDifferentiableAt J J' φ x.1) :
    tangentPairMap (J' := J'') (ψ ∘ φ) x = tangentPairMap ψ (tangentPairMap (J' := J') φ x) := by
  have h := mfderiv_comp x.1 hψ hφ
  exact tangentPair_ext rfl (DFunLike.congr_fun h x.2.1) (DFunLike.congr_fun h x.2.2)

end Pairs

section Carrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ}

/-- The points of a web form a compact set. -/
theorem isCompact_carrier (W : FramedWeb I S n) : IsCompact W.carrier := by
  obtain ⟨nC, nE, c, e, s, hp, hf, -⟩ := W.exists_param
  have h : W.carrier = (⋃ i, (fun t => (c i t).proj) '' Icc 0 1) ∪
      ⋃ j, (fun t => (e j t).proj) '' Icc 0 1 := by
    ext p
    rw [mem_carrier_iff_of_frames_eq hf, mem_union, mem_iUnion, mem_iUnion]
    refine or_congr (exists_congr fun i => ⟨?_, fun ⟨t, _, h⟩ => ⟨t, h⟩⟩) Iff.rfl
    rintro ⟨t, rfl⟩
    have hper : Periodic (c i) 1 := (hp.1 i).2.1
    exact ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      congrArg _ (by simpa using hper.sub_int_mul_eq (x := t) ⌊t⌋)⟩
  rw [h]
  exact (isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
      ((hp.1 i).1.1.continuousOn.mono (subset_univ _))).union
    (isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn (hp.2.1 j).1.1.continuousOn)

/-- Sets with the same part outside a set have the same part outside every larger set. -/
theorem sdiff_eq_sdiff_of_subset {α : Type*} {X Y D D' : Set α} (hD : D ⊆ D')
    (h : X \ D = Y \ D) : X \ D' = Y \ D' := by
  rw [← union_eq_self_of_subset_left hD, ← sdiff_sdiff, ← sdiff_sdiff, h]

/-- Webs that agree outside a set agree outside every larger set. -/
theorem agreeOutside_mono {B B' : Set (S × ℝ)} {W W' : FramedWeb I S n} (h : AgreeOutside B W W')
    (hB : B ⊆ B') : AgreeOutside B' W W' :=
  ⟨sdiff_eq_sdiff_of_subset (fun _ hx => hB hx) h.1, sdiff_eq_sdiff_of_subset hB h.2.1,
    fun k => sdiff_eq_sdiff_of_subset hB (h.2.2 k)⟩

end Carrier

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ}

/-- The map `φ` parametrises the open set `φ '' Q` of the thickened surface by the open set `Q`,
preserving orientation. -/
structure IsOrientedChart (o : Manifold.Orientation (𝓡∂ 2) S)
    (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (Q : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  isOpen : IsOpen Q
  contMDiffOn : ContMDiffOn (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ φ Q
  preservesAt : ∀ p ∈ Q, (Manifold.Orientation.euclidean 3).PreservesAt (thickenedOrientation o) φ p
  injOn : InjOn φ Q

/-- **A web moved in coordinates.**  Let the map `f 1` be the end of a motion `f` of a neighbourhood
of the points of the web `W` in the closure of the bounded open set `O`.  If points outside a closed
subset `C` of `O` rest and points of the web never collide or leave `O`, then `W` is isotopic to a
web which agrees with it outside `O` and whose pictures are the images of those of `W`. -/
theorem exists_isotopic_germ [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S}
    {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {Q O C U : Set (EuclideanSpace ℝ (Fin 3))}
    (hφ : IsOrientedChart o φ Q) (hO : IsOpen O) (hOb : Bornology.IsBounded O)
    (hOQ : closure O ⊆ Q) (hC : IsClosed C) (hCO : C ⊆ O) (W : FramedWeb (𝓡∂ 2) S n)
    (hU : IsOpen U) (hWU : ∀ p ∈ closure O, φ p ∈ W.carrier → p ∈ U)
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ U)) (h0 : ∀ p ∈ U, f 0 p = p)
    (hfix : ∀ s, ∀ p ∉ C, f s p = p)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) {p ∈ closure O | φ p ∈ W.carrier})
    (hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ C, φ p ∈ W.carrier → Bijective (fderiv ℝ (f s) p))
    (hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ C, φ p ∈ W.carrier → f s p ∈ O) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧ (∀ k, W'.states k = W.states k) ∧
      AgreeOutside (φ '' O) W W' ∧ ∀ B, O ⊆ B → B ⊆ Q →
        ∀ (A : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))))
          (V : Set (EuclideanSpace ℝ (Fin 3))), W.HasPicture φ B A V (fun _ => ∅) →
        W'.HasPicture φ B (tangentPairMap (J' := 𝓡 3) (f 1) '' (A ∩ pairsOver B)) (f 1 '' (V ∩ B))
          fun _ => ∅ := by
  have hOQ' : O ⊆ Q := subset_closure.trans hOQ
  -- the motion of the coordinates
  have hK : IsCompact {p ∈ closure O | φ p ∈ W.carrier} :=
    hOb.isCompact_closure.of_isClosed_subset
      ((hφ.contMDiffOn.continuousOn.mono hOQ).preimage_isClosed_of_isClosed isClosed_closure
        (isCompact_carrier W).isClosed) fun p hp => hp.1
  obtain ⟨Θ, τ, hΘ, -, -, -, h1, -, hΘf⟩ := Manifold.exists_supportedFamily_extending hK hU
    (fun p hp => hWU p hp.1 hp.2) hf h0 hO hC.isOpen_compl (fun s p hp => hfix s p hp.1) hinj
    (fun s hs p hp => by
      by_cases hpC : p ∈ C
      · exact hder s hs p hpC hp.2
      · have he : f s =ᶠ[𝓝 p] id := by
          filter_upwards [hC.isOpen_compl.mem_nhds hpC] with q hq using hfix s q hq
        rw [he.fderiv_eq, fderiv_id]
        exact bijective_id)
    fun s hs p hp => by
      by_cases hpC : p ∈ C
      · exact Or.inl (hmaps s hs p hpC hp.2)
      · exact Or.inr hpC
  obtain ⟨Φ, hΦ, hΦφ⟩ := hΘ.exists_isPush _ hO (hφ.contMDiffOn.mono hOQ')
    (fun z hz => hφ.preservesAt z (hOQ' hz)) (hφ.injOn.mono hOQ')
  have hΦQ : ∀ p ∈ Q, p ∉ O → Φ (φ p) = φ p := fun p hp hpO =>
    hΦ.eq_of_notMem fun ⟨q, hq, h⟩ => hpO (hφ.injOn (hOQ' hq) hp h ▸ hq)
  have hd : ∀ p ∈ Q, MDifferentiableAt (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ p := fun p hp =>
    (hφ.contMDiffOn.contMDiffAt (hφ.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  -- near the points of the web the diffeomorphism is the map `f 1` in the coordinates
  have hnear : ∀ p ∈ Q, φ p ∈ W.carrier → Φ ∘ φ =ᶠ[𝓝 p] φ ∘ f 1 := by
    intro p hp hpW
    by_cases hpO : p ∈ closure O
    · have h2 : ∀ᶠ q in 𝓝 p, ∀ t, Θ t q = f (τ t) q :=
        (eventually_nhdsSet_iff_forall.1 hΘf) p ⟨hpO, hpW⟩
      filter_upwards [h2, hφ.isOpen.mem_nhds hp] with q hq hqQ
      by_cases hqO : q ∈ O
      · rw [comp_apply, comp_apply, hΦφ q hqO, hq 1, h1]
      · rw [comp_apply, comp_apply, hΦQ q hqQ hqO, hfix 1 q fun h => hqO (hCO h)]
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hpO, hφ.isOpen.mem_nhds hp]
        with q hq hqQ
      have hqO : q ∉ O := fun h => hq (subset_closure h)
      rw [comp_apply, comp_apply, hΦQ q hqQ hqO, hfix 1 q fun h => hqO (hCO h)]
  -- the points over the boundary are fixed
  obtain ⟨ψ, hψ, -, -, hψ0, hψ1, L, hL, hLO, hψL⟩ := id hΦ
  have hint : ∀ p ∈ Q, (φ p).1 ∈ (𝓡∂ 2).interior S := fun p hp => by
    obtain ⟨B, hB, -⟩ := hφ.preservesAt p hp
    have h := (hd p hp).isInteriorPoint_of_surjective_mfderiv
      (by rw [show ⇑(mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ p) = B from funext fun v => (hB v).symm]
          exact B.surjective) BoundarylessManifold.isInteriorPoint
    have h' : φ p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).interior (S × ℝ) := h
    rw [ModelWithCorners.interior_prod] at h'
    exact h'.1
  have hbdy : ∀ t, ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → ψ t x = x := fun t x hx =>
    hψL t x fun hxL => by
      obtain ⟨p, hp, rfl⟩ := hLO hxL
      exact disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S)) (hint p (hOQ' hp)) hx
  obtain ⟨W', hW, hWf, hWv, hWs⟩ := W.exists_isotopic_image hψ hψ0 fun t =>
    respectsWalls_of_fix ((ψ t).mdifferentiable (by simp)) (hbdy t)
  have e1 : (ψ 1 : S × ℝ → S × ℝ) = Φ := funext hψ1
  rw [e1] at hWf hWv hWs
  have hstates : ∀ k, W'.states k = W.states k := fun k => by
    rw [hWs k]
    have : EqOn Φ id (W.states k) := fun x hx => by
      rw [← e1]
      exact hbdy 1 x (W.states_subset hx).2
    rw [this.image_eq, image_id]
  have himage : ∀ B, O ⊆ B → Φ '' (φ '' B) = φ '' B := fun B hB => by
    have h := (hΦ.mono (image_mono hB)).mem_iff
    refine Subset.antisymm ?_ fun y hy => ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact (h y).2 hy
    · rw [← h, Φ.apply_symm_apply]
      exact hy
  refine ⟨W', hW, hstates, ⟨?_, ?_, fun k => by rw [hstates k]⟩, fun B hOB hBQ A V hA => ?_⟩
  · have hid : EqOn (tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ) id
        (W.frames \ pairsOver (φ '' O)) := by
      intro x hx
      have he : (Φ : S × ℝ → S × ℝ) =ᶠ[𝓝 x.1] id := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h => hx.2 (hLO h)] with y hy
        rw [← hψ1, hψL 1 y hy, id]
      rw [tangentPairMap_congr he, tangentPairMap, mfderiv_id]
      rfl
    rw [hWf, ← himage O subset_rfl, (tangentPairMap_image_inter_pairsOver Φ _ _).2,
      himage O subset_rfl, hid.image_eq, image_id]
  · have hid : EqOn Φ id (W.vertices \ φ '' O) := fun x hx => hΦ.eq_of_notMem hx.2
    rw [hWv, ← himage O subset_rfl, ← image_sdiff (f := ⇑Φ) Φ.injective, himage O subset_rfl,
      hid.image_eq, image_id]
  · obtain ⟨hA1, hA2, hA3⟩ := hA
    have hfB : ∀ p ∈ B, φ p ∈ W.carrier → f 1 p ∈ B := fun p hp hpW => by
      by_cases hpC : p ∈ C
      · exact hOB (hmaps 1 (by simp) p hpC hpW)
      · rwa [hfix 1 p hpC]
    have hfd : ∀ p ∈ B, φ p ∈ W.carrier → DifferentiableAt ℝ (f 1) p := fun p hp hpW => by
      by_cases hpC : p ∈ C
      · have hpU := hWU p (subset_closure (hCO hpC)) hpW
        have h : ContDiffAt ℝ ∞ (uncurry f) (1, p) :=
          hf.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hpU⟩)
        exact (h.comp p (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      · refine differentiableAt_id.congr_of_eventuallyEq ?_
        filter_upwards [hC.isOpen_compl.mem_nhds hpC] with q hq using hfix 1 q hq
    have hAW : ∀ x ∈ A ∩ pairsOver B, φ x.1 ∈ W.carrier := fun x hx =>
      ⟨_, (hA1.symm.subset (mem_image_of_mem _ hx)).1, rfl⟩
    have hVW : ∀ p ∈ V ∩ B, φ p ∈ W.carrier := fun p hp =>
      W.vertices_subset_carrier (hA2.symm.subset (mem_image_of_mem _ hp)).1
    have hA4 : tangentPairMap (J' := 𝓡 3) (f 1) '' (A ∩ pairsOver B) ⊆ pairsOver B := by
      rintro _ ⟨x, hx, rfl⟩
      exact hfB x.1 hx.2 (hAW x hx)
    have hV4 : f 1 '' (V ∩ B) ⊆ B := by
      rintro _ ⟨p, hp, rfl⟩
      exact hfB p hp.2 (hVW p hp)
    refine ⟨?_, ?_, fun k => by rw [hstates k, hA3 k]⟩
    · rw [hWf, ← himage B hOB, (tangentPairMap_image_inter_pairsOver Φ _ _).1, hA1, ← image_comp,
        inter_eq_self_of_subset_left hA4, ← image_comp]
      refine image_congr fun x hx => ?_
      have hx' := hAW x hx
      rw [comp_apply, comp_apply, ← tangentPairMap_comp_apply
        (Φ.mdifferentiable (by simp) _) (hd x.1 (hBQ hx.2)),
        tangentPairMap_congr (hnear x.1 (hBQ hx.2) hx'), tangentPairMap_comp_apply
        (hd _ (hBQ (hfB x.1 hx.2 hx'))) (hfd x.1 hx.2 hx').mdifferentiableAt]
    · rw [hWv, ← himage B hOB, ← image_inter (f := ⇑Φ) Φ.injective, hA2, ← image_comp,
        inter_eq_self_of_subset_left hV4, ← image_comp]
      exact image_congr fun p hp => (hnear p (hBQ hp.2) (hVW p hp)).eq_of_nhds

end FurtherTheorems.SLnInjective
