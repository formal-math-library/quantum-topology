/-
Smooth spheres near the end of an open product bound balls that hold all beyond them.
-/
import Canon.Bridge.Proofs.Heegaard.Existence
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.Basic

/-!
# Smooth spheres at the end of an open product

An open copy of the product of the sphere and the line in a closed 3-manifold is separated by a
smooth sphere.  If the sphere bounds a ball, then the ball holds everything on one of its two sides.

## Main results

* `FurtherProofs.NearSpheres.exists_endSphere`: the smooth sphere.
* `FurtherProofs.NearSpheres.exists_chart_of_ballsIn`: a chart that holds one of the sides.
-/

open Set Metric Function Topology Canon Canon.Chartwise CassonGordon
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NearSpheres

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N}

/-- An open product of the sphere and the line is separated by a smooth sphere, which is the regular
zero set of a function with the sign of the two parts beyond the product. -/
theorem exists_endSphere (he : IsOpenEmbedding e) {A B : Set N} (hAB : Disjoint A B)
    (hc : A ∪ B = (range e)ᶜ) (hA : ∀ R : ℝ, IsOpen (A ∪ e '' univ ×ˢ Ioi R))
    (hB : ∀ R : ℝ, IsOpen (B ∪ e '' univ ×ˢ Iio R)) :
    ∃ g : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) ∧
      Nonempty ({x | g x = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      {x | g x = 0} ⊆ range e ∧ (∃ R : ℝ, ∀ x ∈ A ∪ e '' univ ×ˢ Ioi R, 0 < g x) ∧
      (∀ x ∈ B, g x < 0) ∧
      IsConnected {x ∈ range e | 0 < g x} ∧ IsConnected {x ∈ range e | g x < 0} := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  obtain ⟨H, hH⟩ := exists_isEndSurface he
  obtain ⟨R, hR⟩ := hH.eq_sign
  let g : N → ℝ := fun x => if x ∈ A then 1 else if x ∈ B then -1 else H x
  have hAe : ∀ x ∈ range e, x ∉ A ∧ x ∉ B := fun x hx =>
    ⟨fun h => hc.subset (.inl h) hx, fun h => hc.subset (.inr h) hx⟩
  have hg : ∀ x ∈ range e, g x = H x := fun x hx => by
    simp only [g, if_neg (hAe x hx).1, if_neg (hAe x hx).2]
  have hgA : ∀ x ∈ A ∪ e '' univ ×ˢ Ioi R, g x = 1 := by
    rintro _ (hx | ⟨⟨a, t⟩, ⟨-, ht⟩, rfl⟩)
    · exact if_pos hx
    · exact (hg _ (mem_range_self _)).trans ((hR a t).2 (mem_Ioi.1 ht).le)
  have hgB : ∀ x ∈ B ∪ e '' univ ×ˢ Iio (-R), g x = -1 := by
    rintro _ (hx | ⟨⟨a, t⟩, ⟨-, ht⟩, rfl⟩)
    · exact (if_neg fun h => disjoint_left.1 hAB h hx).trans (if_pos hx)
    · exact (hg _ (mem_range_self _)).trans ((hR a t).1 (mem_Iio.1 ht).le)
  have hev : ∀ x ∈ range e, g =ᶠ[𝓝 x] H := fun x hx =>
    Filter.eventually_of_mem (he.isOpen_range.mem_nhds hx) hg
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := fun x => by
    by_cases hx : x ∈ range e
    · exact (hH.smooth.contMDiffAt (he.isOpen_range.mem_nhds hx)).congr_of_eventuallyEq (hev x hx)
    · rcases hc.ge hx with hx | hx
      · exact (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((hA R).mem_nhds (.inl hx)) hgA)
      · exact (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((hB (-R)).mem_nhds (.inl hx)) hgB)
  have h0 : {x | g x = 0} = endZeros e H := by
    ext x
    refine ⟨fun hx => ?_, fun hx => (hg x hx.1).trans hx.2⟩
    have hxe : x ∈ range e := by
      by_contra h
      rcases hc.ge h with h | h
      · exact one_ne_zero ((hgA x (.inl h)).symm.trans hx)
      · exact one_ne_zero (neg_eq_zero.1 ((hgB x (.inl h)).symm.trans hx))
    exact ⟨hxe, (hg x hxe).symm.trans hx⟩
  have hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0 := fun x hx => by
    have hx' := h0.subset hx
    rw [(hev x hx'.1).mfderiv_eq]
    exact hH.regular x hx'.1 hx'.2
  have hZ : IsCompact {x | g x = 0} := (isClosed_eq hgs.continuous continuous_const).isCompact
  have hsign : ∀ p : ℝ → Prop, {x ∈ range e | p (g x)} = {x ∈ range e | p (H x)} := fun p =>
    ext fun x => and_congr_right fun hx => by rw [hg x hx]
  refine ⟨g, hgs, hreg, ?_, h0.trans_subset fun x hx => hx.1, ⟨R, fun x hx => ?_⟩, fun x hx => ?_,
    (hsign (0 < ·)).symm ▸ hH.isConnected_pos, (hsign (· < 0)).symm ▸ hH.isConnected_neg⟩
  · rw [h0] at hZ ⊢
    have hm := isTopologicalManifoldWithBoundary_zeros hgs hreg (h0 ▸ hZ)
    have hb := manifoldBoundary_zeros_eq_empty hgs hreg
    rw [h0] at hm hb
    have : CompactSpace (endZeros e H) := isCompact_iff_compactSpace.1 hZ
    have : ConnectedSpace (endZeros e H) := isConnected_iff_connectedSpace.1 hH.isConnected_zeros
    have := hm.locallyPathConnectedSpace
    have : PathConnectedSpace (endZeros e H) :=
      pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      simplyConnectedSpace_sphere (by simp)
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :=
      (((ContinuousMap.HomotopyEquiv.refl _).prodCongr (ContractibleSpace.hequiv_unit ℝ).some).trans
        (Homeomorph.prodPUnit _).toHomotopyEquiv).simplyConnectedSpace
    have : SimplyConnectedSpace (range e) :=
      he.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
    have : SimplyConnectedSpace (endZeros e H) :=
      simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun y γ => by
        have : Subsingleton (FundamentalGroup (endZeros e H) y) :=
          (hH.bijective y).injective.subsingleton
        exact Path.Homotopic.Quotient.eq.1 (Subsingleton.elim
          (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl y⟧))⟩
    exact nonempty_homeomorph_sphere_of_simplyConnected (manifoldBoundary_eq_empty_iff.1 hb)
  · exact hgA x hx ▸ one_pos
  · exact hgB x (.inl hx) ▸ neg_one_lt_zero

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [CompactSpace N] in
/-- An open set made of a closed set and a connected one lies in an open set with a boundary off it
that meets the connected one. -/
private theorem subset_of_inter_nonempty [PreconnectedSpace N] {U A P O D : Set N} (hU : IsOpen U)
    (hA : IsClosed A) (hUA : U = A ∪ P) (hP : IsPreconnected P) (hO : IsOpen O) (hD : IsClosed D)
    (hOD : O ⊆ D) (hd : Disjoint U (D \ O)) (hne : (D \ O).Nonempty) (h : (P ∩ O).Nonempty) :
    U ⊆ O := by
  have hoff : ∀ x ∈ U, x ∉ O → x ∉ D := fun x hx hxO hxD => disjoint_left.1 hd hx ⟨hxD, hxO⟩
  have hPO : P ⊆ O := hP.subset_left_of_subset_union hO hD.isOpen_compl
    (disjoint_compl_right.mono_left hOD)
    (fun x hx => or_iff_not_imp_left.2 (hoff x (hUA ▸ .inr hx))) h
  have hT : U ∩ Dᶜ = A ∩ Oᶜ := by
    ext x
    refine ⟨fun ⟨hx, hxD⟩ => ?_, fun ⟨hx, hxO⟩ => ?_⟩
    · have hxO : x ∉ O := fun h => hxD (hOD h)
      exact ⟨(hUA.subset hx).resolve_right fun h => hxO (hPO h), hxO⟩
    · have hx' : x ∈ U := hUA ▸ .inl hx
      exact ⟨hx', hoff x hx' hxO⟩
  rcases isClopen_iff.1 (⟨hT ▸ hA.inter hO.isClosed_compl, hU.inter hD.isOpen_compl⟩ :
    IsClopen (U ∩ Dᶜ)) with h | h
  · exact fun x hx => by_contra fun hxO => (h.subset ⟨hx, hoff x hx hxO⟩).elim
  · obtain ⟨x, hx⟩ := hne
    exact absurd hx.1 (h.ge (mem_univ x)).2

/-- If smooth spheres in an open product of the sphere and the line bound balls, then a chart holds
all that lies beyond one end of it. -/
theorem exists_chart_of_ballsIn [ConnectedSpace N] (he : IsOpenEmbedding e) (hb : BallsIn (range e))
    {A B : Set N} (hAB : Disjoint A B) (hc : A ∪ B = (range e)ᶜ)
    (hA : ∀ R : ℝ, IsOpen (A ∪ e '' univ ×ˢ Ioi R))
    (hB : ∀ R : ℝ, IsOpen (B ∪ e '' univ ×ˢ Iio R)) :
    ∃ Φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)),
      (∃ R : ℝ, A ∪ e '' univ ×ˢ Ioi R ⊆ Φ.source) ∨ B ⊆ Φ.source := by
  obtain ⟨g, hg, hreg, hs, hge, ⟨R, hgA⟩, hgB, hpos, hneg⟩ := exists_endSphere he hAB hc hA hB
  obtain ⟨Φ, -, -, ht, hΦ, -⟩ :=
    hb {x | g x = 0} ⟨hs, univ, g, isOpen_univ, hg.contMDiffOn, fun x _ => hreg x, by simp⟩ hge
  have htt : ∀ s : Set (EuclideanSpace ℝ (Fin 3)), s ⊆ Φ.target := fun s => ht ▸ subset_univ s
  set O := Φ.symm '' ball 0 1
  set D := Φ.symm '' closedBall 0 1
  have hO : IsOpen O := Φ.symm.isOpen_image_of_subset_source isOpen_ball (htt _)
  have hD : IsClosed D := ((isCompact_closedBall _ _).image_of_continuousOn
    (Φ.continuousOn_symm.mono (htt _))).isClosed
  have hOD : O ⊆ D := image_mono ball_subset_closedBall
  have hDO : D \ O = {x | g x = 0} := by
    rw [hΦ, ← closedBall_sdiff_ball, (Φ.symm.injOn.mono (htt _)).image_sdiff_subset
      ball_subset_closedBall]
  have hDs : D ⊆ Φ.source := by
    rintro _ ⟨v, -, rfl⟩
    exact Φ.map_target (htt univ (mem_univ v))
  -- the ball has points on one side
  obtain ⟨v, hv⟩ : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hz : g (Φ.symm v) = 0 := hΦ.ge (mem_image_of_mem _ hv)
  obtain ⟨y, hye, hyO⟩ : (range e ∩ O).Nonempty := mem_closure_iff.1
    (mem_closure_image (Φ.symm.continuousAt (htt univ (mem_univ v)))
      ((closure_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero).ge (sphere_subset_closedBall hv)))
    _ he.isOpen_range (hge hz)
  have hy0 : g y ≠ 0 := fun h => (hDO.ge h).2 hyO
  have hne : (D \ O).Nonempty := hDO ▸ ⟨_, hz⟩
  have hcov : ∀ x, x ∉ range e → x ∈ A ∨ x ∈ B := fun x hx => hc.ge hx
  have hcl : ∀ {A B s : Set N}, Disjoint A B → A ∪ B = (range e)ᶜ → s ⊆ range e →
      IsOpen (B ∪ s) → IsClosed A := fun {A B s} hAB hc hs hB => by
    have : A = (B ∪ s ∪ range e)ᶜ := by
      rw [union_assoc, union_eq_self_of_subset_left hs, compl_union, ← hc, inter_comm,
        union_inter_distrib_right, inter_compl_self, union_empty]
      exact (inter_eq_left.2 hAB.subset_compl_right).symm
    exact this ▸ (hB.union he.isOpen_range).isClosed_compl
  rcases hy0.lt_or_gt with hy | hy
  · refine ⟨Φ, .inr fun x hx => hDs (hOD (subset_of_inter_nonempty (U := {x | g x < 0}) (A := B)
      (isOpen_lt hg.continuous continuous_const) ?_ ?_ hneg.isPreconnected hO hD hOD ?_ hne
      ⟨y, ⟨hye, hy⟩, hyO⟩ (hgB x hx)))⟩
    · exact hcl hAB.symm (union_comm B A ▸ hc) (image_subset_range e _) (hA 0)
    · ext x
      refine ⟨fun hx => ?_, fun hx => hx.elim (hgB x) And.right⟩
      by_cases h : x ∈ range e
      · exact .inr ⟨h, hx⟩
      · exact .inl ((hcov x h).resolve_left fun h => lt_asymm hx (hgA x (.inl h)))
    · exact hDO ▸ disjoint_left.2 fun x (hx : g x < 0) hx' => hx.ne hx'
  · refine ⟨Φ, .inl ⟨R, fun x hx => hDs (hOD (subset_of_inter_nonempty (U := {x | 0 < g x}) (A := A)
      (isOpen_lt continuous_const hg.continuous) ?_ ?_ hpos.isPreconnected hO hD hOD ?_ hne
      ⟨y, ⟨hye, hy⟩, hyO⟩ (hgA x hx)))⟩⟩
    · exact hcl hAB hc (image_subset_range e _) (hB 0)
    · ext x
      refine ⟨fun hx => ?_, fun hx => hx.elim (fun h => hgA x (.inl h)) And.right⟩
      by_cases h : x ∈ range e
      · exact .inr ⟨h, hx⟩
      · exact .inl ((hcov x h).resolve_right fun h => lt_asymm hx (hgB x h))
    · exact hDO ▸ disjoint_left.2 fun x (hx : 0 < g x) hx' => hx.ne' hx'

end FurtherProofs.NearSpheres

end
