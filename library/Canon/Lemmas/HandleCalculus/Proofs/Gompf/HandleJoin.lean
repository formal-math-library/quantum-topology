/-
A handle of a surface is moved so that it goes through another one.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SimplexTube
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.WedgeEnd
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.WedgeNeighbourhood
import Canon.Lemmas.Manifold.CapEnd
import Canon.Lemmas.Manifold.DiscPush

/-!
# Joining two handles

The surface with one handle shrunk to a point is again a surface, and the disc theorem moves this
point over it to the crossing of two curves parallel to those of the other handle.

## Main results

* `HandleCalculus.Gompf.IsHandleSystem.exists_shrunk`: the surface with one handle shrunk to a
  point.
* `HandleCalculus.Gompf.exists_isJoined`: two handles are joined.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (squash squash_eq_zero_iff squash_zero norm_squash norm_squash_lt
  injective_squash isLocalDiffeomorph_squash preserves_squash)
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Gompf

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {C : Set S}
  {ε ε' : Circle × Circle → S}

/-- **A handle is shrunk to a point**: a surface `A` with a point `i 0` and a map `j` of the rest
of it onto the surface less the circles of the handle, given near the point by the end of the
torus. -/
theorem IsHandleSystem.exists_shrunk {ι : Type*} {ε : ι → Circle × Circle → S}
    (h : IsHandleSystem o ε) (k : ι) {D : Set S} (hD : IsClosed D) (hd : ∀ p ∈ wedge, ε k p ∉ D) :
    ∃ s₀ > 0, ∀ s ∈ Ioo 0 s₀, ∃ (A : Type) (_ : TopologicalSpace A)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) A) (_ : IsManifold (𝓡 2) ∞ A)
      (oA : Manifold.Orientation (𝓡 2) A) (i : EuclideanSpace ℝ (Fin 2) → A) (j : A → S),
      T2Space A ∧ IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ i ∧ Injective i ∧
        (Manifold.Orientation.euclidean 2).Preserves oA i ∧
        (∀ z, z ≠ i 0 → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ j z ∧ oA.PreservesAt o j z) ∧
        InjOn j {i 0}ᶜ ∧ j '' {i 0}ᶜ = (ε k '' wedge)ᶜ ∧
        ∀ x, x ≠ 0 → j (i x) = ε k (wedgeEnd (squash s x)) ∧ j (i x) ∉ D := by
  obtain ⟨δ, hδ, hi, hε⟩ := h.exists_thickWedge k hD hd
  have hw := wedge_subset_thickWedge hδ.1
  have hcont : ContinuousOn (ε k) (thickWedge δ) := fun p hp =>
    (hε p hp).1.contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨s₀, hs₀, hs⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (eventually_wedgeEnd_mem (isOpen_thickWedge δ) hw))
  refine ⟨s₀, hs₀, fun s ⟨h0, hss⟩ => ?_⟩
  have hmem : ∀ v, v ≠ 0 → ‖v‖ < s → wedgeEnd v ∈ thickWedge δ := fun v hv hvs =>
    hs (by rw [dist_zero_right]; exact hvs.trans hss) hv
  let κ : EuclideanSpace ℝ (Fin 2) → S := fun x => ε k (wedgeEnd (squash s x))
  have hq0 : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ≠ 0 → squash s x ≠ 0 := fun hx h =>
    hx ((squash_eq_zero_iff h0).1 h)
  have hqm : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ≠ 0 → wedgeEnd (squash s x) ∈ thickWedge δ :=
    fun hx => hmem _ (hq0 hx) (norm_squash_lt h0 _)
  have hκd : ∀ x, x ≠ 0 → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ κ x := fun x hx =>
    ((isLocalDiffeomorph_squash h0 x).comp _ _ (isLocalDiffeomorphAt_wedgeEnd (hq0 hx))).comp _ _
      (hε _ (hqm hx)).1
  have hκi : InjOn κ {0}ᶜ := fun x hx y hy he =>
    injective_squash h0 (injective_wedgeEnd (hi (hqm hx) (hqm hy) he))
  have hcl : ∀ {K}, IsClosed K → K ⊆ thickWedge δ → IsClosed (ε k '' K) := fun hK hKδ =>
    (hK.isCompact.image_of_continuousOn (hcont.mono hKδ)).isClosed
  let W : TopologicalSpace.Opens S :=
    ⟨(ε k '' wedge)ᶜ, (hcl isCompact_wedge.isClosed hw).isOpen_compl⟩
  have hκW : ∀ x, x ≠ 0 → κ x ∈ W := fun x hx ⟨p, hp, he⟩ =>
    wedgeEnd_notMem_wedge _ (hi (hw hp) (hqm hx) he ▸ hp)
  have hend : closure (κ '' (ball 0 1 \ {0})) ∩ W ⊆ κ '' {0}ᶜ := by
    have hK : closure (κ '' (ball 0 1 \ {0})) ⊆
        ε k '' (wedge ∪ wedgeEnd '' (closedBall 0 (3 / 4 * s) \ {0})) := by
      refine closure_minimal ?_ (hcl (isClosed_wedge_union (by positivity)) (union_subset hw ?_))
      · rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
        refine ⟨_, .inr ⟨squash s x, ⟨mem_closedBall_zero_iff.2 ?_, hq0 hx0⟩, rfl⟩, rfl⟩
        have h1 : ‖x‖ ≤ 3 / 4 * √(1 + ‖x‖ ^ 2) := by
          rw [← div_le_iff₀' (by norm_num)]
          exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg x, mem_ball_zero_iff.1 hx])
        rw [norm_squash h0, div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.2 (by positivity))]
        linarith [mul_le_mul_of_nonneg_left h1 h0.le]
      · rintro _ ⟨v, ⟨hv, hv0⟩, rfl⟩
        exact hmem v hv0 ((mem_closedBall_zero_iff.1 hv).trans_lt (by linarith))
    rintro y ⟨hy, hyW⟩
    obtain ⟨p, hp | ⟨v, ⟨hv, hv0⟩, rfl⟩, rfl⟩ := hK hy
    · exact absurd ⟨p, hp, rfl⟩ hyW
    · obtain ⟨x, rfl⟩ := exists_squash_eq h0 (y := v)
        ((mem_closedBall_zero_iff.1 hv).trans_lt (by linarith))
      exact ⟨x, fun hx => hv0 ((squash_eq_zero_iff h0).2 hx), rfl⟩
  obtain ⟨A, h1, h2, h3, i, j, h4, -, -, hid, hii, hjd, hji, hj, hjκ, hor⟩ :=
    Manifold.exists_filled_orientation (W := W) (κ := κ) (fun x => hκd x x.2) hκi hκW hend
  obtain ⟨oA, h5, h6⟩ := hor (Manifold.Orientation.euclidean 2) o fun x hx =>
    Manifold.Orientation.PreservesAt.comp (f := wedgeEnd ∘ squash s) (hε _ (hqm hx)).2.1
      ((preservesAt_wedgeEnd (hq0 hx)).comp (preserves_squash h0 x)
        ((isLocalDiffeomorphAt_wedgeEnd (hq0 hx)).mdifferentiableAt (by simp))
        ((isLocalDiffeomorph_squash h0 x).mdifferentiableAt (by simp)))
      ((hε _ (hqm hx)).1.mdifferentiableAt (by simp))
      (((isLocalDiffeomorph_squash h0 x).comp _ _
        (isLocalDiffeomorphAt_wedgeEnd (hq0 hx))).mdifferentiableAt (by simp))
  exact ⟨A, h1, h2, h3, oA, i, j, h4, hid, hii, h5, fun z hz => ⟨hjd ⟨z, hz⟩, h6 z hz⟩, hji, hj,
    fun x hx => ⟨hjκ x hx, hjκ x hx ▸ (hε _ (hqm hx)).2.2⟩⟩

/-- **Two handles are joined.** -/
theorem exists_isJoined (h : IsHandleSystem o ![ε, ε']) (hC : IsClosed C)
    (hd : Disjoint (ε '' wedge ∪ ε' '' wedge) C)
    (hc : IsPreconnected (ε '' wedge ∪ ε' '' wedge ∪ C)ᶜ) : ∃ E r, IsJoined o C ε ε' E r := by
  have hcl : ∀ k, IsClosed (![ε, ε'] k '' wedge) := fun k =>
    (isCompact_wedge.image_of_continuousOn fun p hp =>
      (h.isLocalDiffeomorphAt k p hp).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hdis : Disjoint (ε '' wedge) (ε' '' wedge) := h.disjoint (i := 0) (j := 1) (by simp)
  obtain ⟨δ, hδ, hi, hε⟩ := h.exists_thickWedge 0 (hC.union (hcl 1)) (by
    rintro p hp (hpC | hp')
    · exact disjoint_left.1 hd (.inl ⟨p, hp, rfl⟩) hpC
    · exact disjoint_left.1 hdis ⟨p, hp, rfl⟩ hp')
  obtain ⟨s₀, hs₀, hs⟩ := h.exists_shrunk 1 (hC.union (hcl 0)) (by
    rintro p hp (hpC | hp')
    · exact disjoint_left.1 hd (.inr ⟨p, hp, rfl⟩) hpC
    · exact disjoint_left.1 hdis hp' ⟨p, hp, rfl⟩)
  obtain ⟨s, hs0, hsδ, hss⟩ : ∃ s > 0, s ≤ δ / 2 ∧ s < s₀ :=
    ⟨min (δ / 2) (s₀ / 2), lt_min (half_pos hδ.1) (half_pos hs₀), min_le_left _ _,
      (min_le_right _ _).trans_lt (half_lt_self hs₀)⟩
  obtain ⟨A, hA1, hA2, hA3, oA, i, j, hA4, hid, hii, hio, hj, hji, hjr, hjκ⟩ := hs s ⟨hs0, hss⟩
  have hA5 : Nonempty A := ⟨i 0⟩
  change InjOn ε _ at hi
  -- the inverse of `j`
  let J : S → A := invFunOn j {i 0}ᶜ
  have hJ : ∀ x, x ∉ ε' '' wedge → J x ≠ i 0 ∧ j (J x) = x := fun x hx =>
    have h1 : x ∈ j '' {i 0}ᶜ := hjr.superset hx
    ⟨invFunOn_mem h1, invFunOn_eq h1⟩
  have hJj : ∀ z, z ≠ i 0 → J (j z) = z := fun z hz => hji.leftInvOn_invFunOn hz
  have hjW : ∀ z, z ≠ i 0 → j z ∉ ε' '' wedge := fun z hz => hjr.subset ⟨z, hz, rfl⟩
  have hJd : ∀ x, x ∉ ε' '' wedge → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ J x ∧
      o.PreservesAt oA J x := fun x hx => by
    obtain ⟨hz, hx'⟩ := hJ x hx
    have h1 : ∀ᶠ z in 𝓝 (J x), J (j z) = z := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with z hz using hJj z hz
    have h2 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hj _ hz).1
      ((Diffeomorph.refl (𝓡 2) A ∞).isLocalDiffeomorph _) h1
    have h3 := (hj _ hz).2.of_comp_right (ψ := J) ((oA.preservesAt_id _).congr_of_eventuallyEq
      (h1.mono fun _ h => h.symm)) (h2.mdifferentiableAt (by simp))
      ((hj _ hz).1.mdifferentiableAt (by simp))
    rw [hx'] at h2 h3
    exact ⟨h2, h3⟩
  -- where the point may be moved
  let W : Set A := range i ∪ {i 0}ᶜ ∩ j ⁻¹' (C ∪ ε '' wedge)ᶜ
  have hW : ∀ z, z ≠ i 0 → (z ∈ W ↔ j z ∉ C ∪ ε '' wedge) := by
    refine fun z hz => ⟨?_, fun h => .inr ⟨hz, h⟩⟩
    rintro (⟨x, rfl⟩ | h)
    · exact (hjκ x fun hx => hz (hx ▸ rfl)).2
    · exact h.2
  have hWo : IsOpen W := hid.isLocalHomeomorph.isOpenMap.isOpen_range.union
    (ContinuousOn.isOpen_inter_preimage (fun z hz =>
      (hj z hz).1.contMDiffAt.continuousAt.continuousWithinAt) isOpen_compl_singleton
      (hC.union (hcl 0)).isOpen_compl)
  have hWc : IsPreconnected W := by
    have hout : ∀ {x}, x ∈ (ε '' wedge ∪ ε' '' wedge ∪ C)ᶜ → x ∉ ε' '' wedge ∧ x ∉ C ∪ ε '' wedge :=
      fun hx => ⟨fun h => hx (.inl (.inr h)), fun h => hx (h.elim .inr fun h => .inl (.inl h))⟩
    have hin : ∀ z ∈ W, z ≠ i 0 → z ∈ J '' (ε '' wedge ∪ ε' '' wedge ∪ C)ᶜ := fun z hz hz0 => by
      refine ⟨j z, ?_, hJj z hz0⟩
      have h1 := (hW z hz0).1 hz
      rintro ((h | h) | h)
      exacts [h1 (.inr h), hjW z hz0 h, h1 (.inl h)]
    refine (hc.image J fun x hx =>
      (hJd x (hout hx).1).1.contMDiffAt.continuousAt.continuousWithinAt).subset_closure ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨h1, h2⟩ := hJ x (hout hx).1
      exact (hW _ h1).2 (h2.symm ▸ (hout hx).2)
    · intro z hz
      by_cases hz0 : z = i 0
      · subst hz0
        refine closure_mono ?_ (image_closure_subset_closure_image hid.contMDiff.continuous
          ⟨0, dense_compl_singleton (0 : EuclideanSpace ℝ (Fin 2)) 0, rfl⟩)
        rintro _ ⟨x, hx, rfl⟩
        exact hin _ (.inl ⟨x, rfl⟩) fun h => hx (hii h)
      · exact subset_closure (hin z hz hz0)
  -- the crossing of the two curves
  let c : EuclideanSpace ℝ (Fin 2) := !₂[δ / 2, δ / 2]
  let t : EuclideanSpace ℝ (Fin 2) → Circle × Circle := fun v => torusCover (c + squash s v)
  have ht : IsPositive (Manifold.Orientation.euclidean 2)
      (Surface.circleOrientation.prod Surface.circleOrientation) t := by
    have h1 : IsPositive (Manifold.Orientation.euclidean 2) (Manifold.Orientation.euclidean 2)
        fun v => c + v :=
      ⟨fun v => (Manifold.Orientation.euclidean_preserves_add_left c v).isLocalDiffeomorphAt
        BoundarylessManifold.isInteriorPoint
        (.of_forall (contDiff_const.add contDiff_id).contMDiff),
        Manifold.Orientation.euclidean_preserves_add_left c⟩
    exact (isPositive_torusCover.comp h1).comp
      ⟨isLocalDiffeomorph_squash hs0, preserves_squash hs0⟩
  have htδ : ∀ v, t v ∈ thickWedge δ := fun v => by
    have h1 := abs_lt.1 ((PiLp.norm_apply_le (squash s v) 0).trans_lt (norm_squash_lt hs0 v))
    exact ⟨δ / 2 + squash s v 0, ⟨by linarith, by linarith⟩, .inl rfl⟩
  have hεW : ∀ p ∈ thickWedge δ, ε p ∉ ε' '' wedge := fun p hp h => (hε p hp).2.2 (.inr h)
  have hεJ : ∀ p ∈ thickWedge δ, IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ (J ∘ ε) p ∧
      (Surface.circleOrientation.prod Surface.circleOrientation).PreservesAt oA (J ∘ ε) p :=
    fun p hp =>
      ⟨(hε p hp).1.comp _ _ (hJd _ (hεW p hp)).1, (hJd _ (hεW p hp)).2.comp (hε p hp).2.1
        ((hJd _ (hεW p hp)).1.mdifferentiableAt (by simp))
        ((hε p hp).1.mdifferentiableAt (by simp))⟩
  have ht0 : t 0 = (Circle.exp (δ / 2), Circle.exp (δ / 2)) := by
    simp [t, c, squash_zero, torusCover]
  have htw : t 0 ∉ wedge := by
    have h1 : Circle.exp (δ / 2) ≠ 1 := fun h => by
      have h2 := Circle.arg_exp (x := δ / 2) (by linarith [Real.pi_pos, hδ.1])
        (by linarith [Real.pi_gt_three, hδ.2])
      rw [h, Circle.coe_one, Complex.arg_one] at h2
      linarith [hδ.1]
    rw [ht0]
    exact not_or.2 ⟨h1, h1⟩
  obtain ⟨Φ, hΦ, hΦe⟩ := Manifold.exists_isPush_comp_eventuallyEq (o := oA) hWo hWc
    (f := (J ∘ ε) ∘ t) (g := i) (fun v => ((ht.1 v).comp _ _ (hεJ _ (htδ v)).1).contMDiffAt)
    hid.contMDiff ((hεJ _ (htδ 0)).2.comp (ht.2 0) ((hεJ _ (htδ 0)).1.mdifferentiableAt (by simp))
      ((ht.1 0).mdifferentiableAt (by simp))) (hio 0) (by
        obtain ⟨h1, h2⟩ := hJ _ (hεW _ (htδ 0))
        refine (hW _ h1).2 ?_
        rw [h2]
        rintro (h3 | ⟨p, hp, hpe⟩)
        · exact (hε _ (htδ 0)).2.2 (.inl h3)
        · exact htw (hi (wedge_subset_thickWedge hδ.1 hp) (htδ 0) hpe ▸ hp)) (.inl ⟨0, rfl⟩)
  have hst : strip (δ / 2) ⊆ thickWedge δ \ {t 0} := by
    rintro p ⟨⟨a, ha, hp⟩, hp'⟩
    exact ⟨⟨a, ⟨by linarith [hδ.1, ha.1], by linarith [hδ.1, ha.2]⟩, hp⟩, ht0 ▸ hp'⟩
  have hΦi : ∀ p ∈ thickWedge δ \ {t 0}, Φ (J (ε p)) ≠ i 0 := by
    rintro p ⟨hp, hp'⟩ h
    have h1 := congrArg j (Φ.injective (h.trans hΦe.self_of_nhds.symm))
    simp only [comp_apply] at h1
    rw [(hJ _ (hεW p hp)).2, (hJ _ (hεW _ (htδ 0))).2] at h1
    exact hp' (hi hp (htδ 0) h1)
  have hE : ∀ p ∈ thickWedge δ \ {t 0},
      IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ (Φ ∘ J ∘ ε) p ∧
      (Surface.circleOrientation.prod Surface.circleOrientation).PreservesAt oA (Φ ∘ J ∘ ε) p :=
    fun p hp => ⟨(hεJ p hp.1).1.comp _ _ (Φ.isLocalDiffeomorph _),
      (hΦ.preserves _).comp (hεJ p hp.1).2 (Φ.contMDiff.mdifferentiableAt (by simp))
        ((hεJ p hp.1).1.mdifferentiableAt (by simp))⟩
  refine ⟨fun p => j (Φ (J (ε p))), δ / 2, half_pos hδ.1, by linarith [hδ.1, hδ.2], fun p hp => ?_,
    fun p hp => (hE p (hst hp)).1.comp _ _ (hj _ (hΦi p (hst hp))).1, fun p hp =>
      Manifold.Orientation.PreservesAt.comp (f := Φ ∘ J ∘ ε) (hj _ (hΦi p (hst hp))).2
        (hE p (hst hp)).2 ((hj _ (hΦi p (hst hp))).1.mdifferentiableAt (by simp))
        ((hE p (hst hp)).1.mdifferentiableAt (by simp)), fun p hp q hq he => ?_, fun p hp => ?_, ?_⟩
  · have hpδ := wedge_subset_thickWedge hδ.1 hp
    obtain ⟨ψ, -, -, -, -, h5, K, hK, hKW, hψ⟩ := hΦ
    have h1 : J (ε p) ∉ K := fun h => by
      obtain ⟨h1, h2⟩ := hJ _ (hεW p hpδ)
      exact (hW _ h1).1 (hKW h) (.inr ⟨p, hp, h2.symm⟩)
    filter_upwards [(isOpen_thickWedge δ).mem_nhds hpδ,
      (hεJ p hpδ).1.contMDiffAt.continuousAt.preimage_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds h1)] with q hq hqK
    rw [← h5, hψ 1 (J (ε q)) hqK]
    exact (hJ _ (hεW q hq)).2
  · have h1 := congrArg j (Φ.injective (hji (hΦi p (hst hp)) (hΦi q (hst hq)) he))
    rw [(hJ _ (hεW p (hst hp).1)).2, (hJ _ (hεW q (hst hq).1)).2] at h1
    exact hi (hst hp).1 (hst hq).1 h1
  · have h0 := hΦi p (hst hp)
    rintro (h | h)
    · exact hjW _ h0 h
    · have h1 : Φ (J (ε p)) ∉ W := fun h1 => (hW _ h0).1 h1 (.inl h)
      have h2 := hΦ.eq_of_notMem (mt (hΦ.mem_iff _).2 h1)
      rw [h2, (hJ _ (hεW p (hst hp).1)).2] at h
      exact (hε p (hst hp).1).2.2 (.inl h)
  · rw [eventually_nhdsWithin_iff, ← squash_zero s,
      ← (isLocalDiffeomorph_squash hs0 0).map_nhds_eq', eventually_map]
    filter_upwards [hΦe] with v hv hv0
    have h1 : t v = (Circle.exp (δ / 2 + squash s v 0), Circle.exp (δ / 2 + squash s v 1)) := rfl
    have h2 := (hjκ v fun h => hv0 (congrArg (squash s) h)).1
    rw [← h1]
    exact (congrArg j hv).trans h2

end HandleCalculus.Gompf
