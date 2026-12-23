/-
Diagrams placed at splittings of three-manifolds.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Bridge.Proofs.Heegaard.Stable.BendNode
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StagesOfDiagrams
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Proofs.SurgeryChain
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.MOV.Proofs.KnotDiagramSide

/-!
# Diagrams placed at splittings

A diagram with one basepoint has a place in its three-manifold at a side which a splitting of a
Morse function cuts out.  Both functions may be made the first coordinate, up to constants, in a
chart about any point of the surface: so a one-handle can be attached there.

## Main results

* `FurtherProofs.InvolutiveCobordism.exists_isPlaced_isSplitting`: the place of a diagram.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.InvolutiveCobordism

open Canon Canon.BirthModel Bridge Bridge.Stable FloerAnalysis FloerAnalysis.MOV RibbonDiagrams

variable {M : Canon.ClosedOrientedManifold 3}

/-- A diffeomorphism of a connected manifold which is at rest near a point preserves the
orientation. -/
theorem isOrientationPreserving_of_eventuallyEq [ConnectedSpace M.carrier]
    {h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier} {x : M.carrier} (hx : h =ᶠ[𝓝 x] id) :
    IsOrientationPreserving M.orientation M.orientation h := by
  refine (isOrientationPreserving_or_neg h).resolve_right fun hn => ?_
  have h1 := hn x
  rw [hx.eq_of_nhds, show differential (𝓡 3) (𝓡 3) h x = ContinuousLinearMap.id ℝ _ from
    hx.mfderiv_eq.trans mfderiv_id] at h1
  exact (preservesOrientation_id (M.orientation.orient x)).not_neg h1

/-- Diffeomorphisms which preserve the orientation and a flat side carry any point of its surface
to any other one. -/
theorem exists_diffeomorph_apply_eq [ConnectedSpace M.carrier] {U : Set M.carrier}
    (hU : IsFlatSide U) {p q : M.carrier} (hp : p ∈ frontier U) (hq : q ∈ frontier U) :
    ∃ h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
      IsOrientationPreserving M.orientation M.orientation h ∧ h '' U = U ∧ h p = q := by
  refine hU.1.induction₂ (fun x y => ∃ h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
      IsOrientationPreserving M.orientation M.orientation h ∧ h '' U = U ∧ h x = y)
    (fun x hx => ?_) ?_ ?_ hp hq
  · obtain ⟨e, he, hxe, hex, hside⟩ := hU.2 x hx
    obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1
      (e.open_target.mem_nhds (hex ▸ e.map_source hxe))
    -- a smaller chart, off an open set
    set e₁ := e.restrOpen (e.source ∩ e ⁻¹' ball 0 (r / 2)) (e.isOpen_inter_preimage isOpen_ball)
    have he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
      e₁.mem_maximalAtlas_of_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas he).mono inter_subset_left)
        ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left)
    have hball' : closedBall 0 (r / 4) ⊆ e₁.target := fun y hy => by
      have hy' := hball (closedBall_subset_closedBall (by linarith) hy)
      refine ⟨hy', e.map_target hy', ?_⟩
      rw [mem_preimage, e.right_inv hy']
      exact closedBall_subset_ball (by linarith) hy
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Filter.inter_mem
      (e.open_source.mem_nhds hxe)
      ((e.continuousAt hxe).preimage_mem_nhds
        (show closedBall (0 : Space) (r / 4) ∈ 𝓝 (e x) from by
          rw [hex]; exact closedBall_mem_nhds _ (by linarith))))]
      with y hyS hy
    have hy0 : e y 0 = 0 := apply_eq_zero_of_mem_frontier
      (L := fun p : Space => p 0) (by fun_prop) hside hy.1 hyS
    have hyr : ‖e y‖ ≤ r / 4 := mem_closedBall_zero_iff.1 hy.2
    -- the slide to the point
    obtain ⟨χ, hχ, hχc, -, hχ1, hχs⟩ := exists_cutoff_ball e₁.open_target hball'
    set w : Space → Space := fun p => χ p • e y
    have hw : ContDiff ℝ ∞ w := hχ.smul contDiff_const
    have hws : tsupport w ⊆ tsupport χ := closure_mono fun p hp h => hp (by simp [w, h])
    have hwc : HasCompactSupport w := hχc.of_isClosed_subset (isClosed_tsupport w) hws
    obtain ⟨g, -, hg0, -, hgd, hgfix, hguniq⟩ :=
      FurtherProofs.SmallFacts.exists_fieldFlow hw hwc
    obtain ⟨h, hh, hhe, hfix⟩ := exists_isMove_of_field he₁ hw hwc (hws.trans hχs) hg0 hgd hgfix
      (L := fun p => p 0) (a := fun _ => 0)
      ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).differentiable)
      continuous_const (fun p => by
        rw [show (fun p : Space => p 0) = (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ) from rfl,
          ContinuousLinearMap.fderiv]
        simp [w, hy0]) fun x hx => hside x hx.1
    obtain ⟨z, hz⟩ := exists_norm_eq Space (show 0 ≤ 3 * r / 4 by linarith)
    have hzt : z ∈ e.target := hball (mem_closedBall_zero_iff.2 (by linarith))
    refine ⟨h, isOrientationPreserving_of_eventuallyEq (x := e.symm z) ?_, hh.1, ?_⟩
    · filter_upwards [(e.isOpen_inter_preimage (isClosed_closedBall (x := (0 : Space))
        (ε := r / 2)).isOpen_compl).mem_nhds ⟨e.map_target hzt, by
          rw [mem_preimage, e.right_inv hzt, mem_compl_iff, mem_closedBall_zero_iff]; linarith⟩]
        with v hv
      exact hfix v fun hv' => hv.2 (ball_subset_closedBall hv'.2.2)
    · have h0 := hhe 0 (hball' (mem_closedBall_self (by linarith)))
      have h1 := hguniq (fun s => s • e y) 1 zero_le_one fun s hs => by
        have h1 : χ (s • e y) = 1 := hχ1 _ (mem_closedBall_zero_iff.2 (by
          rw [norm_smul, Real.norm_of_nonneg hs.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hyr))
        simpa [w, h1] using (hasDerivAt_id s).smul_const (e y)
      rw [zero_smul, one_smul] at h1
      rw [h1] at h0
      have hx0 : e₁.symm 0 = x := by rw [← hex]; exact e.left_inv hxe
      exact hx0 ▸ h0.trans (e.left_inv hy.1)
  · rintro x y z - - - ⟨h, ho, hh, rfl⟩ ⟨k, ko, hk, rfl⟩
    refine ⟨h.trans k, ko.comp ho (k.mdifferentiable (by simp)) (h.mdifferentiable (by simp)), ?_,
      rfl⟩
    rw [Diffeomorph.coe_trans, image_comp, hh, hk]
  · rintro x y - - ⟨h, ho, hh, rfl⟩
    refine ⟨h.symm, ho.symm_diffeomorph, ?_, h.symm_apply_apply x⟩
    conv_lhs => rw [← hh]
    simp [image_image]

/-- Flows move a placed diagram along. -/
theorem exists_isPlaced_of_isFlowMovable {D : PointedDiagram} {U V : Set M.carrier}
    {j : D.Surface → M.carrier} (h : IsPlaced D ∅ U j) (hUV : IsFlowMovable 3 U V) :
    ∃ j', IsPlaced D ∅ V j' := by
  induction hUV with
  | refl => exact ⟨j, h⟩
  | tail _ hs ih =>
    obtain ⟨ψ, Y, -, hψ, rfl⟩ := hs
    obtain ⟨j', hj'⟩ := ih
    exact ⟨_, hj'.image hψ (image_empty _)⟩

/-- The side of a splitting is dense in the closed side. -/
theorem mem_closure_of_isSplitting {f k : M.carrier → ℝ} {X : M.carrier → EuclideanSpace ℝ (Fin 3)}
    (hs : IsSplitting f X k) {x : M.carrier} (hx : k x ≤ 0) : x ∈ closure {y | k y < 0} := by
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hs.pseudoGradient.contMDiff_field
  refine mem_closure_of_tendsto (f := fun t => φ t x) (b := 𝓝[<] (0 : ℝ))
    (tendsto_nhdsWithin_of_tendsto_nhds
      ((hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 x
        (hφ.map_zero x))) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
  show k (φ t x) < 0
  by_contra hge
  have := hs.cut.pos_of_lt hφ (not_lt.1 hge) ht
  rw [hφ.map_zero] at this
  exact this.not_ge hx

/-- The frontier of the side below a middle surface is the surface. -/
private theorem frontier_lowSide_middle (N : SplittingNode M) :
    Topology.IsEmbedding (fun p => N.middle.collar (p, (0 : ℝ))) ∧
      range (fun p => N.middle.collar (p, (0 : ℝ))) = frontier N.middle.lowSide := by
  have hop : Topology.IsOpenEmbedding N.middle.collar :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      N.middle.isLocalDiffeomorph.contMDiff.continuous N.middle.injective
      N.middle.isLocalDiffeomorph.isOpenMap
  have hι : Topology.IsEmbedding (fun p => N.middle.collar (p, (0 : ℝ))) :=
    hop.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  have hmem : N.middle.collar ⁻¹' N.middle.lowSide = Prod.snd ⁻¹' Iio (0 : ℝ) := by
    ext ⟨p, t⟩
    have hz : N.middle.collar (p, t) ∈ (N.flow.lowGraph ∪ N.flow.highGraph)ᶜ := by
      rw [← N.middle.range_eq]
      exact mem_range_self _
    rw [mem_compl_iff, mem_union, not_or] at hz
    rw [mem_preimage, mem_preimage]
    first
      | (rw [show N.middle.lowSide = _ ∪ _ from rfl]
         simp [hz.1, hz.2, N.middle.injective.eq_iff]
         done)
      | (conv_lhs => whnf
         simp [hz.1, hz.2, N.middle.injective.eq_iff])
  have hfr : ∀ z, N.middle.collar z ∈ frontier N.middle.lowSide ↔ z.2 = 0 := fun z => by
    change z ∈ N.middle.collar ⁻¹' frontier N.middle.lowSide ↔ _
    rw [hop.isOpenMap.preimage_frontier_eq_frontier_preimage hop.continuous, hmem,
      ← isOpenMap_snd.preimage_frontier_eq_frontier_preimage continuous_snd, frontier_Iio,
      mem_preimage, mem_singleton_iff]
  refine ⟨hι, Subset.antisymm (range_subset_iff.2 fun p => (hfr (p, 0)).2 rfl) fun x hx => ?_⟩
  by_contra hxι
  obtain ⟨p₀⟩ := N.middle.connectedSpace.toNonempty
  -- the surface is open and closed in the frontier, which is connected
  obtain ⟨y, hy, ⟨⟨p, t⟩, rfl⟩, hyι⟩ := (isFlatSide_lowSide N).1 (range N.middle.collar)
    (range fun p => N.middle.collar (p, (0 : ℝ)))ᶜ hop.isOpen_range
    (isCompact_range hι.continuous).isClosed.isOpen_compl
    (fun y _ => by
      by_cases h : y ∈ range fun p => N.middle.collar (p, (0 : ℝ))
      · obtain ⟨p, rfl⟩ := h
        exact Or.inl (mem_range_self _)
      · exact Or.inr h)
    ⟨_, (hfr (p₀, 0)).2 rfl, mem_range_self _⟩ ⟨x, hx, hxι⟩
  have ht : t = 0 := (hfr (p, t)).1 hy
  subst ht
  exact hyι ⟨p, rfl⟩

/-- A diagram placed at a side has the genus of the node of the side. -/
theorem genus_eq_of_isPlaced {D : PointedDiagram} {N : SplittingNode M} {K U : Set M.carrier}
    (hU : IsFlowMovable 3 N.middle.lowSide U) {j : D.Surface → M.carrier}
    (h : IsPlaced D K U j) : D.genus = N.genus := by
  obtain ⟨f, hf⟩ : ∃ f : M.carrier ≃ₜ M.carrier, f '' N.middle.lowSide = U := by
    clear h
    induction hU with
    | refl => exact ⟨Homeomorph.refl _, image_id _⟩
    | tail _ hs ih =>
      obtain ⟨ψ, Y, -, hψ, rfl⟩ := hs
      obtain ⟨f, hf⟩ := ih
      exact ⟨f.trans (hψ.timeDiffeo 1).toHomeomorph,
        (image_comp (hψ.timeDiffeo 1) f _).trans
          (congrArg (fun s => (hψ.timeDiffeo 1) '' s) hf)⟩
  obtain ⟨hι, hιr⟩ := frontier_lowSide_middle N
  have hfι := f.isEmbedding.comp hι
  have hr : range (f ∘ fun p => N.middle.collar (p, (0 : ℝ))) = range j := by
    rw [range_comp, hιr, f.image_frontier, hf, h.range_eq]
  exact D.isOfType.genus_unique (Surface.IsOfType.of_homeomorph (isOfType_middle N)
    ((hfι.toHomeomorph.trans (Homeomorph.setCongr hr)).trans
      h.isEmbedding.toHomeomorph.symm))

/-- **A diagram is placed where a Morse function is a coordinate.**  A diagram with one basepoint is
placed at a side cut out by a splitting of a Morse function, both of which are the first coordinate,
up to constants, in a chart centred at any given point of the surface. -/
theorem exists_isPlaced_isSplitting {M : BordismB.ClosedOrientedManifold 3} {D : PointedDiagram}
    (hD : IsBasedDiagramOf M D) (q : D.Surface) :
    ∃ (f k : M.toOther.carrier → ℝ) (X : M.toOther.carrier → EuclideanSpace ℝ (Fin 3)) (c a : ℝ)
      (j : D.Surface → M.toOther.carrier) (e : OpenPartialHomeomorph M.toOther.carrier Space),
      IsMorseFunction (𝓡 3) f ∧ IsSplitting f X k ∧ splittingGenus f = D.genus ∧
        IsPlaced (M := M.toOther) D ∅ {x | k x < 0} j ∧ IsFlatSide {x | k x < 0} ∧
        e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.toOther.carrier ∧ j q ∈ e.source ∧ e (j q) = 0 ∧
        0 < a ∧ ∀ x ∈ e.source, f x = a * e x 0 + c ∧ k x = a * e x 0 := by
  obtain ⟨hc, hk, H₁, H₂, ι, h⟩ := hD
  have : ConnectedSpace M.toOther.carrier := hc
  obtain ⟨ψ, hψ, hinj, z, ho, hK⟩ := exists_isKnotDiagram_smallUnknot hk h
  obtain ⟨Φ, hΦ, hU, hpl⟩ := DInvariant.FloerAnalysis.MOV.exists_isotopic_isKnotSide_isKnotPlaced
    (M := M.toOther) hk h hK
  have hpl₀ := hpl.toIsPlaced.mono (empty_subset _)
  obtain ⟨N, hN⟩ := hU.isSide
  obtain ⟨f₀, hf₀, ⟨X₀, h₀, hs₀, hh₀⟩, hfg⟩ := N.middle.exists_isMorseFunction_isSplittingSet
  obtain ⟨X, φ, hs₁, hφ, hdense⟩ := hs₀.exists_dense_crossed hf₀
  obtain ⟨p, hp⟩ := hdense.nonempty
  obtain ⟨h, hs, hUU, hlevel⟩ := hs₁.exists_eq_sub_nhds hf₀ hφ hp
  rw [hh₀] at hUU
  set V := {x | h x < 0}
  have hflat : IsFlatSide V := (isFlatSide_lowSide N).of_isFlowMovable hUU
  -- the diagram placed at the side of the function
  obtain ⟨j₁, hj₁⟩ := exists_isPlaced_of_isFlowMovable hpl₀ (hN.symm.trans hUU)
  have hp0 : h p = 0 := hlevel.eq_of_nhds.trans (sub_self _)
  have hpV : p ∈ frontier V := ⟨mem_closure_of_isSplitting hs hp0.le,
    fun hi => hp0.not_lt (interior_subset (s := V) hi)⟩
  obtain ⟨g, hg, hgV, hgp⟩ := exists_diffeomorph_apply_eq hflat
    (hj₁.range_eq ▸ mem_range_self q : j₁ q ∈ frontier V) hpV
  have hj₂ := hj₁.map g hg
  rw [image_empty, hgV] at hj₂
  obtain ⟨e, he, hpe, hep, hside⟩ := hflat.2 p hpV
  obtain ⟨G, k, a, O, hG, hsG, hkV, hgenus, ha, hO, hOe, hlin⟩ :=
    exists_isSplitting_eq_coord hs hf₀ he hpe hep hside hlevel
  obtain ⟨O', hO', hO'o, hpO'⟩ := mem_nhds_iff.1 hO
  set e₁ := e.restrOpen O' hO'o
  have he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.toOther.carrier :=
    e₁.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he).mono inter_subset_left)
      ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left)
  replace hkV : {x | k x < 0} = V := hkV
  rw [← hkV] at hj₂ hflat
  refine ⟨G, k, X, f₀ p, a, g ∘ j₁, e₁, hG, hsG, ?_, hj₂, hflat, he₁, ?_, ?_, ha, fun x hx => ?_⟩
  · have h1 := N.coe_genus
    have h2 := genus_eq_of_isPlaced hN hpl₀
    have h3 : splittingGenus f₀ = N.genus := hfg.trans h1.symm
    rw [hgenus, h3, h2]
  · rw [comp_apply, hgp]
    exact ⟨hpe, hpO'⟩
  · rw [comp_apply, hgp]
    exact hep
  · obtain ⟨h1, h2⟩ := hlin x (hO' hx.2)
    refine ⟨?_, h2⟩
    show G x = a * e x 0 + f₀ p
    linarith

end FurtherProofs.InvolutiveCobordism
