/-
Diffeomorphisms that keep a region, on the bordism of the region.
-/
import Canon.Lemmas.Bordism.LevelCut
import Canon.Lemmas.Bordism.OutgoingRegion.Transport

/-!
# Diffeomorphisms of regions

A diffeomorphism of the ambient manifold which carries a region onto a region is, on any compact set
of the inside, the restriction of a diffeomorphism of the bordisms which carries collar to collar,
along one diffeomorphism of the boundaries for all compact sets.

## Main results

* `FurtherNotions.ColouredCylinder.exists_collared_diffeomorph`
-/

open scoped Manifold ContDiff Topology
open BordismB Manifold Set Filter

noncomputable section

namespace FurtherNotions.ColouredCylinder

variable {m : ℕ}

/-- A closed set off the outgoing end misses a whole collar of it. -/
theorem exists_outCollar_notMem {M N : ClosedOrientedManifold m} (W : BordismB M N)
    {K : Set W.carrier} (hK : IsClosed K) (h : ∀ y, W.outCollar (halfLineMk 0, y) ∉ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p, halfLineCoord p.1 < δ → W.outCollar p ∉ K := by
  obtain ⟨A, B, hA, -, hA0, hB, hAB⟩ := generalized_tube_lemma
    (isCompact_singleton (x := halfLineMk 0)) (isCompact_univ (X := N.carrier))
    (hK.isOpen_compl.preimage W.continuous_outCollar)
    (by
      rintro ⟨t, y⟩ ⟨ht, -⟩
      obtain rfl : t = halfLineMk 0 := ht
      exact h y)
  have h1 : halfLineMk ⁻¹' A ∈ 𝓝 (0 : ℝ) :=
    continuous_halfLineMk.continuousAt.preimage_mem_nhds
      (hA.mem_nhds (hA0 (mem_singleton _)))
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨δ, hδ, fun p hp => ?_⟩
  have h2 : halfLineCoord p.1 ∈ Metric.ball (0 : ℝ) δ := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (halfLineCoord_nonneg p.1)]
    exact hp
  have h3 : p.1 ∈ A := by
    have h4 := hδA h2
    rwa [mem_preimage, halfLineMk_coord] at h4
  exact hAB ⟨h3, hB (mem_univ p.2)⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {P : Set X} {L : ClosedOrientedManifold m}
  {W : BordismB (ClosedOrientedManifold.empty m) L} {j : W.carrier → X}

/-- **A diffeomorphism keeping a region**, on the bordism of the region: there is a diffeomorphism
`g` of the boundary such that for every compact set `K` of the inside some diffeomorphism of the
bordism is the given one on `K` and moves the collar along `g`. -/
theorem exists_collared_diffeomorph (h : IsOutgoingRegion o P W j)
    (φ : X ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X) (hφo : o.Preserves o φ) (hφP : φ '' P = P) :
    ∃ (g : L.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ L.carrier), L.orientation.Preserves L.orientation g ∧
      ∀ K ⊆ (𝓡∂ (m + 1)).interior W.carrier, IsCompact K →
        ∃ F : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier,
          W.orientation.Preserves W.orientation F ∧
          (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, halfLineCoord p.1 < ε →
            F (W.outCollar p) = W.outCollar (p.1, g p.2)) ∧
          ∀ w ∈ K, j (F w) = φ (j w) := by
  have hmem : ∀ w, j w ∈ P := fun w => h.range_eq ▸ mem_range_self w
  -- the restriction of a diffeomorphism keeping the region
  have hlift : ∀ χ : X ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X, χ '' P = P →
      ∃ ψ : W.carrier → W.carrier, ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ ψ ∧
        ∀ w, j (ψ w) = χ (j w) := by
    intro χ hχ
    have hex : ∀ w, ∃ z, j z = χ (j w) := fun w => by
      have h1 : χ (j w) ∈ range j := by
        rw [h.range_eq, ← hχ]
        exact mem_image_of_mem χ (hmem w)
      exact h1
    choose ψ hψ using hex
    exact ⟨ψ, fun w => h.contMDiffAt_of_comp
      ((χ.contMDiff.comp h.contMDiff w).congr_of_eventuallyEq (Eventually.of_forall hψ)), hψ⟩
  obtain ⟨ψ, hψs, hψ⟩ := hlift φ hφP
  obtain ⟨θ, hθs, hθ⟩ := hlift φ.symm (by
    conv_lhs => rw [← hφP]
    rw [← image_comp]
    exact (image_congr fun x _ => φ.symm_apply_apply x).trans (image_id P))
  let Ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier :=
    { toFun := ψ
      invFun := θ
      left_inv := fun w => h.injective (by rw [hθ, hψ, φ.symm_apply_apply])
      right_inv := fun w => h.injective (by rw [hψ, hθ, φ.apply_symm_apply])
      contMDiff_toFun := hψs
      contMDiff_invFun := hθs }
  obtain ⟨g, hg, -, hg0⟩ := h.exists_equiv_relabelOut h (φ := φ)
    (fun x _ => φ.isLocalDiffeomorph x) (fun x _ => hφo x) φ.injective.injOn hφP
  have hΨ0 : ∀ y, Ψ (W.outCollar (halfLineMk 0, y)) = W.outCollar (halfLineMk 0, g y) :=
    fun y => h.injective ((hψ _).trans (hg0 y).symm)
  have hnot : ∀ w, (𝓡∂ (m + 1)).IsInteriorPoint w → w ∉ W.outCollar '' {p | p.1.1 0 = 0} :=
    fun w hw hb => Set.disjoint_left.1 (𝓡∂ (m + 1)).disjoint_interior_boundary hw
      ((IsOutgoingRegion.mem_outEnd_iff_isBoundaryPoint W w).1 hb)
  have hΨint : ∀ w, (𝓡∂ (m + 1)).IsInteriorPoint w → (𝓡∂ (m + 1)).IsInteriorPoint (Ψ w) :=
    fun w hw => ((Ψ.isLocalDiffeomorph w).isInteriorPoint_iff (by simp)).1 hw
  have hΨo : W.orientation.Preserves W.orientation Ψ := preserves_of_interior Ψ.contMDiff
    (fun x => (Ψ.mfderivToContinuousLinearEquiv (by simp) x).injective) fun w hw => by
      refine Orientation.PreservesAt.of_comp_left (g := j)
        (h.preservesAt _ (hnot _ (hΨint w hw))) ?_
        ((h.contMDiff _).mdifferentiableAt (by simp)) ((hψs w).mdifferentiableAt (by simp))
      exact (Orientation.PreservesAt.comp (hφo _) (h.preservesAt w (hnot w hw))
        (φ.contMDiff.mdifferentiableAt (by simp))
        ((h.contMDiff w).mdifferentiableAt (by simp))).congr_of_eventuallyEq
          (Eventually.of_forall fun v => (hψ v).symm)
  refine ⟨g, hg, fun K hK hKc => ?_⟩
  -- a collar that misses the image of the compact set
  obtain ⟨δ, hδ, hδK⟩ := exists_outCollar_notMem W (K := Ψ '' K)
    (hKc.image Ψ.continuous).isClosed (by
      rintro y ⟨w, hw, e⟩
      exact hnot _ (hΨint w (hK hw)) ⟨_, halfLineCoord_mk_of_nonneg le_rfl, e.symm⟩)
  obtain ⟨κ, hκ, hκd, hκ0, hκlt⟩ := exists_contDiff_squeeze hδ
  have hκz : κ 0 = 0 := hκ0 0 (by positivity)
  have hκm : StrictMono κ := strictMono_of_deriv_pos hκd
  have hκp : ∀ t : EuclideanHalfSpace 1, 0 ≤ κ (halfLineCoord t) := fun t =>
    hκz.ge.trans (hκm.monotone (halfLineCoord_nonneg t))
  have hκc : ∀ t : EuclideanHalfSpace 1, halfLineCoord (halfLineMap κ t) = κ (halfLineCoord t) :=
    fun t => halfLineCoord_mk_of_nonneg (hκp t)
  have hκi : Function.Injective (Prod.map (halfLineMap κ) (id : L.carrier → L.carrier)) := by
    refine Function.Injective.prodMap (fun s t e => halfLine_ext (hκm.injective ?_))
      Function.injective_id
    rw [← hκc, ← hκc, e]
  obtain ⟨Φ, ε, hε, hΦ, hΦfix, hΦo⟩ := exists_diffeomorph_comp_collar_eq
    (c := Ψ ∘ W.outCollar ∘ Prod.map id g.symm)
    (c' := W.outCollar ∘ Prod.map (halfLineMap κ) id)
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W.carrier
      (isLocalDiffeomorph_comp_prodMap_id g.symm W.isLocalDiffeomorph_outCollar p)
      (Ψ.isLocalDiffeomorph _))
    (Ψ.injective.comp (injective_comp_prodMap_id g.symm W.injective_outCollar))
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W.carrier
      (isLocalDiffeomorph_prodMap_halfLineMap_of_deriv_pos hκ hκd hκz p)
      (W.isLocalDiffeomorph_outCollar _)) (W.injective_outCollar.comp hκi) (fun y => by
      have h1 : halfLineMap κ (halfLineMk 0) = halfLineMk 0 := halfLine_ext (by
        rw [hκc, halfLineCoord_mk_of_nonneg le_rfl, hκz])
      change Ψ (W.outCollar (halfLineMk 0, g.symm y)) =
        W.outCollar (halfLineMap κ (halfLineMk 0), y)
      rw [hΨ0, g.apply_symm_apply, h1])
  have hc' : (halfLine.prod L.orientation).Reverses W.orientation
      (W.outCollar ∘ Prod.map (halfLineMap κ) id) := fun p =>
    Orientation.PreservesAt.comp (W.reverses_outCollar _)
      (Orientation.preserves_prodMap_halfLineMap L.orientation hκ hκd (by positivity) hκ0 p)
      (W.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp) _)
      ((isLocalDiffeomorph_prodMap_halfLineMap_of_deriv_pos hκ hκd hκz).contMDiff.mdifferentiable
        (by simp) _)
  have hΦ' : W.orientation.Preserves W.orientation Φ :=
    hΦo _ _ (Orientation.neg_preserves_iff.2 hc')
  refine ⟨Ψ.trans Φ, hΨo.diffeomorph_trans hΦ', ⟨min ε (δ / 4), by positivity, fun p hp => ?_⟩,
    fun w hw => ?_⟩
  · have h1 := hΦ (p.1, g p.2) (hp.trans_le (min_le_left _ _))
    have h2 : halfLineMap κ p.1 = p.1 := halfLine_ext (by
      rw [hκc, hκ0 _ (hp.le.trans (min_le_right _ _))])
    change Φ (Ψ (W.outCollar (p.1, g.symm (g p.2)))) = W.outCollar (halfLineMap κ p.1, g p.2) at h1
    rwa [g.symm_apply_apply, h2] at h1
  · have h1 : Φ (Ψ w) = Ψ w := hΦfix _ (by
      rintro ⟨p, e⟩
      refine hδK (halfLineMap κ p.1, p.2) ?_ ⟨w, hw, e.symm⟩
      rw [hκc]
      exact hκlt _)
    change j (Φ (Ψ w)) = _
    rw [h1]
    exact hψ w

end FurtherNotions.ColouredCylinder
