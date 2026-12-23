/-
Sides without stages have a connected edge in each component.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Chains.Descent

/-!
# Edges of sides that hold no stage

A compact side in which spheres bound balls, into which discs retreat from the manifold and which
holds no stage is cut by discs into balls.  A disc cut disconnects no edge component from the
component of the side, so in every component of such a side the edge is connected: the pieces at
which the general hierarchy stops have connected edge.

## Main definitions

* `FloerLinks.Detection.HasConnectedEdges`

## Main results

* `FloerLinks.Detection.hasConnectedEdges_of_isHandleCut`
* `FloerLinks.Detection.hasConnectedEdges_of_isCompactSide`
* `FloerLinks.Detection.isConnected_edge_of_not_hasChain`
-/

noncomputable section

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

namespace FloerLinks.Detection

/-- A preconnected set that meets a closed set, relatively open in it, lies in that set. -/
theorem subset_of_isClosed_of_mem_nhdsWithin {X : Type*} [TopologicalSpace X] {s K : Set X}
    (hs : IsPreconnected s) (hK : IsClosed K) (hopen : ∀ x ∈ s ∩ K, K ∈ 𝓝[s] x)
    (hne : (s ∩ K).Nonempty) : s ⊆ K := by
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1 hs
  have hc : IsClopen (Subtype.val ⁻¹' K : Set s) := ⟨hK.preimage continuous_subtype_val,
    isOpen_iff_mem_nhds.2 fun x hx => preimage_coe_mem_nhds_subtype.2 (hopen x ⟨x.2, hx⟩)⟩
  obtain ⟨x, hxs, hxK⟩ := hne
  intro y hy
  exact (hc.eq_univ ⟨⟨x, hxs⟩, hxK⟩).ge (mem_univ (⟨y, hy⟩ : s))

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h k k₁ : N → ℝ}

/-- The edge of every component of the side is connected. -/
def HasConnectedEdges (h : N → ℝ) : Prop :=
  ∀ x y, h x = 0 → h y = 0 → y ∈ connectedComponentIn {z | 0 ≤ h z} x →
    y ∈ connectedComponentIn {z | h z = 0} x

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Connected edges pass to a side from the side at a shrinking height. -/
theorem hasConnectedEdges_of_isShrinkHeight {ε : ℝ} (hs : IsShrinkHeight h ε)
    (hc : HasConnectedEdges fun x => h x - ε) : HasConnectedEdges h := by
  obtain ⟨e, -, -, he, he'⟩ := hs
  have hz : ∀ x, h (e x) - ε = 0 ↔ h x = 0 := fun x => by
    rw [sub_eq_zero]
    refine ⟨fun h0 => ((he x).1 h0.ge).antisymm' (not_lt.1 fun hlt => ?_), fun h0 =>
      ((he x).2 h0.ge).antisymm' (not_lt.1 fun hlt => ?_)⟩
    · exact ((he' x).2 hlt).ne' h0
    · exact ((he' x).1 hlt).ne' h0
  have himg : e '' {z | 0 ≤ h z} = {z | 0 ≤ h z - ε} := by
    refine Set.ext fun z => ⟨?_, fun hz0 => ⟨e.symm z, (he _).1 ?_, e.apply_symm_apply z⟩⟩
    · rintro ⟨w, hw, rfl⟩
      exact sub_nonneg.2 ((he w).2 hw)
    · rw [e.apply_symm_apply]
      exact sub_nonneg.1 hz0
  have himg0 : e '' {z | h z = 0} = {z | h z - ε = 0} := by
    refine Set.ext fun z => ⟨?_, fun hz0 => ⟨e.symm z, (hz _).1 ?_, e.apply_symm_apply z⟩⟩
    · rintro ⟨w, hw, rfl⟩
      exact (hz w).2 hw
    · rwa [e.apply_symm_apply]
  intro x y hx hy hxy
  have hy' : e y ∈ connectedComponentIn {z | 0 ≤ h z - ε} (e x) := by
    rw [← himg, ← e.image_connectedComponentIn (show x ∈ {z | 0 ≤ h z} from hx.ge)]
    exact mem_image_of_mem e hxy
  have h1 := hc (e x) (e y) ((hz x).2 hx) ((hz y).2 hy) hy'
  rw [← himg0, ← e.image_connectedComponentIn (show x ∈ {z | h z = 0} from hx),
    e.injective.mem_set_image] at h1
  exact h1

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

/-- If the components of a side cut along a meridian disc have connected edges, so do those of the
side: an edge component away from the disc would be the whole edge of a component of both. -/
theorem hasConnectedEdges_of_isHandleCut (hk : IsCompactSide k) (hk₁ : IsCompactSide k₁)
    (he : IsMeridianChart k e) (hc : IsHandleCut k e τ k₁) (ih : HasConnectedEdges k₁) :
    HasConnectedEdges k := by
  have := hk₁.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace {x | k x = 0} :=
    (isTopologicalManifoldWithBoundary_zeros hk.contMDiff hk.regular
      hk.isCompact_zeros).locallyPathConnectedSpace
  set X := {z | 0 ≤ k z} with hXdef
  set Z := {z | k z = 0} with hZdef
  set X₁ := {z | 0 ≤ k₁ z} with hX₁def
  set Z₁ := {z | k₁ z = 0} with hZ₁def
  set M := e '' slab τ
  have hMc : IsClosed M := ((isCompact_slab τ).image_of_continuousOn
    (e.continuousOn.mono hc.slab_subset)).isClosed
  have hX₁ : X₁ ⊆ X := fun z hz => hc.nonneg_of_nonneg he hz
  -- the zeros in the slab are a connected band
  set B := e '' (sphere (0 : ℂ) 1 ×ˢ Icc (-τ) τ)
  have hBsl : sphere (0 : ℂ) 1 ×ˢ Icc (-τ) τ ⊆ slab τ := Set.prod_mono
    (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hc.pos])))
    subset_rfl
  have hBc : IsPreconnected B := ((isPreconnected_sphere
    (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).prod isPreconnected_Icc).image e
      (e.continuousOn.mono (hBsl.trans hc.slab_subset))
  have hBZ : B ⊆ Z := by
    rintro _ ⟨p, hp, rfl⟩
    exact (he.eq_zero_iff p (hc.slab_subset (hBsl hp))).2 (mem_sphere_zero_iff_norm.1 hp.1)
  have hMB : M ∩ Z ⊆ B := by
    rintro _ ⟨⟨p, hp, rfl⟩, hz⟩
    exact ⟨p, ⟨mem_sphere_zero_iff_norm.2 ((he.eq_zero_iff p (hc.slab_subset hp)).1 hz), hp.2⟩,
      rfl⟩
  set b : N := e ((1 : ℂ), (0 : ℝ))
  have hb : b ∈ B := mem_image_of_mem e ⟨by simp, by linarith [hc.pos], hc.pos.le⟩
  -- a component of the edge away from the band is the whole edge of its component
  have key : ∀ z w, k z = 0 → z ∉ connectedComponentIn Z b → k w = 0 →
      w ∈ connectedComponentIn X z → w ∈ connectedComponentIn Z z := by
    intro z w hz hzb hw hwz
    set K := connectedComponentIn Z z
    have hzK : z ∈ K := mem_connectedComponentIn hz
    have hKM : ∀ x ∈ K, x ∉ M := fun x hx hxM => hzb <| by
      have hxZ := connectedComponentIn_subset Z z hx
      have hxb : x ∈ connectedComponentIn Z b :=
        hBc.subset_connectedComponentIn hb hBZ (hMB ⟨hxM, hxZ⟩)
      rwa [connectedComponentIn_eq hxb, ← connectedComponentIn_eq hx]
    have hKc : IsClosed K := closure_subset_iff_isClosed.1
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure hzK) (closure_minimal (connectedComponentIn_subset _ _)
          hk.isCompact_zeros.isClosed))
    have hz₁ : k₁ z = 0 := (hc.eq_zero_iff z (hKM z hzK)).2 hz
    have hoff : ∀ x ∉ M, X =ᶠ[𝓝 x] X₁ ∧ Z =ᶠ[𝓝 x] Z₁ := fun x hx => by
      constructor <;> filter_upwards [hMc.isOpen_compl.mem_nhds hx] with y hy
      · exact propext ⟨fun h0 : 0 ≤ k y => show 0 ≤ k₁ y from
          (le_iff_lt_or_eq.1 h0).elim (fun h => ((hc.pos_iff y hy).2 h).le)
            fun h => ((hc.eq_zero_iff y hy).2 h.symm).ge,
          fun h0 => hX₁ h0⟩
      · exact propext (hc.eq_zero_iff y hy).symm
    have hK₁ : connectedComponentIn Z₁ z ⊆ K :=
      subset_of_isClosed_of_mem_nhdsWithin isPreconnected_connectedComponentIn hKc
        (fun x hx => by
          refine nhdsWithin_mono x (connectedComponentIn_subset Z₁ z) ?_
          rw [← nhdsWithin_eq_iff_eventuallyEq.2 (hoff x (hKM x hx.2)).2]
          exact connectedComponentIn_mem_nhdsWithin hx.2)
        ⟨z, mem_connectedComponentIn hz₁, hzK⟩
    set D := connectedComponentIn X₁ z
    have hzD : z ∈ D := mem_connectedComponentIn (show z ∈ X₁ from hz₁.ge)
    have hDedge : ∀ x ∈ D, k₁ x = 0 → x ∈ K := fun x hx hx0 => hK₁ (ih z x hz₁ hx0 hx)
    have hDc : IsClosed D := closure_subset_iff_isClosed.1
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure hzD) (closure_minimal (connectedComponentIn_subset _ _)
          hk₁.isCompact.isClosed))
    have hCD : connectedComponentIn X z ⊆ D :=
      subset_of_isClosed_of_mem_nhdsWithin isPreconnected_connectedComponentIn hDc
        (fun x hx => by
          refine nhdsWithin_mono x (connectedComponentIn_subset X z) ?_
          have hxD := connectedComponentIn_mem_nhdsWithin hx.2
          rcases (show 0 ≤ k₁ x from connectedComponentIn_subset X₁ z hx.2).lt_or_eq with h | h
          · have hX : X₁ ∈ 𝓝 x := mem_of_superset (hk₁.isOpen_pos.mem_nhds h)
              fun y (hy : 0 < k₁ y) => hy.le
            rw [nhdsWithin_eq_nhds.2 hX] at hxD
            exact mem_nhdsWithin_of_mem_nhds hxD
          · rwa [nhdsWithin_eq_iff_eventuallyEq.2 (hoff x (hKM x (hDedge x hx.2 h.symm))).1])
        ⟨z, mem_connectedComponentIn (show z ∈ X from hz.ge), hzD⟩
    have hwD := hCD hwz
    refine hDedge w hwD ((show 0 ≤ k₁ w from connectedComponentIn_subset X₁ z hwD).eq_or_lt.elim
      Eq.symm fun hpos => ?_)
    refine absurd hw (ne_of_gt (show w ∈ {x | 0 < k x} from ?_))
    rw [← hk.interior_eq]
    exact interior_maximal (fun y (hy : 0 < k₁ y) => hX₁ (show 0 ≤ k₁ y from hy.le))
      hk₁.isOpen_pos hpos
  intro z w hz hw hwz
  by_cases hzb : z ∈ connectedComponentIn Z b
  · by_cases hwb : w ∈ connectedComponentIn Z b
    · rwa [← connectedComponentIn_eq hzb]
    · have hzw := key w z hw hwb hz
        (connectedComponentIn_eq hwz ▸ mem_connectedComponentIn (show z ∈ X from hz.ge))
      exact connectedComponentIn_eq hzw ▸ mem_connectedComponentIn (show w ∈ Z from hw)
  · exact key z w hz hzb hw hwz

variable [SigmaCompactSpace N]

/-- A proper side in which spheres bound balls, into which discs retreat from the manifold and
which holds no stage has connected edge in each component. -/
theorem hasConnectedEdges_of_isCompactSide (hh : IsCompactSide h)
    (hb : SpheresBoundBalls {x | 0 < h x}) (hr : DiscsRetreat univ {x | 0 ≤ h x})
    (hne : {x | 0 ≤ h x} ≠ univ)
    (hno : ∀ c, IsStage univ c → ¬ {x | 0 ≤ c x} ⊆ {x | 0 ≤ h x}) : HasConnectedEdges h := by
  refine IsCompactSide.induction_disc (Q := fun h => DiscsRetreat univ {x | 0 ≤ h x} →
      {x | 0 ≤ h x} ≠ univ → (∀ c, IsStage univ c → ¬ {x | 0 ≤ c x} ⊆ {x | 0 ≤ h x}) →
      HasConnectedEdges h) (R := fun h ε => IsShrinkHeight h ε) (fun h hh => hh.exists_shrink)
    (fun h hh hb hi hr hne hno => ?_) ?_ hh hb hr hne hno
  · have := hh.locallyPathConnectedSpace
    intro x y hx hy hxy
    obtain ⟨c, hc, hc0, hcp, hcz⟩ := hh.exists_component (x := x) hx.ge
    have hP : ∃ z, connectedComponentIn {z | 0 ≤ h z} x =
        connectedComponentIn {z | 0 ≤ h z} z := ⟨x, rfl⟩
    have hcc : IsConnected {z | 0 ≤ c z} := hc0 ▸
      (⟨⟨x, mem_connectedComponentIn (show x ∈ {z | 0 ≤ h z} from hx.ge)⟩,
        isPreconnected_connectedComponentIn⟩ : IsConnected _)
    have hcb : SpheresBoundBalls {z | 0 < c z} := hcp ▸ hb.component hP
    have hcx : c x = 0 := hcz.superset ⟨mem_connectedComponentIn hx.ge, hx⟩
    -- not being a stage, the component has a sphere in its edge
    obtain ⟨z, hz, ⟨q⟩⟩ : ∃ z, c z = 0 ∧ Nonempty (connectedComponentIn {w | c w = 0} z ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      by_contra! hall
      exact hno c ⟨hc, hcc, subset_univ _, hcb, hc0 ▸ hr.component hP,
        hi.component hP hc0 hcz, ⟨x, hcx⟩, hall⟩
        (hc0.trans_subset (connectedComponentIn_subset _ _))
    let T : Sutured.Piece N :=
      { height := c
        sign := fun _ => 2
        filled := ∅
        isCompactSide := hc
        contMDiff_sign := contMDiff_const
        transverse := fun _ _ h2 => by norm_num at h2
        isConnected := hcc
        filled_subset := empty_subset _
        filled_components := fun _ hw => hw.elim }
    obtain ⟨f⟩ := Sutured.Piece.nonempty_edge_homeomorph_sphere (Q := T) hcb hz ⟨q⟩
    have : ConnectedSpace T.edge :=
      have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        isConnected_iff_connectedSpace.1 (isConnected_sphere
          (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
      f.symm.surjective.connectedSpace f.symm.continuous
    exact (isPreconnected_iff_preconnectedSpace.2 inferInstance :
      IsPreconnected T.edge).subset_connectedComponentIn (show x ∈ T.edge from hcx)
        (fun w hw => (hcz.subset hw).2) (hcz.superset ⟨hxy, hy⟩)
  · intro h ε e τ h₁ hh _ hε hs hhε _ he _ hc _ ih hr hne hno
    have hh₁ : IsCompactSide h₁ := hc.isCompactSide he hhε
    obtain ⟨hsub₁, hr₁⟩ := hc.discsRetreat he hh hh₁ hε hs
    have hsub : {x | 0 ≤ h₁ x} ⊆ {x | 0 ≤ h x} :=
      hsub₁.trans fun x (hx : 0 < h x) => hx.le
    exact hasConnectedEdges_of_isShrinkHeight hs (hasConnectedEdges_of_isHandleCut hhε hh₁ he hc (ih (hr.trans hr₁ hsub)
      (fun hu => hne (univ_subset_iff.1 (hu ▸ hsub)))
      fun c hc' hsubc => hno c hc' (hsubc.trans hsub)))

section Piece

open Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N] {P : Piece N}

/-- A piece in which spheres bound balls, into which discs retreat from the manifold and whose side
holds no chain of stages has connected edge. -/
theorem isConnected_edge_of_not_hasChain
    (hb : Chartwise.SpheresBoundBalls {x | 0 < P.height x})
    (hr : Chartwise.DiscsRetreat univ P.side) (hne : P.side ≠ univ)
    (hno : ∀ n, ¬ P.HasChain n) : IsConnected P.edge := by
  have hedges := hasConnectedEdges_of_isCompactSide P.isCompactSide hb hr hne fun c hc hcs =>
    hno 0 ⟨fun _ => c, fun _ => 1,
      { isCompactSide := fun _ _ => hc.isCompactSide
        isConnected := fun _ _ => hc.isConnected
        zero_subset := subset_univ _
        nested := fun j hj => absurd hj (Nat.not_lt_zero j)
        exists_disc_in_edge := fun _ _ f hf hfO hfz =>
          hc.discsRetreat.trans hc.hasInjectiveEdge.discsRetreat (fun x hx => Eq.ge hx) f hf
            hfO hfz
        not_sphere := fun _ _ => hc.not_sphere
        continuousOn := fun j hj => absurd hj (Nat.not_lt_zero j)
        exists_lift_rim := fun j hj => absurd hj (Nat.not_lt_zero j)
        exists_lift_succ := fun j hj => absurd hj (Nat.not_lt_zero j)
        not_exists_lift_edge := fun j hj => absurd hj (Nat.not_lt_zero j) }, hcs⟩
  obtain ⟨x, hx⟩ := P.isCompactSide.nonempty_edge P.isConnected.nonempty hne
  refine ⟨⟨x, hx⟩, isPreconnected_of_forall x fun y hy => ⟨connectedComponentIn P.edge x,
    connectedComponentIn_subset _ _, mem_connectedComponentIn hx,
    hedges x y hx hy (P.isConnected.isPreconnected.subset_connectedComponentIn
      (show 0 ≤ P.height x from hx.ge) subset_rfl (show 0 ≤ P.height y from hy.ge)),
    isPreconnected_connectedComponentIn⟩⟩

end Piece

end FloerLinks.Detection

end
