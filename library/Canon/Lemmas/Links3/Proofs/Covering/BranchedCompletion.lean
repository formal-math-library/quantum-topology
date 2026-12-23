import Canon.Lemmas.BranchedCover.GreatCircleCover
import Canon.Lemmas.CassonGordon.SliceCover.DoubleCoverExists
import Canon.Lemmas.CassonGordon.SliceCover.RadialHomotopy
import Canon.Lemmas.Links3.Covering.FoxCompletion

/-!
# Completing a covering by its branch set

The proofs on Casson–Gordon invariants turn a covering `p` of the complement of a closed set `Z`
into a branched covering by adding the points of `Z`: this is `CassonGordon.Completion`. The
official completion `Published3.FoxCompletion` is the one of Fox, which may have several points over
a point of `Z`. For coverings with finite fibres the two completions are the same exactly when the
covering is connected near `Z`, and then so are their projections and the maps induced by an
involution of the covering. The double coverings to which the proofs apply
`CassonGordon.Completion` are connected near `Z`.

## Main definitions and results

* `IsConnectedNear p`: the points of `Z` have small neighbourhoods over which `p` is connected.
* `exists_homeomorph`: the comparison.
* `exists_homeomorph_iff`: the completions agree only for coverings that are connected near `Z`.
* `isConnectedNear_plane`: it applies to a connected double covering of the complement of a flat
  plane in an acyclic space of dimension four.
-/

open Set Topology Filter Metric CassonGordon CassonGordon.Completion

namespace Published3.Links.BranchedCompletion

section

variable {X : Type} [TopologicalSpace X] {Z : Set X} {E : Type} [TopologicalSpace E] {p : E → ↥Zᶜ}

/-- The covering `p` of the complement of `Z` is connected near `Z`: every point of `Z` has
arbitrarily small open neighbourhoods with connected preimage. -/
def IsConnectedNear (p : E → ↥Zᶜ) : Prop :=
  ∀ z ∈ Z, ∀ N ∈ 𝓝 z, ∃ U ⊆ N, IsOpen U ∧ z ∈ U ∧ IsConnected {a | (p a : X) ∈ U}

/-- The completion has small open sets whose parts in the covering are connected. -/
theorem hasBasis_nhds [LocallyConnectedSpace E] (hp : Continuous p) (h : IsConnectedNear p)
    (y : Completion p) :
    (𝓝 y).HasBasis (fun V => IsOpen V ∧ y ∈ V ∧ IsConnected (ofCover ⁻¹' V)) id := by
  refine ⟨fun N => ⟨fun hN => ?_, fun ⟨V, ⟨hV, hyV, _⟩, hVN⟩ =>
    mem_of_superset (hV.mem_nhds hyV) hVN⟩⟩
  rcases exists_eq y with ⟨a, rfl⟩ | ⟨z, rfl⟩
  · obtain ⟨W, ⟨hW, haW, hWc⟩, hWN⟩ := (LocallyConnectedSpace.open_connected_basis a).mem_iff.1
      ((isOpenEmbedding_ofCover hp).continuous.continuousAt.preimage_mem_nhds hN)
    exact ⟨ofCover '' W, ⟨isOpen_image_ofCover hW, mem_image_of_mem _ haW,
      by rwa [ofCover_injective.preimage_image]⟩, image_subset_iff.2 hWN⟩
  · rw [nhds_ofBranch] at hN
    obtain ⟨N', hN', hN⟩ := hN
    obtain ⟨U, hUN, hU, hzU, hUc⟩ := h z z.2 N' hN'
    exact ⟨proj ⁻¹' U, ⟨hU.preimage continuous_proj, hzU, hUc⟩, (preimage_mono hUN).trans hN⟩

/-- The covering is dense in the completion. -/
theorem denseRange_ofCover [LocallyConnectedSpace E] (hp : Continuous p) (h : IsConnectedNear p) :
    DenseRange (ofCover (p := p)) := fun y =>
  (mem_closure_iff_nhds_basis' (hasBasis_nhds hp h y)).2 fun _ ⟨_, _, hV⟩ =>
    let ⟨a, ha⟩ := hV.nonempty
    ⟨_, ha, mem_range_self a⟩

/-- The completion is locally connected. -/
theorem locallyConnectedSpace [LocallyConnectedSpace E] (hp : Continuous p)
    (h : IsConnectedNear p) : LocallyConnectedSpace (Completion p) := by
  refine locallyConnectedSpace_of_connected_bases (fun _ V => V) _ (hasBasis_nhds hp h)
    fun y V ⟨hV, _, hVc⟩ => ?_
  refine (hVc.isPreconnected.image _
    (isOpenEmbedding_ofCover hp).continuous.continuousOn).subset_closure
    (image_preimage_subset _ _) ?_
  rw [image_preimage_eq_inter_range]
  exact (denseRange_ofCover hp h).open_subset_closure_inter hV

/-- The map induced by a covering transformation extends it. -/
theorem deck_of {h : E → X} (T : E ≃ₜ E) (hT : ∀ a, h (T a) = h a) (a : E) :
    FoxCompletion.deck T hT (FoxCompletion.of h a) = FoxCompletion.of h (T a) :=
  FoxCompletion.ext (hT a).symm fun U hU _ => by
    have h1 : T '' (h ⁻¹' U) = h ⁻¹' U := by
      ext b
      rw [T.image_eq_preimage_symm, mem_preimage, mem_preimage, mem_preimage, ← hT,
        T.apply_symm_apply]
    exact (T.image_connectedComponentIn hU).trans (congrArg (connectedComponentIn · (T a)) h1)

/-- **Completions of a covering.** For a covering with finite fibres of the complement of a closed
set `Z`, connected near `Z`, the completion by the points of `Z` is homeomorphic to the official
completion. The homeomorphism is the identity on the covering. It carries the projection to the
official one, and the involution given by one of the covering to the official map that this
induces. -/
theorem exists_homeomorph [T2Space X] [T2Space E] [LocallyConnectedSpace E] (hZ : IsClosed Z)
    (hp : IsCoveringMap p) (hfin : ∀ x, Finite (p ⁻¹' {x})) (h : IsConnectedNear p) :
    ∃ e : Completion p ≃ₜ FoxCompletion (fun a => (p a : X)),
      (∀ a, e (ofCover a) = FoxCompletion.of _ a) ∧
      (∀ u, FoxCompletion.proj _ (e u) = Completion.proj u) ∧
      ∀ (T : E ≃ₜ E) (hT : ∀ a, T (T a) = a) (hpT : ∀ a, p (T a) = p a) (u : Completion p),
        e (Completion.involution T hT hpT u) =
          FoxCompletion.deck T (fun a => congrArg Subtype.val (hpT a)) (e u) := by
  have := locallyConnectedSpace hp.continuous h
  have : T2Space (Completion p) := t2Space
  have hproper := isProperMap_proj hp hZ hfin
  have hfib : ∀ x, (Completion.proj (p := p) ⁻¹' {x}).Finite := fun x => by
    by_cases hx : x ∈ Z
    · refine (finite_singleton (ofBranch ⟨x, hx⟩)).subset ?_
      rintro u rfl
      exact eq_ofBranch_of_proj_mem hx
    · have := hfin ⟨x, hx⟩
      refine ((p ⁻¹' {⟨x, hx⟩}).toFinite.image ofCover).subset ?_
      rintro u rfl
      obtain ⟨a, rfl⟩ := exists_ofCover_of_proj_notMem hx
      exact ⟨a, rfl, rfl⟩
  obtain ⟨e, he, hof⟩ : ∃ e : Completion p ≃ₜ FoxCompletion (fun a => (p a : X)),
      (∀ u, FoxCompletion.proj _ (e u) = Completion.proj u) ∧
        ∀ a, e (ofCover a) = FoxCompletion.of _ a :=
    FoxCompletion.exists_homeomorph (i := ofCover) hproper
      (fun y => BranchedCover.hasBasis_connectedComponentIn_preimage continuous_proj
        hproper.isClosedMap y (hfib _)) (isOpenEmbedding_ofCover hp.continuous).continuous
      (denseRange_ofCover hp.continuous h) (hasBasis_nhds hp.continuous h)
  refine ⟨e, hof, he, fun T hT hpT u => ?_⟩
  rcases exists_eq u with ⟨a, rfl⟩ | ⟨z, rfl⟩
  · exact (hof (T a)).trans ((deck_of T _ a).symm.trans (congrArg _ (hof a).symm))
  · obtain ⟨v, hv⟩ := e.surjective (FoxCompletion.deck T (fun a => congrArg Subtype.val (hpT a))
      (e (ofBranch z)))
    have hvz : Completion.proj v = z := by
      rw [← he, hv]
      exact he (ofBranch z)
    rw [← hv, eq_ofBranch_of_proj_mem (u := v) (hvz ▸ z.2)]
    exact congrArg (fun z => e (ofBranch z)) (Subtype.ext hvz.symm)

/-- If the two completions of a covering with finite fibres agree, then the covering is connected
near `Z`. -/
theorem isConnectedNear_of_homeomorph [T2Space X] [T2Space E] [LocallyConnectedSpace E]
    (hZ : IsClosed Z) (hp : IsCoveringMap p) (hfin : ∀ x, Finite (p ⁻¹' {x}))
    (e : Completion p ≃ₜ FoxCompletion (fun a => (p a : X)))
    (hof : ∀ a, e (ofCover a) = FoxCompletion.of _ a)
    (he : ∀ u, FoxCompletion.proj _ (e u) = Completion.proj u) : IsConnectedNear p := by
  intro z hz N hN
  obtain ⟨W, hWN, hW, hzW⟩ := mem_nhds_iff.1 hN
  have hzy : FoxCompletion.proj _ (e (ofBranch ⟨z, hz⟩)) = z := he _
  -- the component over `W` of the point over `z`
  have hyW : FoxCompletion.proj _ (e (ofBranch ⟨z, hz⟩)) ∈ (⟨W, hW⟩ : TopologicalSpace.Opens X) :=
    hzy.symm ▸ hzW
  obtain ⟨x, hx, hK⟩ := (e (ofBranch ⟨z, hz⟩)).2.1 ⟨⟨W, hW⟩, hyW⟩
  have hF : IsOpen {a | (p a : X) ∈ W} :=
    hW.preimage (continuous_subtype_val.comp hp.continuous)
  set K := connectedComponentIn {a | (p a : X) ∈ W} x with hKdef
  have hKo : IsOpen K := hF.connectedComponentIn
  have hB : IsOpen {w : FoxCompletion (fun a => (p a : X)) |
      ∃ h : w.1.1 ∈ (⟨W, hW⟩ : TopologicalSpace.Opens X), w.1.2 ⟨⟨W, hW⟩, h⟩ = K} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨⟨W, hW⟩, _, rfl⟩
  have hBy := (hB.preimage e.continuous).mem_nhds
    (show ofBranch ⟨z, hz⟩ ∈ e ⁻¹' _ from ⟨hyW, hK⟩)
  rw [nhds_ofBranch] at hBy
  obtain ⟨V', hV', hVB⟩ := hBy
  obtain ⟨V, hVV, hV, hzV⟩ := mem_nhds_iff.1 hV'
  have hVK : ∀ a, (p a : X) ∈ V → a ∈ K := fun a ha => by
    obtain ⟨h1, h2⟩ := hVB (show ofCover a ∈ Completion.proj ⁻¹' V' from hVV ha)
    have h3 : (p a : X) ∈ W := (he (ofCover a)).subst (motive := (· ∈ W)) h1
    have h4 := (FoxCompletion.component_congr (hof a) ⟨W, hW⟩ h1 h3).symm.trans h2
    exact h4 ▸ mem_connectedComponentIn (F := {a | (p a : X) ∈ W}) h3
  -- the points over which all of the covering belongs to this component
  have hO : IsOpen (ofCover '' K ∪ Completion.proj (p := p) ⁻¹' V) :=
    (isOpen_image_ofCover hKo).union (hV.preimage continuous_proj)
  set D : Set X := (Completion.proj '' (ofCover '' K ∪ Completion.proj (p := p) ⁻¹' V)ᶜ)ᶜ with hD
  have hDo : IsOpen D :=
    ((isProperMap_proj hp hZ hfin).isClosedMap _ hO.isClosed_compl).isOpen_compl
  have hDmem : ∀ a, (p a : X) ∈ D ↔ ∀ b, p b = p a → b ∈ K := by
    refine fun a => ⟨fun h b hb => ?_, fun h ⟨u, hu, hua⟩ => ?_⟩
    · by_contra hbK
      refine h ⟨ofCover b, ?_, congrArg Subtype.val hb⟩
      rintro (⟨c, hc, hcb⟩ | hbV)
      · exact hbK (ofCover_injective hcb ▸ hc)
      · exact hbK (hVK b hbV)
    · obtain ⟨b, rfl⟩ := exists_ofCover_of_proj_notMem (hua ▸ (p a).2)
      exact hu (Or.inl ⟨b, h b (Subtype.ext hua), rfl⟩)
  -- the component contains all points of the covering over the points that it contains
  have hKW : K ⊆ {a | (p a : X) ∈ W} := connectedComponentIn_subset _ _
  have hL : IsOpen ({a | (p a : X) ∈ W} \ K) := isOpen_iff_forall_mem_open.2 fun b hb =>
    ⟨_, fun c hc => ⟨connectedComponentIn_subset _ _ hc, fun hcK => hb.2 <| by
      rw [hKdef, connectedComponentIn_eq hcK, ← connectedComponentIn_eq hc]
      exact mem_connectedComponentIn hb.1⟩, hF.connectedComponentIn, mem_connectedComponentIn hb.1⟩
  have hKD : K ⊆ {a | (p a : X) ∈ D} := by
    refine (isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn _ _
      (hDo.preimage (continuous_subtype_val.comp hp.continuous))
      ((hp.isLocalHomeomorph.isOpenMap _ hL).preimage hp.continuous)
      (fun a ha => ?_) ?_).resolve_right fun h => ?_
    · by_cases haD : (p a : X) ∈ D
      · exact Or.inl haD
      · rw [hDmem] at haD
        push Not at haD
        obtain ⟨b, hb, hbK⟩ := haD
        exact Or.inr ⟨b, ⟨show (p b : X) ∈ W from hb ▸ hKW ha, hbK⟩, hb⟩
    · exact eq_empty_of_forall_notMem fun a ⟨_, haD, b, hb, hba⟩ => hb.2 ((hDmem a).1 haD b hba)
    · have hyV : FoxCompletion.proj _ (e (ofBranch ⟨z, hz⟩)) ∈
          (⟨V, hV⟩ : TopologicalSpace.Opens X) := hzy.symm ▸ hzV
      obtain ⟨a, ha, -⟩ := (e (ofBranch ⟨z, hz⟩)).2.1 ⟨⟨V, hV⟩, hyV⟩
      obtain ⟨b, hb, hba⟩ := h (hVK a ha)
      exact hb.2 (hVK b (show (p b : X) ∈ V from hba ▸ ha))
  refine ⟨W ∩ D, inter_subset_left.trans hWN, hW.inter hDo, ⟨hzW, ?_⟩, ?_⟩
  · rintro ⟨u, hu, huz⟩
    exact hu (Or.inr (show Completion.proj u ∈ V from huz ▸ hzV))
  · have h : {a | (p a : X) ∈ W ∩ D} = K :=
      Subset.antisymm (fun a ha => (hDmem a).1 ha.2 a rfl) fun a ha => ⟨hKW ha, hKD ha⟩
    rw [h]
    exact ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩

/-- **The completions agree only for coverings that are connected near `Z`.**  The completion of a
covering with finite fibres by the points of `Z` is the official one, over the space and under the
covering, exactly when the covering is connected near `Z`. -/
theorem exists_homeomorph_iff [T2Space X] [T2Space E] [LocallyConnectedSpace E] (hZ : IsClosed Z)
    (hp : IsCoveringMap p) (hfin : ∀ x, Finite (p ⁻¹' {x})) :
    (∃ e : Completion p ≃ₜ FoxCompletion (fun a => (p a : X)),
      (∀ a, e (ofCover a) = FoxCompletion.of _ a) ∧
        ∀ u, FoxCompletion.proj _ (e u) = Completion.proj u) ↔ IsConnectedNear p :=
  ⟨fun ⟨e, hof, he⟩ => isConnectedNear_of_homeomorph hZ hp hfin e hof he, fun h =>
    let ⟨e, hof, he, _⟩ := exists_homeomorph hZ hp hfin h
    ⟨e, hof, he⟩⟩

end

section

variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X] {f : ℝ × ℝ → X}
  {E : Type} [TopologicalSpace E] [PathConnectedSpace E] {p : E → ↥(range f)ᶜ}

/-- A connected double covering of the complement of a flat plane in an acyclic space is connected
near the plane. -/
theorem isConnectedNear_plane (hf : IsClosedEmbedding f)
    (hflat : ∀ q, TopManifold.HasFlatChartAt 4 2 (range f) (f q))
    (hX : SingularHomology.IsAcyclic (ModuleCat.of ℤ ℤ) (univ : Set X)) (hp : IsCoveringMap p)
    (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2) : IsConnectedNear p := by
  rintro _ ⟨q, rfl⟩ N hN
  obtain ⟨e, r, hr, hsub, he⟩ := exists_tube_square hf hflat q
  have hq : (q, (0 : EuclideanSpace ℝ (Fin 2))) ∈ e.source :=
    hsub ⟨mem_ball_self hr, mem_ball_self hr⟩
  have heq : e (q, 0) = f q := (he _ hq).2 rfl
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1
    ((e.continuousAt hq).preimage_mem_nhds (heq.symm ▸ hN))
  have hs : 0 < min r δ := lt_min hr hδ
  have hsub' : ball q (min r δ) ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) (min r δ) ⊆ e.source :=
    (Set.prod_mono (ball_subset_ball (min_le_left _ _))
      (ball_subset_ball (min_le_left _ _))).trans hsub
  refine ⟨e '' (ball q (min r δ) ×ˢ ball 0 (min r δ)), ?_,
    e.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_ball) hsub',
    ⟨(q, 0), ⟨mem_ball_self hs, mem_ball_self hs⟩, heq⟩, ?_⟩
  · rw [ball_prod_same]
    exact image_subset_iff.2 ((ball_subset_ball (min_le_right _ _)).trans hδN)
  · obtain ⟨φ, -⟩ := exists_homeomorph_squareModel hf hflat hX hp h2 he hs hsub'
    have := pathConnectedSpace_preimage_planeSq hs
    have : PathConnectedSpace ↥(ball q (min r δ)) :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_ball _ _).isPathConnected ⟨q, mem_ball_self hs⟩)
    have := φ.surjective.pathConnectedSpace φ.continuous
    exact (isPathConnected_iff_pathConnectedSpace.2 this).isConnected

end

end Published3.Links.BranchedCompletion
