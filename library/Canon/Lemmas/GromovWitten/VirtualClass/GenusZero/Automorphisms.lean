/-
Stable curves of genus zero have no automorphisms.
-/
import Canon.Lemmas.Combinatorics.AcyclicAutomorphism
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GraphCut.Basic
import Canon.Lemmas.StableMappingClass.Recon.Automorphisms

/-!
# Stable curves of genus zero have no automorphisms

The components of a curve of genus zero form a tree, two of them joined if they meet in a node.  An
automorphism of a stable curve fixes the leaves, which carry marks, so every component and every
branch of a node; so it fixes three points of every component, a sphere.

## Main results

* `isTree_componentGraph`: the components of a curve of genus zero form a tree.
* `automorphisms_eq_bot_of_genus_zero`.
-/

open Function Set
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

/-- An automorphism that fixes more than `2g + 2` points of a component of genus `g` is the identity
there. -/
theorem apply_eq_self_of_lt_ncard {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [CompactSpace X] (e : RiemannSurface.Biholomorph X X) {S : Set X}
    (hS : ∀ y ∈ S, e.toEquiv y = y) {x : X}
    (h : 2 * Surface.genus (connectedComponent x) + 2 < (S ∩ connectedComponent x).ncard) :
    e.toEquiv x = x := by
  have := ChartedSpace.locallyConnectedSpace ℂ X
  let K : TopologicalSpace.Opens X := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨p, hp, hpx⟩ := nonempty_of_ncard_ne_zero (Nat.ne_zero_of_lt h)
  have hK : ∀ {f : X → X}, Continuous f → f p = p → ∀ y ∈ connectedComponent x,
      f y ∈ connectedComponent x := fun hf hfp y hy => by
    rw [connectedComponent_eq hpx] at hy ⊢
    exact hfp ▸ hf.mapsTo_connectedComponent p hy
  have hKe : ∀ y, y ∈ K ↔ e.toEquiv y ∈ K := fun y =>
    ⟨hK e.mdifferentiable_toFun.continuous (hS p hp) y, fun hy => e.toEquiv.symm_apply_apply y ▸
      hK e.mdifferentiable_invFun.continuous (e.toEquiv.symm_apply_eq.2 (hS p hp).symm) _ hy⟩
  have hval : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : K → X) :=
    contMDiff_subtype_val.mdifferentiable one_ne_zero
  let f : RiemannSurface.Biholomorph K K :=
    { e.toEquiv.subtypeEquiv hKe with
      mdifferentiable_toFun := fun y => mdifferentiableWithinAt_univ.1
        ((ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).1 (mdifferentiableWithinAt_univ.2
          (e.mdifferentiable_toFun.comp hval y)))
      mdifferentiable_invFun := fun y => mdifferentiableWithinAt_univ.1
        ((ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).1 (mdifferentiableWithinAt_univ.2
          (e.mdifferentiable_invFun.comp hval y))) }
  by_contra hne
  obtain ⟨hfin, hle⟩ := ncard_fixedPoints_le f fun hf =>
    hne (congrArg Subtype.val (Equiv.congr_fun hf ⟨x, mem_connectedComponent⟩))
  have hsub : S ∩ connectedComponent x ⊆ Subtype.val '' {y | f.toEquiv y = y} := fun y hy =>
    ⟨⟨y, hy.2⟩, Subtype.ext (hS y hy.1), rfl⟩
  exact h.not_ge ((ncard_le_ncard hsub (hfin.image _)).trans ((ncard_image_le hfin).trans hle))

variable {g n : ℕ}

/-- The graph of the components of the normalisation, joined if they meet in a node. -/
def componentGraph (C : StableNodalCurve g n) : SimpleGraph (ConnectedComponents C.carrier) :=
  SimpleGraph.fromEdgeSet (Sym2.map ConnectedComponents.mk '' C.nodePairs)

/-- The components of a curve form a connected graph. -/
theorem connected_componentGraph (C : StableNodalCurve g n) : (componentGraph C).Connected := by
  classical
  have := C.compactSpace
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  have : DiscreteTopology (ConnectedComponents C.carrier) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  obtain ⟨p⟩ := C.connected.toNonempty
  refine (SimpleGraph.connected_iff _).2 ⟨fun K L => ?_, ⟨ConnectedComponents.mk p.out⟩⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe L
  have h := constant_of_eq_on_nodePairs C
    (F := fun z => decide ((componentGraph C).Reachable (ConnectedComponents.mk x)
      (ConnectedComponents.mk z)))
    ((continuous_of_discreteTopology (f := fun K => decide ((componentGraph C).Reachable
      (ConnectedComponents.mk x) K))).comp ConnectedComponents.continuous_coe)
    (fun z hz a ha b hb => ?_) x y
  · simpa using h
  · have hab : (componentGraph C).Reachable a b := by
      by_cases hK : ConnectedComponents.mk a = ConnectedComponents.mk b
      · rw [hK]
      · refine SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨z, hz, ?_⟩, hK⟩)
        rw [(Sym2.mem_and_mem_iff fun h => hK (congrArg _ h)).1 ⟨ha, hb⟩, Sym2.map_mk]
    exact decide_eq_decide.2 ⟨fun h => h.trans hab, fun h => h.trans hab.symm⟩

/-- **The components of a curve of genus zero form a tree**: two of them meet in at most one node,
and none meets itself. -/
theorem isTree_componentGraph (C : StableNodalCurve 0 n) : (componentGraph C).IsTree ∧
    InjOn (Sym2.map ConnectedComponents.mk) C.nodePairs ∧
      ∀ z ∈ C.nodePairs, ¬(z.map ConnectedComponents.mk).IsDiag := by
  have := finite_connectedComponents_carrier C
  have hfin : C.nodePairs.Finite := finite_range _
  have hsub : (componentGraph C).edgeSet ⊆ Sym2.map ConnectedComponents.mk '' C.nodePairs :=
    (SimpleGraph.edgeSet_fromEdgeSet _).trans_subset sdiff_subset
  have h1 := (connected_componentGraph C).card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq] at h1
  have h2 := C.genus_eq
  have h3 := ncard_nodePairs C
  have h4 := ncard_image_le (f := Sym2.map ConnectedComponents.mk) hfin
  have h5 := ncard_le_ncard hsub (hfin.image _)
  refine ⟨SimpleGraph.isTree_iff_connected_and_card.2 ⟨connected_componentGraph C, ?_⟩,
    injOn_of_ncard_image_eq (by omega) hfin, fun z hz => ?_⟩
  · rw [Nat.card_coe_set_eq]
    omega
  · refine SimpleGraph.not_isDiag_of_mem_edgeSet (componentGraph C) ?_
    rw [eq_of_subset_of_ncard_le hsub (by omega) (hfin.image _)]
    exact mem_image_of_mem _ hz

/-- **A stable curve of genus zero has no automorphism but the identity.** -/
theorem automorphisms_eq_bot_of_genus_zero (C : StableNodalCurve 0 n) : automorphisms C = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => ?_
  obtain ⟨e, he, rfl⟩ := mem_automorphisms.1 hσ
  have := C.compactSpace
  have := finite_connectedComponents_carrier C
  obtain ⟨htree, hinj, hdiag⟩ := isTree_componentGraph C
  have hthree : ∀ x, 2 * Surface.genus (connectedComponent x) + 2 <
      ((range C.mark ∪ C.branchSet) ∩ connectedComponent x).ncard := fun x => by
    have h1 := three_le_genus_add_ncard C x
    have h2 := genus_component_le C x
    omega
  have hends : ∀ {a b}, s(a, b) ∈ C.nodePairs →
      (a : ConnectedComponents C.carrier) ≠ ConnectedComponents.mk b :=
    fun h hab => hdiag _ h (by simpa using hab)
  -- the map of the tree
  have hc := e.mdifferentiable_toFun.continuous
  have hφ : Injective hc.connectedComponentsMap := fun K L h => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe L
    have h' := congrArg e.mdifferentiable_invFun.continuous.connectedComponentsMap h
    change ConnectedComponents.mk (e.toEquiv.symm (e.toEquiv x)) =
      ConnectedComponents.mk (e.toEquiv.symm (e.toEquiv y)) at h'
    simpa using h'
  let φ : componentGraph C →g componentGraph C :=
    { toFun := hc.connectedComponentsMap
      map_rel' := fun {K L} h => by
        obtain ⟨⟨z, hz, hzK⟩, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).1 h
        refine (SimpleGraph.fromEdgeSet_adj _).2
          ⟨⟨z.map e.toEquiv, he.1 ▸ mem_image_of_mem _ hz, ?_⟩, hφ.ne hne⟩
        rw [← Sym2.map_mk, ← hzK, Sym2.map_map, Sym2.map_map]
        rfl }
  have hfix : ∀ x, (e.toEquiv x : ConnectedComponents C.carrier) =
      ConnectedComponents.mk x := fun x => by
    refine htree.isAcyclic.map_eq_self (φ := φ) hφ (fun K hK => ?_) (ConnectedComponents.mk x)
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    by_contra hne
    -- a leaf that is moved carries branches only, so two, which end in two neighbours
    have hsub : (range C.mark ∪ C.branchSet) ∩ connectedComponent x ⊆
        C.branchSet ∩ connectedComponent x := by
      rintro _ ⟨⟨i, rfl⟩ | hy, hyx⟩
      · refine absurd ?_ hne
        rw [← ConnectedComponents.coe_eq_coe'.2 hyx]
        exact congrArg ConnectedComponents.mk (he.2 i).symm
      · exact ⟨hy, hyx⟩
    obtain ⟨a, ha, b, hb, hab⟩ := (one_lt_ncard_iff_nontrivial_and_finite.1
      (Nat.lt_of_le_of_lt (by omega) (hthree x))).1.mono hsub
    obtain ⟨_, hz, a', rfl⟩ := mem_branchSet_iff.1 ha.1
    obtain ⟨_, hw, b', rfl⟩ := mem_branchSet_iff.1 hb.1
    have hax : (a : ConnectedComponents C.carrier) = ConnectedComponents.mk x :=
      ConnectedComponents.coe_eq_coe'.2 ha.2
    have hbx : (b : ConnectedComponents C.carrier) = ConnectedComponents.mk x :=
      ConnectedComponents.coe_eq_coe'.2 hb.2
    have h' : (a' : ConnectedComponents C.carrier) = ConnectedComponents.mk b' :=
      hK ((SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨_, hz, by simp [hax]⟩, hax ▸ hends hz⟩)
        ((SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨_, hw, by simp [hbx]⟩, hbx ▸ hends hw⟩)
    have hzw := hinj hz hw (by simp [hax, hbx, h'])
    rcases Sym2.eq_iff.1 hzw with h | h
    · exact hab h.1
    · exact hends hw (by rw [← h.1, hax, hbx])
  have hbranch : ∀ x ∈ range C.mark ∪ C.branchSet, e.toEquiv x = x := by
    rintro x (⟨i, rfl⟩ | hx)
    · exact (he.2 i).symm
    · obtain ⟨z, hz, hxz⟩ := mem_branchSet_iff.1 hx
      have hze : z.map e.toEquiv = z := hinj (he.1 ▸ mem_image_of_mem _ hz) hz (by
        rw [Sym2.map_map]
        exact Sym2.map_congr fun y _ => hfix y)
      obtain ⟨y, rfl⟩ := hxz
      have := hze ▸ Sym2.mem_map.2 ⟨_, Sym2.mem_mk_left x y, rfl⟩
      exact (Sym2.mem_iff.1 this).resolve_right fun h => hends hz (h ▸ (hfix x).symm)
  exact Equiv.ext fun x => apply_eq_self_of_lt_ncard e hbranch (hthree x)

end StableMappingClass.Moduli
