/-
The components of fibred submanifolds, and the existence of a characteristic one.
-/
import Canon.Lemmas.SkeinStructure.Guts.GutsEuler
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Manifold3.CharacteristicSubmanifold

/-!
# Components of fibred submanifolds

In a compact connected manifold a fibred submanifold has finitely many components, as each of
them either contains an annulus of the frontier or is the whole manifold, and what is left on
leaving one out is fibred.  Joining a product region brings no new frontier, and a larger fibred
submanifold without new frontier has no more components and fewer frontier annuli.  So among the
fibred submanifolds that absorb every other one, one with fewest components and annuli together is
irredundant and full, hence characteristic.

## Main results

* `SkeinStructure.Guts.finite_components_of_isFibred`: finitely many components.
* `SkeinStructure.Guts.isFibred_sdiff_component`: one component can be left out.
* `SkeinStructure.Guts.ncard_frontier_lt_of_isFibred`: a larger fibred submanifold without new
  frontier has fewer frontier annuli.
* `SkeinStructure.Guts.frontier_union_subset_of_isProductRegion`: product regions bring no new
  frontier.
* `SkeinStructure.Guts.exists_isCharacteristicSubmanifold_of_absorbing`: the reduction.
-/

open Set Topology TopManifold Manifold3
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P C : Set X}

/-- An essential annulus is connected. -/
theorem isPreconnected_of_isEssentialAnnulus {A : Set X} (hA : IsEssentialAnnulus P A) :
    IsPreconnected A := by
  obtain ⟨c, hc, rfl, -⟩ := hA
  exact isPreconnected_range (hc.continuous.comp (by fun_prop))

/-- A piece of the frontier of a closed set lies in one component. -/
theorem subset_component_of_mem {A : Set X} (hA : IsPreconnected A) (hAC : A ⊆ C) {y : X}
    {x : X} (hy : y ∈ A) (hyx : y ∈ connectedComponentIn C x) :
    A ⊆ connectedComponentIn C x :=
  connectedComponentIn_eq hyx ▸ hA.subset_connectedComponentIn hy hAC

/-- **A fibred submanifold of a compact connected manifold has finitely many components.** -/
theorem finite_components_of_isFibred [T2Space X] [ConnectedSpace X] [LocallyConnectedSpace X]
    (hC : IsFibredSubmanifold P C) :
    (connectedComponentIn C '' C).Finite := by
  obtain ⟨hcl, -, -, 𝒜, h𝒜, -, hfr⟩ := hC
  refine ((𝒜.finite_toSet.image fun A => ⋃ x ∈ A, connectedComponentIn C x).insert univ).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  by_cases hfree : ∃ y ∈ connectedComponentIn C x, y ∈ frontier C
  · obtain ⟨y, hyx, hyf⟩ := hfree
    obtain ⟨A, hA, hyA⟩ := mem_iUnion₂.1 (hfr ▸ hyf)
    have hAC : A ⊆ C := fun a ha =>
      hcl.frontier_subset (hfr ▸ mem_iUnion₂.2 ⟨A, hA, ha⟩)
    refine mem_insert_of_mem _ ⟨A, hA, Subset.antisymm (iUnion₂_subset fun a ha => ?_)
      fun z hz => mem_iUnion₂.2 ⟨y, hyA, connectedComponentIn_eq hyx ▸ hz⟩⟩
    rw [← connectedComponentIn_eq
      (subset_component_of_mem (isPreconnected_of_isEssentialAnnulus (h𝒜 A hA)) hAC hyA hyx ha)]
  · refine Or.inl (IsClopen.eq_univ ⟨?_, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
      ⟨x, mem_connectedComponentIn hx⟩)
    · exact isClosed_of_closure_subset <| (isPreconnected_connectedComponentIn.closure
        |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx))
          (hcl.closure_subset_iff.2 (connectedComponentIn_subset C x)))
    · have hyC : y ∈ interior C := by
        by_contra h
        exact hfree ⟨y, hy, hcl.frontier_eq ▸ ⟨connectedComponentIn_subset C x hy, h⟩⟩
      refine Filter.mem_of_superset
        (isOpen_interior.connectedComponentIn.mem_nhds (mem_connectedComponentIn hyC)) ?_
      rw [connectedComponentIn_eq hy]
      exact connectedComponentIn_mono y interior_subset

/-- A component of a closed set is closed. -/
theorem isClosed_component (hcl : IsClosed C) (x : X) : IsClosed (connectedComponentIn C x) := by
  by_cases hx : x ∈ C
  · exact isClosed_of_closure_subset <| (isPreconnected_connectedComponentIn.closure
      |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx))
        (hcl.closure_subset_iff.2 (connectedComponentIn_subset C x)))
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- Leaving out a component does not change the components of the other points. -/
theorem component_sdiff_component {x y : X} (hy : y ∈ C \ connectedComponentIn C x) :
    connectedComponentIn (C \ connectedComponentIn C x) y = connectedComponentIn C y := by
  refine Subset.antisymm (connectedComponentIn_mono y sdiff_subset)
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hy.1) fun z hz =>
        ⟨connectedComponentIn_subset C y hz, fun hzx => ?_⟩)
  exact hy.2 (by
    rw [connectedComponentIn_eq hzx, ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hy.1)

/-- **A fibred submanifold stays fibred on leaving out a component.** -/
theorem isFibred_sdiff_component (hC : IsFibredSubmanifold P C)
    (hfin : (connectedComponentIn C '' C).Finite) (x : X) :
    IsFibredSubmanifold P (C \ connectedComponentIn C x) := by
  classical
  obtain ⟨hcl, hreg, hpiece, 𝒜, h𝒜, hdis, hfr⟩ := hC
  set K := connectedComponentIn C x with hK
  have hKcl : IsClosed K := isClosed_component hcl x
  have hrest : C \ K = ⋃₀ ((connectedComponentIn C '' C) \ {K}) := by
    refine Subset.antisymm (fun y hy => ⟨_, ⟨mem_image_of_mem _ hy.1, fun h => hy.2
      (h ▸ mem_connectedComponentIn hy.1)⟩, mem_connectedComponentIn hy.1⟩) ?_
    rintro y ⟨_, ⟨⟨z, -, rfl⟩, hne⟩, hy⟩
    exact ⟨connectedComponentIn_subset C z hy, fun h => hne
      ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq h).symm)⟩
  have hcl' : IsClosed (C \ K) := by
    rw [hrest, sUnion_eq_biUnion]
    exact (hfin.sdiff).isClosed_biUnion fun _ ⟨⟨z, _, hz⟩, _⟩ => hz ▸ isClosed_component hcl z
  have hint : interior (C \ K) = interior C \ K := by
    refine Subset.antisymm (fun y hy => ⟨interior_mono sdiff_subset hy,
      fun h => (interior_subset hy).2 h⟩) ?_
    exact interior_maximal (fun y hy => ⟨interior_subset hy.1, hy.2⟩)
      (isOpen_interior.sdiff hKcl)
  refine ⟨hcl', Subset.antisymm (hcl'.closure_subset_iff.2 interior_subset) ?_, fun y hy => ?_,
    {A ∈ 𝒜 | Disjoint A K}, fun A hA => h𝒜 A (Finset.mem_filter.1 hA).1,
    hdis.subset fun A hA => (Finset.mem_filter.1 (Finset.mem_coe.1 hA)).1, ?_⟩
  · rintro y ⟨hyC, hyK⟩
    rw [hint, sdiff_eq, inter_comm]
    exact hKcl.isOpen_compl.inter_closure ⟨hyK, hreg.symm.subset hyC⟩
  · rw [component_sdiff_component hy]
    exact hpiece y hy.1
  · rw [hcl'.frontier_eq, hint]
    ext y
    simp only [mem_sdiff, mem_iUnion, Finset.mem_filter, exists_prop]
    constructor
    · rintro ⟨⟨hyC, hyK⟩, hy⟩
      have hyf : y ∈ frontier C := hcl.frontier_eq ▸ ⟨hyC, fun h => hy ⟨h, hyK⟩⟩
      obtain ⟨A, hA, hyA⟩ := mem_iUnion₂.1 (hfr ▸ hyf)
      refine ⟨A, ⟨hA, disjoint_left.2 fun a haA haK => hyK ?_⟩, hyA⟩
      exact subset_component_of_mem (isPreconnected_of_isEssentialAnnulus (h𝒜 A hA))
        (fun z hz => hcl.frontier_subset (hfr ▸ mem_iUnion₂.2 ⟨A, hA, hz⟩)) haA haK hyA
    · rintro ⟨A, ⟨hA, hAK⟩, hyA⟩
      have hyf : y ∈ frontier C := hfr ▸ mem_iUnion₂.2 ⟨A, hA, hyA⟩
      rw [hcl.frontier_eq] at hyf
      exact ⟨⟨hyf.1, disjoint_left.1 hAK hyA⟩, fun h => hyf.2 h.1⟩

/-- A closed part of a closed set with closed rest keeps its components. -/
theorem component_eq_of_isClosed_sdiff {F F' : Set X} (hsub : F' ⊆ F) (h1 : IsClosed F')
    (h2 : IsClosed (F \ F')) {y : X} (hy : y ∈ F') :
    connectedComponentIn F' y = connectedComponentIn F y := by
  refine Subset.antisymm (connectedComponentIn_mono y hsub)
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hsub hy)) ?_)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_connectedComponentIn (x := y) (F := F)) F' (F \ F') h1 h2
      (fun z hz => ?_) ?_).resolve_right fun h => (h (mem_connectedComponentIn (hsub hy))).2 hy
  · by_cases hz' : z ∈ F'
    exacts [Or.inl hz', Or.inr ⟨connectedComponentIn_subset F y hz, hz'⟩]
  · rw [disjoint_sdiff_right.inter_eq, inter_empty]

/-- The frontier that is left on leaving out a component of a fibred submanifold. -/
theorem frontier_sdiff_component (hcl : IsClosed C) {K : Set X} (hK : IsClosed K)
    (hCK : IsClosed (C \ K)) : frontier (C \ K) = frontier C \ K := by
  have hint : interior (C \ K) = interior C \ K :=
    Subset.antisymm (fun y hy => ⟨interior_mono sdiff_subset hy, fun h => (interior_subset hy).2 h⟩)
      (interior_maximal (fun y hy => ⟨interior_subset hy.1, hy.2⟩) (isOpen_interior.sdiff hK))
  rw [hCK.frontier_eq, hint, hcl.frontier_eq]
  ext y
  exact ⟨fun h => ⟨⟨h.1.1, fun hi => h.2 ⟨hi, h.1.2⟩⟩, h.1.2⟩,
    fun h => ⟨⟨h.1.1, h.2⟩, fun hi => h.1.2 hi.1⟩⟩

/-- An outer side of the frontier of a collared piece lies in a larger closed set without new
frontier, or off it. -/
theorem outer_subset_or_disjoint {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [PreconnectedSpace Z] {C C' : Set X} {k : ℕ} {c : (Fin k × Z) × ℝ → X}
    (h : IsCollaredPiece C c) (hC' : IsClosed C') (hfr : frontier C' ⊆ frontier C) (i : Fin k) :
    (∀ z t, 0 < t → c ((i, z), t) ∈ C') ∨ ∀ z t, 0 < t → c ((i, z), t) ∉ C' := by
  have hpre : IsPreconnected (range fun p : Z × ↥(Ioi (0 : ℝ)) => c ((i, p.1), p.2)) := by
    have : PreconnectedSpace ↥(Ioi (0 : ℝ)) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioi
    exact isPreconnected_range (h.isOpenEmbedding.continuous.comp (by fun_prop))
  have hoff : ∀ z t, 0 < t → c ((i, z), t) ∉ frontier C := fun z t ht hf => by
    rw [h.frontier_eq] at hf
    obtain ⟨q, hq⟩ := hf
    exact ht.ne (congrArg Prod.snd (h.isOpenEmbedding.injective hq))
  rcases hpre.subset_or_subset isOpen_interior hC'.isOpen_compl
    (disjoint_left.2 fun x hx hx' => hx' (interior_subset hx)) (by
      rintro _ ⟨⟨z, t⟩, rfl⟩
      by_cases hm : c ((i, z), (t : ℝ)) ∈ C'
      · exact Or.inl (by_contra fun hi => hoff z t t.2 (hfr ⟨subset_closure hm, hi⟩))
      · exact Or.inr hm) with hs | hs
  · exact Or.inl fun z t ht => interior_subset (hs ⟨(z, ⟨t, ht⟩), rfl⟩)
  · exact Or.inr fun z t ht => hs ⟨(z, ⟨t, ht⟩), rfl⟩

/-- The frontier of a fibred submanifold has finitely many components. -/
theorem finite_frontier_components_of_isFibred {X : Type} [TopologicalSpace X] [T2Space X]
    {P C : Set X} (hC : IsFibredSubmanifold P C) :
    (connectedComponentIn (frontier C) '' frontier C).Finite := by
  obtain ⟨k, c, hc, -⟩ := exists_isCollaredPiece_of_isFibredSubmanifold hC
  refine (finite_range fun i : Fin k =>
    ⋃ z, connectedComponentIn (frontier C) (c ((i, z), 0))).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [hc.frontier_eq] at hx
  obtain ⟨⟨i, z⟩, rfl⟩ := hx
  refine ⟨i, Subset.antisymm (iUnion_subset fun w => ?_) (subset_iUnion_of_subset z subset_rfl)⟩
  have hpre : IsPreconnected (range fun w => c ((i, w), 0)) :=
    isPreconnected_range (hc.isOpenEmbedding.continuous.comp (by fun_prop))
  rw [connectedComponentIn_eq (hpre.subset_connectedComponentIn ⟨w, rfl⟩ (by
    rw [hc.frontier_eq]
    rintro _ ⟨v, rfl⟩
    exact ⟨(i, v), rfl⟩) ⟨z, rfl⟩)]

/-- A larger closed set without new frontier has no more components, in a connected space, as each
of them meets the smaller set. -/
theorem ncard_components_le [ConnectedSpace X] [LocallyConnectedSpace X] {C' : Set X}
    (hC : IsClosed C) (hC' : IsClosed C') (hne : C.Nonempty) (hsub : C ⊆ C')
    (hfr : frontier C' ⊆ frontier C) (hfin : (connectedComponentIn C '' C).Finite) :
    (connectedComponentIn C' '' C').ncard ≤ (connectedComponentIn C '' C).ncard := by
  have hmeet : ∀ x ∈ C', ∃ y ∈ C, y ∈ connectedComponentIn C' x := by
    intro x hx
    by_contra! hno
    have hclop : IsClopen (connectedComponentIn C' x) := by
      refine ⟨isClosed_component hC' x, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
      have hyC : y ∈ interior C' := by
        by_contra h
        exact hno y (hC.frontier_subset (hfr ⟨subset_closure (connectedComponentIn_subset C' x hy),
          h⟩)) hy
      refine Filter.mem_of_superset
        (isOpen_interior.connectedComponentIn.mem_nhds (mem_connectedComponentIn hyC)) ?_
      rw [connectedComponentIn_eq hy]
      exact connectedComponentIn_mono y interior_subset
    obtain ⟨y, hy⟩ := hne
    exact hno y hy ((hclop.eq_univ ⟨x, mem_connectedComponentIn hx⟩).superset (mem_univ y))
  refine (ncard_le_ncard (t := (fun K => ⋃ y ∈ K, connectedComponentIn C' y) ''
    (connectedComponentIn C '' C)) ?_ (hfin.image _)).trans (ncard_image_le hfin)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hmeet x hx
  refine ⟨_, mem_image_of_mem _ hy, Subset.antisymm (iUnion₂_subset fun z hz => ?_)
    fun z hz => mem_iUnion₂.2 ⟨y, mem_connectedComponentIn hy, connectedComponentIn_eq hyx ▸ hz⟩⟩
  rw [connectedComponentIn_eq hyx,
    connectedComponentIn_eq (connectedComponentIn_mono y hsub hz)]

/-- **A larger fibred submanifold without new frontier has fewer frontier annuli**, in a connected
manifold, unless nothing was there. -/
theorem ncard_frontier_lt_of_isFibred {X : Type} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] {P C C' : Set X} (hC : IsFibredSubmanifold P C) (hne : C.Nonempty)
    (hC' : IsClosed C') (hsub : C ⊆ C') (hfr : frontier C' ⊆ frontier C) (hCC' : C' ≠ C) :
    (connectedComponentIn (frontier C') '' frontier C').ncard <
      (connectedComponentIn (frontier C) '' frontier C).ncard := by
  obtain ⟨k, c, hc, -⟩ := exists_isCollaredPiece_of_isFibredSubmanifold hC
  have hside := outer_subset_or_disjoint hc hC' hfr
  -- the open neighbourhood of one annulus
  have hO : ∀ i : Fin k, IsOpen (c '' {q | q.1.1 = i}) := fun i =>
    hc.isOpenEmbedding.isOpenMap _ ((isOpen_discrete {i}).preimage
      (continuous_fst.comp continuous_fst))
  have hout : ∀ i z t, c ((i, z), t) ∈ frontier C' → ∀ z' t', c ((i, z'), t') ∈ C' → t' ≤ 0 := by
    intro i z t hz z' t' hz'
    rcases hside i with h | h
    · refine absurd (interior_maximal ?_ (hO i) ⟨((i, z), t), rfl, rfl⟩) hz.2
      rintro _ ⟨⟨⟨_, w⟩, s⟩, rfl, rfl⟩
      rcases le_or_gt s 0 with hs | hs
      exacts [hsub ((hc.mem_iff _ s).2 hs), h w s hs]
    · exact not_lt.1 fun ht => h z' t' ht hz'
  have hall : ∀ i z, c ((i, z), 0) ∈ frontier C' → ∀ z', c ((i, z'), 0) ∈ frontier C' := by
    intro i z hz z'
    refine ⟨subset_closure (hsub (hc.middle_mem _)), fun hi => ?_⟩
    have hcont : Continuous fun t : ℝ => c ((i, z'), t) :=
      hc.isOpenEmbedding.continuous.comp (by fun_prop)
    obtain ⟨t, ht, ht0⟩ := (((hcont.continuousAt.eventually_mem
      (isOpen_interior.mem_nhds hi)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact absurd (hout i z 0 hz z' t (interior_subset ht)) (not_le.2 ht0)
  -- the frontier of the larger one is a closed and open part
  have hcl : IsClosed (frontier C \ frontier C') := by
    have e : frontier C \ frontier C' =
        frontier C \ ⋃ i ∈ {i | ∃ z, c ((i, z), 0) ∈ frontier C'}, c '' {q | q.1.1 = i} := by
      ext x
      refine and_congr_right fun hx => not_congr ?_
      rw [hc.frontier_eq] at hx
      obtain ⟨⟨i, z⟩, rfl⟩ := hx
      refine ⟨fun h => mem_iUnion₂.2 ⟨i, ⟨z, h⟩, ((i, z), 0), rfl, rfl⟩, fun h => ?_⟩
      obtain ⟨j, ⟨w, hw⟩, ⟨⟨j', v⟩, s⟩, hj, he⟩ := mem_iUnion₂.1 h
      obtain ⟨rfl, rfl⟩ : j' = j ∧ j' = i :=
        ⟨hj, congrArg (fun q => q.1.1) (hc.isOpenEmbedding.injective he)⟩
      exact hall _ w hw z
    rw [e]
    exact isClosed_frontier.sdiff (isOpen_biUnion fun i _ => hO i)
  have hcomp : ∀ y ∈ frontier C', connectedComponentIn (frontier C') y =
      connectedComponentIn (frontier C) y := fun y =>
    component_eq_of_isClosed_sdiff hfr isClosed_frontier hcl
  refine ncard_lt_ncard ⟨?_, fun hle => hCC' ?_⟩ (finite_frontier_components_of_isFibred hC)
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hfr hy, (hcomp y hy).symm⟩
  -- otherwise the frontiers agree, and the difference is closed and open
  have heq : frontier C ⊆ frontier C' := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := hle (mem_image_of_mem _ hy)
    have : y ∈ connectedComponentIn (frontier C') z := hzy ▸ mem_connectedComponentIn hy
    exact connectedComponentIn_subset _ _ this
  have hD : IsClopen (C' \ C) := by
    refine ⟨isClosed_of_closure_subset fun y hy =>
      ⟨closure_minimal sdiff_subset hC' hy, fun hyC => ?_⟩, ?_⟩
    · have hyf : y ∈ frontier C := by
        rw [frontier_eq_closure_inter_closure]
        exact ⟨subset_closure hyC, closure_mono (fun z hz => hz.2) hy⟩
      have hyf' := heq hyf
      rw [hc.frontier_eq] at hyf
      obtain ⟨⟨i, z⟩, rfl⟩ := hyf
      obtain ⟨_, ⟨⟨⟨j, w⟩, t⟩, rfl, rfl⟩, hw, hwC⟩ :=
        mem_closure_iff.1 hy _ (hO i) ⟨((i, z), 0), rfl, rfl⟩
      exact hwC ((hc.mem_iff _ t).2 (hout _ z 0 hyf' w t hw))
    · have e : C' \ C = interior C' \ C := Subset.antisymm (fun y hy => ⟨by_contra fun hi =>
        hy.2 (hc.isClosed.frontier_subset (hfr ⟨subset_closure hy.1, hi⟩)), hy.2⟩)
        (sdiff_subset_sdiff_left interior_subset)
      rw [e]
      exact isOpen_interior.sdiff hc.isClosed
  rcases isClopen_iff.1 hD with h | h
  · exact Subset.antisymm (sdiff_eq_empty.1 h) hsub
  · obtain ⟨x, hx⟩ := hne
    exact absurd hx (h.superset (mem_univ x)).2

/-- An open and closed set is full, as it has no product regions. -/
theorem isFull_of_isClopen (hC : IsClopen C) : IsFull P C := by
  rintro R ⟨g, hg, -, h, -⟩ -
  have e : g ⁻¹' C = univ :=
    (hC.preimage hg.continuous).eq_univ ⟨((1, 0), 0), (h _ _).2 (Or.inl rfl)⟩
  rcases (h (1, 0) ⟨1 / 2, by norm_num⟩).1 (e.superset trivial) with h | h <;>
    norm_num [Subtype.ext_iff] at h

/-- **Invariance of domain** at an interior point of a manifold with boundary: the image of a
continuous injective map into a manifold of the same dimension is a neighbourhood. -/
theorem range_mem_nhds_of_notMem_boundary {n : ℕ} [NeZero n] {N M : Type*} [TopologicalSpace N]
    [TopologicalSpace M] (hN : IsTopologicalManifold n N) (hM : IsTopologicalManifold n M)
    {g : N → M} (hg : Continuous g) (hinj : Function.Injective g) {p : N}
    (hp : p ∉ boundary n N) : range g ∈ 𝓝 (g p) := by
  obtain ⟨φ, hφ⟩ := (hN.2.2 p).resolve_right fun ⟨_, Φ, h, h0⟩ => hp ⟨Φ, h, h0⟩
  have h := (isOpen_image_and_exists_chart_of_injOn hM φ.open_target
    (hg.comp_continuousOn φ.continuousOn_symm)
    fun a ha b hb e => φ.symm.injOn ha hb (hinj e)).1
  refine Filter.mem_of_superset (h.mem_nhds ⟨φ p, φ.map_source hφ, ?_⟩) ?_
  · exact congrArg g (φ.left_inv hφ)
  · rintro _ ⟨v, -, rfl⟩
    exact ⟨_, rfl⟩

/-- Joining a product region makes the frontier smaller. -/
theorem frontier_union_subset_of_isProductRegion (hP : IsIncompressiblePair P) {R : Set X}
    (hC : IsClosed C) (hR : IsProductRegion P C R) (hCR : IsFibredSubmanifold P (C ∪ R)) :
    frontier (C ∪ R) ⊆ frontier C := by
  intro x hx
  by_cases hxC : x ∈ C
  · exact ⟨subset_closure hxC, fun h => hx.2 (interior_mono subset_union_left h)⟩
  exfalso
  obtain ⟨g, hg, rfl, hgC, hgP⟩ := hR
  obtain ⟨hcl, -, -, 𝒜, h𝒜, -, hfr⟩ := hCR
  obtain ⟨A, hA, hxA⟩ := mem_iUnion₂.1 (hfr ▸ hx)
  obtain ⟨c, hc, rfl, -⟩ := h𝒜 A hA
  obtain ⟨q, rfl⟩ := hxA
  -- an interior point of the annulus near `x`
  have hU : IsOpen {t : unitInterval | c ((q.1, t), 0) ∉ C} :=
    hC.isOpen_compl.preimage (hc.continuous.comp (by fun_prop))
  obtain ⟨t, ht, ht0⟩ : ∃ t : unitInterval, c ((q.1, t), 0) ∉ C ∧ ¬ (t = 0 ∨ t = 1) := by
    obtain ⟨t, ht, h⟩ :=
      (dense_univ.sdiff_finite (toFinite {(0 : unitInterval), 1})).inter_open_nonempty _ hU
        ⟨q.2, hxC⟩
    exact ⟨t, ht, h.2⟩
  have hyfr : c ((q.1, t), 0) ∈ frontier (C ∪ range g) :=
    hfr ▸ mem_iUnion₂.2 ⟨_, hA, ⟨(q.1, t), rfl⟩⟩
  have hyb : c ((q.1, t), 0) ∉ boundary 3 X := by
    have h := mem_boundary_prod_iff (k := 2) (m := 1) (y := (q.1, t)) (x := (0 : ℝ))
      (exists_halfSpaceChart_prod' (k := 1) (m := 1) (exists_chart_circle q.1)
        (exists_halfSpaceChart_unitInterval t)) ⟨((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
          (PiLp.homeomorph 2 _).symm).toOpenPartialHomeomorph, trivial⟩
    rw [mem_boundary_iff_of_isOpenEmbedding hc, h, boundary_circle_prod_unitInterval]
    exact ht0
  obtain ⟨p, hp⟩ := (hcl.frontier_subset hyfr).resolve_left ht
  rw [← hp] at hyfr hyb ht
  refine hyfr.2 (mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset
    (range_mem_nhds_of_notMem_boundary (n := 3) (p := p) ?_ hP.1 hg.continuous hg.injective ?_)
    subset_union_right))
  · exact (isTopologicalManifold_circle.prod_one isTopologicalManifold_unitInterval).prod_one
      isTopologicalManifold_unitInterval
  · rw [boundary_annulus_prod_unitInterval]
    rintro (h | h | h | h)
    · exact hyb (hP.2.2.2.2.2.1 (hgP p.1 p.2 (Or.inl h)))
    · exact hyb (hP.2.2.2.2.2.1 (hgP p.1 p.2 (Or.inr h)))
    · exact ht ((hgC p.1 p.2).2 (Or.inl h))
    · exact ht ((hgC p.1 p.2).2 (Or.inr h))

/-- Isotopies that keep `P` compose. -/
theorem isIsotopicInto_trans {A B D : Set X} (h₁ : IsIsotopicInto P A B)
    (h₂ : IsIsotopicInto P B D) : IsIsotopicInto P A D := by
  obtain ⟨f, f1, f2, f3, f4⟩ := h₁
  obtain ⟨g, g1, g2, g3, g4⟩ := h₂
  refine ⟨fun t => (f t).trans (g t), g1.comp (continuous_fst.prodMk f1), ?_, fun t => ?_, ?_⟩
  · show (f 0).trans (g 0) = Homeomorph.refl X
    rw [f2, g2]
    rfl
  · show (g t ∘ f t) '' P = P
    rw [image_comp, f3, g3]
  · show (g 1 ∘ f 1) '' A ⊆ D
    rw [image_comp]
    exact (image_mono f4).trans g4

/-- **A fibred submanifold that absorbs every other one gives a characteristic submanifold.** -/
theorem exists_isCharacteristicSubmanifold_of_absorbing {X : Type} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [LocallyConnectedSpace X] {P : Set X} (hP : IsIncompressiblePair P)
    {C₀ : Set X} (h₀ : IsFibredSubmanifold P C₀)
    (habs : ∀ C', IsFibredSubmanifold P C' → IsIsotopicInto P C' C₀) :
    ∃ C, IsCharacteristicSubmanifold P C := by
  classical
  let good : ℕ → Prop := fun k => ∃ C, IsFibredSubmanifold P C ∧
    (∀ C', IsFibredSubmanifold P C' → IsIsotopicInto P C' C) ∧
    (connectedComponentIn C '' C).ncard +
      (connectedComponentIn (frontier C) '' frontier C).ncard = k
  have hgood : ∃ k, good k := ⟨_, C₀, h₀, habs, rfl⟩
  obtain ⟨C, hC, hCabs, hk⟩ := Nat.find_spec hgood
  have hfin := finite_components_of_isFibred hC
  refine ⟨C, hP, hC, ⟨fun x hx hmove => ?_, fun R hR hC' => ?_⟩, hCabs⟩
  · have hrest := isFibred_sdiff_component hC hfin x
    refine Nat.find_min hgood ?_
      ⟨_, hrest, fun C' hC' => isIsotopicInto_trans (hCabs C' hC') hmove, rfl⟩
    rw [← hk]
    refine add_lt_add_of_lt_of_le (ncard_lt_ncard ⟨?_, fun hsub => ?_⟩ hfin) ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, hy.1, (component_sdiff_component hy).symm⟩
    · obtain ⟨y, hy, hyx⟩ := hsub (mem_image_of_mem _ hx)
      rw [component_sdiff_component hy] at hyx
      exact hy.2 (hyx ▸ mem_connectedComponentIn hy.1)
    · have hK := isClosed_component hC.1 x
      have hfr := frontier_sdiff_component hC.1 hK hrest.1
      refine ncard_le_ncard ?_ (finite_frontier_components_of_isFibred hC)
      rw [hfr]
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨y, hy.1, (component_eq_of_isClosed_sdiff sdiff_subset (hfr ▸ isClosed_frontier) ?_
        hy).symm⟩
      rw [sdiff_sdiff_right_self]
      exact isClosed_frontier.inter hK
  · have hfr := frontier_union_subset_of_isProductRegion hP hC.1 hR hC'
    obtain ⟨g, -, rfl, hgC, -⟩ := hR
    have hCne : C.Nonempty := ⟨_, (hgC (1, 0) 0).2 (Or.inl rfl)⟩
    have hne : C ∪ range g ≠ C := fun h => by
      have h2 := (hgC (1, 0) ⟨1 / 2, by norm_num⟩).1 (h.subset (Or.inr ⟨_, rfl⟩))
      rcases h2 with h2 | h2 <;> norm_num [Subtype.ext_iff] at h2
    refine Nat.find_min hgood ?_ ⟨_, hC', fun D hD => ?_, rfl⟩
    · rw [← hk]
      exact add_lt_add_of_le_of_lt
        (ncard_components_le hC.1 hC'.1 hCne subset_union_left hfr hfin)
        (ncard_frontier_lt_of_isFibred hC hCne hC'.1 subset_union_left hfr hne)
    · obtain ⟨f, f1, f2, f3, hf⟩ := hCabs D hD
      exact ⟨f, f1, f2, f3, hf.trans subset_union_left⟩

end SkeinStructure.Guts

end
