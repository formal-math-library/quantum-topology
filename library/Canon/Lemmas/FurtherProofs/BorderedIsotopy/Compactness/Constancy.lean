/-
Twisted curves whose tuples stay near the tuples of crossings are constant.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LevelLimits
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.Tautological

/-!
# Constancy near the crossings

The crossings at which a twisted curve starts lie off the support of the twist.  If all tuples of
the curve stay near tuples of crossings they stay near that of its lower generator, so the curve
does not see the twist; missing one point in each region off the curves of the diagram, it is
constant.

## Main results

* `BorderedFloer.Isotopy.IsSimpleCurve.range_subset_generator`: curves that miss all regions.
* `BorderedFloer.Isotopy.exists_constancy_nhd`: the neighbourhood.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}

/-- **Missing all regions.**  A simple curve off the support of the twist that misses a set with a
point in every region passes only through the points of the generator at its lower end. -/
theorem IsSimpleCurve.range_subset_generator {J : H.StructureFamily} {V : Set H.Surface} {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
    {v : X → ℂ} (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hT : ∀ q, u q ∉ H.twist.support) {P : Set H.Surface}
    (hmeet : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∃ z ∈ P, z ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a)
    (hmiss : ∀ q, u q ∉ P) : range u ⊆ x.1 := by
  have := h.source.1
  have := h.source.2
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hmov : H.moving Pm Pp u v = u := funext fun q => by
    by_cases hq : q ∈ Pm ∪ Pp
    · exact TwistedDiagram.moving_of_mem hq
    · exact (TwistedDiagram.moving_of_notMem hq).trans (H.twist.toFun_of_notMem _ _ (hT q))
  have hin := h.isInsideCurve hJ
  rw [hmov] at hin
  have hc : IsInsideCurve (S := H.Surface) J Pm Pp (H.alphaSet ∪ H.betaSet) u v :=
    ⟨hin.isStripMap, hin.continuous, hin.curve,
      fun q hq => (hin.mem_of_boundary q hq).resolve_right (hT q)⟩
  -- the values off the curves form relatively open and closed sets
  have hcurves : ∀ q, u q ∈ H.alphaSet ∪ H.betaSet := fun q => by_contra fun hq => by
    obtain ⟨z, hzP, hz⟩ := hmeet (u q) hq
    set U := interior (range u)
    set C := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ (u q)
    have hint : ∀ r, u r ∉ H.alphaSet ∪ H.betaSet → u r ∈ U := fun r hr => by
      obtain ⟨-, h2, -⟩ := (hc.local_cases (hc.notMem_boundary hr)).resolve_left
        (hc.not_eventually_eq hr)
      exact mem_interior_iff_mem_nhds.2 (mem_of_superset (h2 univ univ_mem)
        (image_subset_range u _))
    have hC : C ⊆ U := isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      isOpen_interior ⟨u q, mem_connectedComponentIn hq, hint q hq⟩ fun a ⟨ha, haC⟩ => by
        obtain ⟨r, rfl⟩ := (isCompact_range h.continuous.1).isClosed.closure_subset_iff.2
          interior_subset ha
        exact hint r (connectedComponentIn_subset _ _ haC)
    obtain ⟨r, hr⟩ := interior_subset (hC hz)
    exact hmiss r (hr ▸ hzP)
  rintro _ ⟨q, rfl⟩
  obtain ⟨U, hUo, hqU, hUC, -, hdense⟩ :=
    BorderedRiemannSurface.exists_nhds_connected_inter_interior (mem_connectedComponent (x := q))
  obtain ⟨r, -, hrU, hri⟩ := mem_closure_iff.1 (hdense hqU) U hUo hqU
  rcases hc.local_cases (fun hb => (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hri, hb⟩)
    with h1 | ⟨-, h2, -⟩
  · obtain ⟨p, hpC, hpP⟩ := h.branchedCover.1 q
    have hall := hc.eqOn_component_of_eventually_eq (hUC hrU) h1
    rw [hall mem_connectedComponent, show u r = u p from (hall hpC).symm]
    exact h.asymptotic.1.2 ▸ mem_image_of_mem u hpP
  · have h3 : u r ∈ interior (H.alphaSet ∪ H.betaSet) := mem_interior_iff_mem_nhds.2
      (mem_of_superset (h2 univ univ_mem) (image_subset_iff.2 fun p _ => hcurves p))
    simp [interior_curves_eq_empty] at h3

variable (H) in
/-- **Constancy.**  The tuples of crossings have an open neighbourhood such that the tautological
map of a simple curve with all tuples in its closure is one tuple of crossings. -/
theorem exists_constancy_nhd :
    ∃ O : Set (SymmetricProductSpace H.Surface H.genus), IsOpen O ∧ crossingTuples H.1 ⊆ O ∧
      ∀ (J : H.StructureFamily) (V : Set H.Surface) (x y : H.Generator)
        (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type) (_ : TopologicalSpace X)
        (_ : ChartedSpace (EuclideanHalfSpace 2) X) (Pm Pp E : Set X) (u : X → H.Surface)
        (v : X → ℂ) (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
        (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V →
        IsSimpleCurve H J x y ρs Pm Pp E u v → IsTautological H.1 Pm Pp u v w →
        (∀ p ∈ closedStrip, stripForm w p ∈ closure O) →
        ∃ Q ∈ crossingTuples H.1, ∀ p ∈ closedStrip, stripForm w p = Q := by
  have : CompactSpace (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨P, hP, hPd, hmeet⟩ := DomainFiniteness.exists_finite_meetsEveryRegion H.1
  have hF := finite_crossingTuples H.1
  obtain ⟨U, hU, hUd⟩ := hF.t2_separation
  -- about each tuple a neighbourhood that misses the points and, if it can, the support
  have hopen : ∀ {C : Set H.Surface}, IsClosed C →
      IsOpen {s : SymmetricProductSpace H.Surface H.genus |
        ∀ a ∈ SymmetricProductSpace.points s, a ∈ Cᶜ} := fun hC =>
    SymmetricProductSpace.isOpen_setOf_forall_mem hC.isOpen_compl
  have hnhd : ∀ Q ∈ crossingTuples H.1, ∃ O : Set (SymmetricProductSpace H.Surface H.genus),
      IsOpen O ∧ Q ∈ O ∧ closure O ⊆ U Q ∧
      (∀ s ∈ closure O, ∀ a ∈ SymmetricProductSpace.points s, a ∉ P) ∧
      ((∀ a ∈ SymmetricProductSpace.points Q, a ∉ H.twist.support) →
        ∀ s ∈ closure O, ∀ a ∈ SymmetricProductSpace.points s, a ∉ H.twist.support) := by
    intro Q hQ
    have hQP : ∀ a ∈ SymmetricProductSpace.points Q, a ∉ P := fun a ha haP =>
      disjoint_left.1 hPd haP (.inl (hQ a ha).1)
    by_cases hs : ∀ a ∈ SymmetricProductSpace.points Q, a ∉ H.twist.support
    · obtain ⟨O, hO, hQO, hcl⟩ := normal_exists_closure_subset (isClosed_singleton (x := Q))
        (((hU Q).2.inter (hopen hP.isClosed)).inter (hopen H.twist.isClosed_support))
        (singleton_subset_iff.2 ⟨⟨(hU Q).1, hQP⟩, hs⟩)
      exact ⟨O, hO, hQO rfl, fun s hs' => (hcl hs').1.1, fun s hs' => (hcl hs').1.2,
        fun _ s hs' => (hcl hs').2⟩
    · obtain ⟨O, hO, hQO, hcl⟩ := normal_exists_closure_subset (isClosed_singleton (x := Q))
        ((hU Q).2.inter (hopen hP.isClosed)) (singleton_subset_iff.2 ⟨(hU Q).1, hQP⟩)
      exact ⟨O, hO, hQO rfl, fun s hs' => (hcl hs').1, fun s hs' => (hcl hs').2,
        fun h => absurd h hs⟩
  choose! O hO hQO hOU hOP hOT using hnhd
  refine ⟨⋃ Q ∈ crossingTuples H.1, O Q, isOpen_biUnion hO, fun Q hQ => mem_biUnion hQ (hQO Q hQ),
    fun J V x y ρs X _ _ Pm Pp E u v w hJ hc hT hW => ?_⟩
  rw [hF.closure_biUnion] at hW
  obtain ⟨w', hw', hpts, -, hx, hy⟩ := hc.exists_isTautological
  obtain rfl := hT.unique hw'
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ closedStrip := ⟨by simp, mem_univ _⟩
  have himg : IsPreconnected (stripForm w '' closedStrip) :=
    (isPreconnected_Icc.prod isPreconnected_univ).image _ (StripDisc.continuousOn_stripForm w)
  -- the tuples stay near one tuple
  obtain ⟨Q, hQ, hQ0⟩ := mem_iUnion₂.1 (hW _ h0)
  have hone : ∀ p ∈ closedStrip, stripForm w p ∈ closure (O Q) := fun p hp => by
    obtain ⟨Q', hQ', hpQ⟩ := mem_iUnion₂.1 (hW p hp)
    have h1 := himg.subset_left_of_subset_union (hU Q).2
      (v := ⋃ Q' ∈ crossingTuples H.1 \ {Q}, U Q') (isOpen_biUnion fun Q' _ => (hU Q').2)
      (disjoint_iUnion₂_right.2 fun Q' h => hUd hQ h.1 fun e => h.2 e.symm)
      (by
        rintro _ ⟨r, hr, rfl⟩
        obtain ⟨Q'', hQ'', hrQ⟩ := mem_iUnion₂.1 (hW r hr)
        by_cases he : Q'' = Q
        · exact .inl (hOU Q hQ (he ▸ hrQ))
        · exact .inr (mem_biUnion (show Q'' ∈ crossingTuples H.1 \ {Q} from ⟨hQ'', he⟩)
            (hOU Q'' hQ'' hrQ)))
      ⟨_, mem_image_of_mem _ h0, hOU Q hQ hQ0⟩ (mem_image_of_mem _ hp)
    by_cases he : Q' = Q
    · exact he ▸ hpQ
    · exact absurd h1 fun h => disjoint_left.1 (hUd hQ' hQ he) (hOU Q' hQ' hpQ) h
  have hends := tendsto_stripForm_ends (H := H.1) w
  have hlow : diskExtension w (-Complex.I) ∈ closure (O Q) :=
    isClosed_closure.mem_of_tendsto hends.1 (.of_forall fun t => hone _ ⟨by simp, mem_univ _⟩)
  have hupp : diskExtension w Complex.I ∈ closure (O Q) :=
    isClosed_closure.mem_of_tendsto hends.2 (.of_forall fun t => hone _ ⟨by simp, mem_univ _⟩)
  have hval : ∀ q, ∃ s ∈ closure (O Q), u q ∈ SymmetricProductSpace.points s := fun q => by
    by_cases hqP : q ∈ Pm ∪ Pp
    · rcases hqP with hqP | hqP
      · exact ⟨_, hlow, (hx.2 _).2 (hc.asymptotic.1.2 ▸ mem_image_of_mem u hqP)⟩
      · exact ⟨_, hupp, (hy.2 _).2 (hc.asymptotic.2.2 ▸ mem_image_of_mem u hqP)⟩
    · exact ⟨_, hone ((v q).re, (v q).im) ⟨hc.strip q hqP, mem_univ _⟩,
        (hpts _ (hc.strip q hqP) _).2 ⟨q, hqP, (Complex.re_add_im _).symm, rfl⟩⟩
  -- this is the tuple of the lower generator
  have hxQ : diskExtension w (-Complex.I) = Q := by
    have hxF : diskExtension w (-Complex.I) ∈ crossingTuples H.1 := mem_crossingTuples hx.2
    by_contra he
    exact disjoint_left.1 (hUd hxF hQ he) (hU _).1 (hOU Q hQ hlow)
  have hsupp : ∀ q, u q ∉ H.twist.support := fun q => by
    obtain ⟨s, hs, hqs⟩ := hval q
    refine hOT Q hQ (fun a ha => ?_) s hs _ hqs
    obtain ⟨p, hp, rfl⟩ := hc.asymptotic.1.2.symm ▸ (hx.2 a).1 (hxQ ▸ ha)
    exact hc.notMem_support hp
  have hrange := hc.range_subset_generator hJ hsupp hmeet fun q => by
    obtain ⟨s, hs, hqs⟩ := hval q
    exact hOP Q hQ s hs _ hqs
  have hcross : ∀ p ∈ closedStrip, stripForm w p ∈ crossingTuples H.1 := fun p hp a ha => by
    obtain ⟨q, -, -, rfl⟩ := (hpts p hp.1 a).1 ha
    exact ⟨(x.2.1 (hrange (mem_range_self q))).1.1, (x.2.1 (hrange (mem_range_self q))).2⟩
  refine ⟨stripForm w (0, 0), hcross _ h0, fun p hp => ?_⟩
  have hsub : (stripForm w '' closedStrip).Subsingleton := himg.isDiscrete_iff_subsingleton.1
    (hF.subset (image_subset_iff.2 hcross)).isDiscrete
  exact hsub (mem_image_of_mem _ hp) (mem_image_of_mem _ h0)

end BorderedFloer.Isotopy
