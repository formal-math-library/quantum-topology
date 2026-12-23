/-
The coloured triples of the proofs are the official triples.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.ExtendedValue
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.Links3.Proofs.CGP.TripleReading
import Canon.Other.Proofs.QuantumInvariant.CGP.RTwo
import Canon.Published3.CGP.ClosedTriple

/-!
# The triples `(M, T, ω)` in their two versions

A triple of the proofs, `Canon.ColouredTriple r`, has its ribbon graph given by framed curves and
squares and its class as a homomorphism on first homology; in an official triple,
`Published3.ColouredTriple r`, the graph is a figure that can be drawn and the class is one of
singular cohomology.  The two describe one triple when they have one manifold and the first reads
the graph of the second with its class (`CGP.IsTripleReading`).  Every triple of the one kind
describes one of the other kind, the triple of the proofs being determined by the official one up to
diffeomorphism, and the conditions on triples correspond.

## Main definition

* `Published3.Links.IsSameTriple X Y`: the two describe one triple.

## Main results

* `Published3.Links.exists_isSameTriple_left`, `Published3.Links.exists_isSameTriple_right`,
  `Published3.Links.IsSameTriple.isDiffeomorphic`: the two versions of triples agree.
* `Published3.Links.IsSameTriple.isCompatible_iff`: compatibility.
* `Published3.Links.IsSameTriple.hasProjectiveEdge_iff`: an edge with a projective colour.
* `Published3.Links.exists_equiv_isSameTriple_ofClosed`: triples without a graph.
-/

open CategoryTheory Set Function AlgebraicTopology QuantumGroup UnrolledSl2 BordismB
open RibbonGraphB (InManifold)
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

attribute [local instance] CGP.Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {X X' : Canon.ColouredTriple r}
  {Y : Published3.ColouredTriple r}

/-- The triple `X` of the proofs and the official triple `Y` describe one triple: they have the same
manifold, and `X` reads the ribbon graph of `Y` with its class.  In a manifold without points there
is only the empty graph, and nothing is asked. -/
def IsSameTriple (X : Canon.ColouredTriple r) (Y : Published3.ColouredTriple r) : Prop :=
  ∃ (T : InManifold (WeightModuleB r) (ClosedOrientedManifold.ofOther X.manifold).orientation)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
    Y = ⟨ClosedOrientedManifold.ofOther X.manifold, T, w⟩ ∧
      (Nonempty X.manifold.carrier → CGP.IsTripleReading X T w)

omit [NeZero r] in
/-- The identity carries a graph without points to every other one. -/
theorem isCarriedBy_id_of_image_eq_empty {N : Canon.ClosedOrientedManifold 3}
    {G G' : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) N.carrier}
    (hG : G.image = ∅) (hG' : G'.image = ∅) : Canon.EmbeddedRibbonGraph.IsCarriedBy id G G' := by
  have hL : ∀ K : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) N.carrier, K.image = ∅ →
      IsEmpty (Fin K.numLoops) ∧ IsEmpty (Fin K.numEdges) ∧ IsEmpty (Fin K.numCoupons) :=
    fun K hK => ⟨⟨fun i => eq_empty_iff_forall_notMem.1 hK _
        (Or.inl (mem_iUnion.2 ⟨.inl i, 0, mem_univ _, rfl⟩))⟩,
      ⟨fun i => eq_empty_iff_forall_notMem.1 hK _
        (Or.inl (mem_iUnion.2 ⟨.inr i, 0, left_mem_Icc.2 zero_le_one, rfl⟩))⟩,
      ⟨fun i => eq_empty_iff_forall_notMem.1 hK _
        (Or.inr (mem_iUnion.2 ⟨i, 0, left_mem_Icc.2 zero_le_one, rfl⟩))⟩⟩
  obtain ⟨h1, h2, h3⟩ := hL G hG
  obtain ⟨h4, h5, h6⟩ := hL G' hG'
  exact ⟨Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _,
    isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩

/-- **Every triple of the proofs describes an official triple.** -/
theorem exists_isSameTriple_right (X : Canon.ColouredTriple r) :
    ∃ Y : Published3.ColouredTriple r, IsSameTriple X Y := by
  by_cases h : Nonempty X.manifold.carrier
  · obtain ⟨T, w, hT⟩ := exists_isTripleReading X
    exact ⟨_, T, w, rfl, fun _ => hT⟩
  · exact ⟨_, InManifold.void _, 0, rfl, fun h' => absurd h' h⟩

/-- **Every official triple is described by a triple of the proofs.** -/
theorem exists_isSameTriple_left (Y : Published3.ColouredTriple r) :
    ∃ X : Canon.ColouredTriple r, IsSameTriple X Y := by
  obtain ⟨M, T, w⟩ := Y
  by_cases h : Nonempty M.carrier
  · obtain ⟨P, rfl⟩ := T.exists_graph_eq
    obtain ⟨R⟩ := P.diagram.exists_realisation
    let G := R.embedded (CGP.weightLabelling P.diagram.colouring) P.isEmbeddingOn
      P.support_subset_nhd P.diagram.not_isFree_empty
    have hK : Diffeomorph.refl (𝓡 3) M.carrier ∞ '' G.1.image = P.graph.support := by
      rw [Diffeomorph.coe_refl, image_id, R.image_embedded, P.support_graph]
    obtain ⟨θ, hθ⟩ := CGP.exists_omega (X₀ := M.toOther) hK w
    exact ⟨⟨M.toOther, G.1, G.2, θ⟩, P.graph, w, rfl, fun _ => ⟨P, R, rfl,
      Canon.EmbeddedRibbonGraph.isCarriedBy_id_of_strandsAlong_eq rfl rfl, hθ⟩⟩
  · let G := Canon.ClosedEmbeddedRibbonGraph.empty (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) M.carrier
    exact ⟨⟨M.toOther, G.1, G.2, 0⟩, T, w, rfl, fun h' => absurd h' h⟩

/-- **The official triple determines the triple of the proofs up to diffeomorphism.** -/
theorem IsSameTriple.isDiffeomorphic (h : IsSameTriple X Y) (h' : IsSameTriple X' Y) :
    X.IsDiffeomorphic X' := by
  obtain ⟨T, w, rfl, hX⟩ := h
  obtain ⟨T', w', hY, hX'⟩ := h'
  obtain ⟨N, G, hG, θ⟩ := X
  obtain ⟨N', G', hG', θ'⟩ := X'
  obtain rfl : N = N' := congrArg (fun Y : Published3.ColouredTriple r => Y.manifold.toOther) hY
  injection hY with _ h1 h2
  subst h1
  obtain rfl := eq_of_heq h2
  by_cases h : Nonempty N.carrier
  · exact (hX h).isDiffeomorphic (hX' h)
  · have : IsEmpty N.carrier := not_nonempty_iff.1 h
    let f : C(↥G.imageᶜ, ↥G'.imageᶜ) := ⟨fun p => isEmptyElim (p : N.carrier),
      continuous_of_const fun p => isEmptyElim (p : N.carrier)⟩
    exact ⟨Diffeomorph.refl _ _ _, Canon.isOrientationPreserving_id _,
      isCarriedBy_id_of_image_eq_empty (eq_empty_of_isEmpty _) (eq_empty_of_isEmpty _), f,
      fun p => isEmptyElim (p : N.carrier),
      DFunLike.congr_fun (f := θ'.comp (Canon.singularHomologyMap 1 f)) (g := θ)
        (Canon.addMonoidHom_ext_closedCurveClass fun γ => isEmptyElim (γ 1 : N.carrier))⟩

/-- **Compatibility is the same condition.** -/
theorem IsSameTriple.isCompatible_iff (h : IsSameTriple X Y) :
    X.IsCompatible ↔ CGP.IsCompatible r Y.graph Y.cohomologyClass := by
  obtain ⟨T, w, rfl, hX⟩ := h
  by_cases h : Nonempty X.manifold.carrier
  · exact isCompatible_iff_of_isTripleReading (hX h)
  · have : IsEmpty X.manifold.carrier := not_nonempty_iff.1 h
    exact ⟨fun _ _ _ _ μ => isEmptyElim (μ 1 : X.manifold.carrier),
      fun _ _ γ => isEmptyElim (γ 1 : X.manifold.carrier)⟩

omit [r.AtLeastTwo] in
/-- A ribbon graph has an edge with a projective colour exactly when one of its points on a ribbon
has one. -/
theorem hasProjectiveEdge_iff_exists_mem_strands {M : ClosedOrientedManifold 3}
    (T : InManifold (WeightModuleB r) M.orientation) :
    HasProjectiveEdge T ↔ ∃ z ∈ T.strands, Projective z.2.2.2 := by
  constructor
  · rintro ⟨_, _, ⟨P, ρ, rfl, rfl, rfl⟩, hp⟩
    exact ⟨_, P.mem_strands_graph_iff.2
      ⟨ρ, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩, hp⟩
  · rintro ⟨z, hz, hp⟩
    obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
    · exact absurd hz (notMem_empty _)
    · obtain ⟨ρ, s, -, a, -, b, -, c, rfl⟩ := P.mem_strands_graph_iff.1 hz
      exact ⟨_, _, ⟨P, ρ, rfl, rfl, rfl⟩, hp⟩

/-- **To have an edge with a projective colour is the same condition.** -/
theorem IsSameTriple.hasProjectiveEdge_iff (h : IsSameTriple X Y) :
    X.HasProjectiveEdge ↔ HasProjectiveEdge Y.graph := by
  obtain ⟨T, w, rfl, hX⟩ := h
  by_cases h : Nonempty X.manifold.carrier
  · exact (hasProjectiveEdge_iff_of_isTripleReading (hX h)).trans
      (hasProjectiveEdge_iff_exists_mem_strands T).symm
  · have : IsEmpty X.manifold.carrier := not_nonempty_iff.1 h
    refine ⟨fun ⟨e, _⟩ => isEmptyElim (X.graph.curve e 0), fun h => ?_⟩
    obtain ⟨z, -, -⟩ := (hasProjectiveEdge_iff_exists_mem_strands T).1 h
    exact isEmptyElim z.1

/-- A triple of the proofs whose graph has no points is the official triple without a graph, with
the class of the manifold that has the same values on closed curves. -/
theorem isSameTriple_ofClosed_of_image_eq_empty (hX : X.graph.image = ∅)
    {w : singularCohomologyB ℤ X.manifold.carrier (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : ∀ (γ : C(Circle, ↥X.graph.imageᶜ)) (γ' : C(Circle, X.manifold.carrier)),
      (∀ z, γ' z = γ z) → X.omega (Canon.loopHomologyClass γ) =
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (FundamentalGroup.circleLoop γ') w) :
    IsSameTriple X (ColouredTriple.ofClosed r (ClosedOrientedManifold.ofOther X.manifold) w) := by
  refine ⟨_, _, rfl, fun ⟨x⟩ => ?_⟩
  let P : InManifold.Drawing (WeightModuleB r)
    (Manifold.Orientation.ofOther X.manifold.orientation) := InManifold.Drawing.void _ x
  obtain ⟨R⟩ := P.diagram.exists_realisation
  have hP : P.graph = InManifold.void _ := InManifold.Drawing.void_graph _ x
  refine ⟨P, R, hP, isCarriedBy_id_of_image_eq_empty hX ?_, fun γ γ' hγ => ?_⟩
  · rw [R.image_embedded, ← P.support_graph, hP, InManifold.void_support]
  · refine (h γ ⟨fun z => γ z, continuous_subtype_val.comp γ.continuous⟩ fun _ => rfl).trans ?_
    rw [singularCohomologyB.evalLoop_map]
    exact singularCohomologyB.evalLoop_congr _ _ (fun s => (hγ _).symm) w

/-- The triple of a closed manifold and a homomorphism on its first homology, without a graph, is
the official triple with the class that has the same values on closed curves. -/
theorem isSameTriple_ofClosed {N : Canon.ClosedOrientedManifold 3}
    {c : Canon.singularHomology 1 N.carrier →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {w : singularCohomologyB ℤ N.carrier (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : ∀ γ : C(Circle, N.carrier), c (Canon.loopHomologyClass γ) =
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w) :
    IsSameTriple (r := r) (Canon.ColouredTriple.ofClosed N c)
      (ColouredTriple.ofClosed r (ClosedOrientedManifold.ofOther N) w) := by
  refine isSameTriple_ofClosed_of_image_eq_empty (X := Canon.ColouredTriple.ofClosed N c)
    (eq_empty_iff_forall_notMem.2 fun y hy => ?_) fun γ γ' hγ => ?_
  · simp only [Canon.EmbeddedRibbonGraph.image, mem_union, mem_iUnion] at hy
    rcases hy with ⟨e | e, -⟩ | ⟨k, -⟩
    exacts [e.elim0, e.elim0, k.elim0]
  · refine (congrArg c (Canon.singularHomologyMap_loopHomologyClass _ _)).trans ((h _).trans ?_)
    exact singularCohomologyB.evalLoop_congr _ _ (fun s => (hγ _).symm) w

/-- **The triples without a graph agree.**  The classes of a closed manifold `N` correspond one to
one to the homomorphisms on its first homology, and the triples of corresponding ones are the
same. -/
theorem exists_equiv_isSameTriple_ofClosed (N : Canon.ClosedOrientedManifold 3) :
    ∃ e : singularCohomologyB ℤ N.carrier (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ≃
        (Canon.singularHomology 1 N.carrier →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      ∀ w, (∀ γ : C(Circle, N.carrier), e w (Canon.loopHomologyClass γ) =
          singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
            (FundamentalGroup.circleLoop γ) w) ∧
        IsSameTriple (r := r) (Canon.ColouredTriple.ofClosed N (e w))
          (ColouredTriple.ofClosed r (ClosedOrientedManifold.ofOther N) w) := by
  choose f hf using fun w : singularCohomologyB ℤ N.carrier
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 =>
      singularCohomologyB.exists_loopHomologyHom (ContinuousMap.id N.carrier) w
  have hf' : ∀ w (γ : C(Circle, N.carrier)), f w (Canon.loopHomologyClass γ) =
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w := fun w γ => hf w γ
  refine ⟨Equiv.ofBijective f ⟨fun w w' h => ?_, fun c => ?_⟩,
    fun w => ⟨hf' w, isSameTriple_ofClosed (hf' w)⟩⟩
  · exact singularCohomologyB.eq_of_evalLoop_circleLoop_eq fun γ => by rw [← hf', ← hf', h]
  · obtain ⟨w, hw⟩ := singularCohomologyB.exists_evalLoop_eq_hom c
    refine ⟨w, Canon.addMonoidHom_ext_closedCurveClass fun γ => ?_⟩
    rw [Canon.closedCurveClass_eq_loopHomologyClass, hf', hw]

end Published3.Links

end
