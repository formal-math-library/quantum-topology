/-
Readings of a coloured triple from space under motions of space.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.MarkLift
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Compact
import Canon.Other.Proofs.Lemmas.Manifold.Graph.Meridians
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Embedding
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.NumberedUnion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Motion

/-!
# Readings of a triple under motions of space

A coloured triple may be read from space through surgery on a framed link, which carries a graph
in space onto the graph of the triple.  Let a motion of space carry one link onto another and
respect the two surgery maps.  Then it carries the graph of the one reading onto the graph of the
other, and the degrees on the components agree.

## Main results

* `Published3.Links.isCarriedBy_of_motion`
* `Published3.Links.degree_eq_of_motion`
-/

open CategoryTheory Set Function Canon
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {Y : ColouredTriple r} {L L' : SpatialFramedLink}
  {G G' : SpaceRibbonGraph r} {τ : Fin L.numComponents → ℝ × ℂ → E3}
  {τ' : Fin L'.numComponents → ℝ × ℂ → E3} {ψ ψ' : SphereThree → Y.manifold.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → Y.manifold.carrier}
  {σ' : Fin L'.numComponents → ℝ × ℂ → Y.manifold.carrier}
  {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {g' : Fin L'.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- A point is moved into the second link exactly when it lies in the first. -/
theorem motion_mem_image_iff {Φ : AmbientIsotopy}
    {e : Fin L.numComponents ≃ Fin L'.numComponents}
    (hc : ∀ i t, Φ.toFun 1 (L.curve i t) = L'.curve (e i) t) (x : E3) :
    Φ.toFun 1 x ∈ L'.toLink.image ↔ x ∈ L.toLink.image := by
  simp only [Link.image, mem_iUnion, mem_range]
  refine ⟨fun ⟨k, t, hk⟩ => ?_, fun ⟨k, t, hk⟩ => ⟨e k, t, by rw [← hc k t, hk]⟩⟩
  obtain ⟨k, rfl⟩ := e.surjective k
  exact ⟨k, t, Φ.injective_at 1 ((hc k t).trans hk)⟩

/-- **A motion that respects two surgery maps carries the graph of the one reading of a triple
onto that of the other.** -/
theorem isCarriedBy_of_motion (hg : L'.toLink.IsSurgeryGluing Y.manifold.orientation τ' ψ' σ')
    (h : Disjoint L.toLink.image G.1.image)
    (hG : EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree) G.1 Y.graph)
    (h' : Disjoint L'.toLink.image G'.1.image)
    (hG' : EmbeddedRibbonGraph.IsCarriedBy (ψ' ∘ toSphereThree) G'.1 Y.graph)
    {Φ : AmbientIsotopy} {e : Fin L.numComponents ≃ Fin L'.numComponents}
    (hc : ∀ i t, Φ.toFun 1 (L.curve i t) = L'.curve (e i) t)
    (hψ : ∀ x ∉ L.toLink.image, ψ' (toSphereThree (Φ.toFun 1 x)) = ψ (toSphereThree x)) :
    EmbeddedRibbonGraph.IsCarriedBy (Φ.toFun 1) G.1 G'.1 := by
  have hnm : ∀ {x}, x ∉ L'.toLink.image → toSphereThree x ∉ L'.toLink.sphereImage :=
    fun {x} hx hm => hx (toSphereThree_injective.mem_set_image.1 hm)
  refine EmbeddedRibbonGraph.IsCarriedBy.of_comp (V := L'.toLink.imageᶜ)
    L'.toLink.isCompact_image.isClosed.isOpen_compl
    (fun x hx y hy hxy => toSphereThree_injective (hg.exterior_injective (hnm hx) (hnm hy) hxy))
    (fun x hx => (CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp
      (hg := hg.exterior_localDiffeomorph _ (hnm hx)))
    (fun x hx hxL => disjoint_left.1 h' hxL hx) (fun x hx => ⟨?_, ?_⟩) hG hG'
  · exact ((Φ.smooth_at 1).differentiable (by simp) x).mdifferentiableAt
  · filter_upwards [L.toLink.isCompact_image.isClosed.isOpen_compl.mem_nhds
      (fun hxL => disjoint_left.1 h hxL hx)] with z hz
    exact ⟨fun hm => hz ((motion_mem_image_iff hc z).1 hm), hψ z hz⟩

/-- A component of a link has a meridian that avoids a closed graph off the link. -/
theorem exists_isMeridianLoop (h : Disjoint L.toLink.image G.1.image) (i : Fin L.numComponents) :
    ∃ γ : C(Circle, ↥(L.toLink.image ∪ G.1.image)ᶜ),
      IsMeridianLoop (standardOrientation 3) (L.toLink.image ∪ G.1.image) (L.curve i) univ γ := by
  set U := L.numberedUnion id G h
  have hL := (L.toFramedLink.image_toRibbonGraph (Coupon := GraphCoupon L.numComponents
    (CouponColour (UnrolledWeightModule r))) fun i => Sum.inl i).trans L.toFramedLink_image_eq
  have hU : U.1.image = L.toLink.image ∪ G.1.image :=
    (EmbeddedRibbonGraph.image_union _ _ (h.mono_left hL.le)).trans (congrArg₂ _ hL rfl)
  obtain ⟨γ, hγ⟩ := U.1.exists_isMeridianLoop U.2 (Sum.inl (Fin.castAdd _ i))
  rw [show U.1.curve (Sum.inl (Fin.castAdd _ i)) = L.curve i from funext fun t =>
    congrArg (fun b : ℝ → TangentBundle (𝓡 3) E3 => (b t).proj) (Fin.append_left _ _ i)] at hγ
  exact hU ▸ ⟨γ, hγ⟩

/-- **A motion that respects two surgery maps keeps the degrees.** -/
theorem degree_eq_of_motion (hg : L.toLink.IsSurgeryGluing Y.manifold.orientation τ ψ σ)
    (h : Y.IsReadBy L ψ G g) (h' : Y.IsReadBy L' ψ' G' g') {Φ : AmbientIsotopy}
    {e : Fin L.numComponents ≃ Fin L'.numComponents}
    (hc : ∀ i t, Φ.toFun 1 (L.curve i t) = L'.curve (e i) t)
    (hψ : ∀ x ∉ L.toLink.image, ψ' (toSphereThree (Φ.toFun 1 x)) = ψ (toSphereThree x))
    (hG : Φ.toFun 1 '' G.1.image = G'.1.image) (i : Fin L.numComponents) : g' (e i) = g i := by
  have hnm : ∀ {x}, x ∉ L.toLink.image → toSphereThree x ∉ L.toLink.sphereImage :=
    fun {x} hx hm => hx (toSphereThree_injective.mem_set_image.1 hm)
  have hmem : ∀ x, Φ.toFun 1 x ∈ L'.toLink.image ∪ G'.1.image ↔
      x ∈ L.toLink.image ∪ G.1.image := fun x => by
    rw [← hG, mem_union, mem_union, motion_mem_image_iff hc, (Φ.injective_at 1).mem_set_image]
  obtain ⟨γ, hγ⟩ := exists_isMeridianLoop h.disjoint i
  have hoff : ∀ z, (γ z : E3) ∉ L.toLink.image := fun z hz => (γ z).2 (Or.inl hz)
  -- the meridian in the manifold
  have hY : ∀ z, ψ (toSphereThree (γ z)) ∈ Y.graph.imageᶜ := fun z hz => by
    have hi : (ψ ∘ toSphereThree) '' G.1.image = Y.graph.image := h.carried.image_eq
    rw [← hi] at hz
    obtain ⟨x, hx, hxz⟩ := hz
    refine (γ z).2 (Or.inr ?_)
    rwa [← toSphereThree_injective (hg.exterior_injective
      (hnm fun hxL => disjoint_left.1 h.disjoint hxL hx) (hnm (hoff z)) hxz)]
  let γY : C(Circle, ↥Y.graph.imageᶜ) :=
    ⟨fun z => ⟨ψ (toSphereThree (γ z)), hY z⟩, Continuous.subtype_mk
      (continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (g := ψ)
        (hg.exterior_localDiffeomorph _ (hnm (hoff z))).contMDiffAt.continuousAt
        (continuous_toSphereThree.comp
          (continuous_subtype_val.comp γ.continuous)).continuousAt) _⟩
  -- the meridian moved
  let γ' : C(Circle, ↥(L'.toLink.image ∪ G'.1.image)ᶜ) :=
    ⟨fun z => ⟨Φ.toFun 1 (γ z), fun hz => (γ z).2 ((hmem _).1 hz)⟩,
      ((Φ.smooth_at 1).continuous.comp
        (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩
  let Φd : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 :=
    { toFun := Φ.toFun 1
      invFun := Φ.invFun 1
      left_inv := Φ.left_inv 1
      right_inv := Φ.right_inv 1
      contMDiff_toFun := (Φ.smooth_at 1).contMDiff
      contMDiff_invFun := (Φ.smooth_inv_at 1).contMDiff }
  rw [h.degree i γ γY hγ fun _ => rfl]
  exact h'.degree (e i) γ' γY (hγ.map_isLocalDiffeomorph (o' := standardOrientation 3)
    Φd.isLocalDiffeomorph Φd.injective (Φ.preservesOrientationAt_toFun 1) hmem strictMono_id
    continuous_id (mapsTo_univ _ _) (fun t _ => hc i t) fun _ => rfl)
      fun z => (hψ _ (hoff z)).symm

end Published3.Links

end
