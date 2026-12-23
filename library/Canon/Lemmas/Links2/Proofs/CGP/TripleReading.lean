/-
The coloured triples of the proofs and the official triples read one another.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.ClassOfValues
import Canon.Bridge.Proofs.CGP.State.ValueModification.Insert

/-!
# Coloured triples and official triples

The proofs take a triple `(M, T, ω)` as one structure `Canon.ColouredTriple r`, the official notions
take a ribbon graph `T : RibbonGraphB.InManifold (WeightModuleB r) o` in an oriented manifold and a
first cohomology class of its complement. `CGP.IsTripleReading` says that a coloured triple reads an
official triple of the same manifold: they have the same ribbons, annuli and coupons with the same
colours, and their classes have one value on every closed curve off the graph.

For every `r ≥ 2` and every closed oriented 3-manifold with a point, every coloured triple reads an
official triple, and every official triple is read by a coloured triple.

## Main results

* `Published2.Links.ColouredTriple.exists_official`
* `Published2.Links.ColouredTriple.exists_reading`
-/

open CategoryTheory Set AlgebraicTopology QuantumGroup UnrolledSl2 CGP
open scoped Manifold ContDiff
open RibbonSkein.OtherBridge (IsPictureOf exists_isUprightIn exists_isPictureOf)
open Canon (ClosedEmbeddedRibbonGraph CouponColour EmbeddedRibbonGraph)

noncomputable section

namespace Published2.Links.ColouredTriple

attribute [local instance] CGP.Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- The colours of a closed graph of the proofs are translations of official colours. -/
theorem exists_isCarriedBy_substitute {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {G : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) M} (hG : G.numEnds = 0) :
    ∃ S : ClosedEmbeddedRibbonGraph (WeightModuleB r) (CouponColour (WeightModuleB r)) (𝓡 3) M,
      EmbeddedRibbonGraph.IsCarriedBy id G
        (S.substitute (Bridge.toOtherModule r).obj (Bridge.transfer r).translateCoupon).1 := by
  obtain ⟨f₂, g₂, h₁, h₂, h₃, h₄⟩ := Canon.exists_inverse_mapColours
    (f := (Bridge.toOtherModule r).obj) (g := (Bridge.transfer r).translateCoupon)
    (Bridge.moduleEquiv r).bijective fun s t =>
      ⟨(Bridge.transfer r).translateCoupon_injective,
        (Bridge.transfer r).translateCoupon_surjective⟩
  refine ⟨Canon.ClosedEmbeddedRibbonGraph.substitute f₂ g₂ ⟨G, hG⟩, ?_⟩
  refine EmbeddedRibbonGraph.isCarriedBy_id_of_strandsAlong_eq ?_ ?_
  · rw [ModelBox.strandsAlong_substitute, ModelBox.strandsAlong_substitute, image_image]
    refine Eq.symm ?_
    refine (image_congr (g := id) ?_).trans (image_id _)
    exact fun q _ => Prod.ext (h₂ q.1) rfl
  · rw [ModelBox.couponsAlong_substitute, ModelBox.couponsAlong_substitute, image_image]
    refine Eq.symm ?_
    refine (image_congr (g := id) ?_).trans (image_id _)
    exact fun q _ => Prod.ext (h₃ q.1) rfl

/-- A coloured triple reads every picture of its graph, with some class. -/
theorem exists_isTripleReading {Y : Canon.ColouredTriple r} [Nonempty Y.manifold.carrier]
    {S : ClosedEmbeddedRibbonGraph (WeightModuleB r) (CouponColour (WeightModuleB r)) (𝓡 3)
      Y.manifold.carrier}
    (hS : EmbeddedRibbonGraph.IsCarriedBy id Y.graph
      (S.substitute (Bridge.toOtherModule r).obj (Bridge.transfer r).translateCoupon).1)
    {T : RibbonGraphB.InManifold (WeightModuleB r)
      (Manifold.Orientation.ofOther Y.manifold.orientation)} (hT : IsPictureOf S T) :
    ∃ w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      IsTripleReading Y T w := by
  obtain ⟨hi, Q, R, hQ, hR⟩ := exists_drawing_of_isPictureOf hS hT
  let j : C(↥(T.support)ᶜ, ↥Y.graph.imageᶜ) :=
    ⟨fun p => ⟨p, fun h => p.2 (hi.subset h)⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨w, hw⟩ := singularCohomologyB.exists_evalLoop_eq_hom
    (Y.omega.comp (Canon.singularHomologyMap 1 j))
  refine ⟨w, Q, R, hQ, hR, fun γ γ' h => ?_⟩
  rw [hw, AddMonoidHom.comp_apply, Canon.singularHomologyMap_loopHomologyClass]
  exact congrArg (fun δ => Y.omega (Canon.loopHomologyClass δ))
    (ContinuousMap.ext fun z => Subtype.ext (h z).symm)

/-- **Every coloured triple reads an official triple** of the same manifold, when the manifold has a
point. -/
theorem exists_official (Y : Canon.ColouredTriple r) [Nonempty Y.manifold.carrier] :
    ∃ (T : RibbonGraphB.InManifold (WeightModuleB r)
        (Manifold.Orientation.ofOther Y.manifold.orientation))
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      IsTripleReading Y T w := by
  obtain ⟨S, hS⟩ := exists_isCarriedBy_substitute Y.isClosed
  obtain ⟨χ, hχ⟩ := exists_isUprightIn (Manifold.Orientation.ofOther Y.manifold.orientation) S
  obtain ⟨T, hT⟩ := exists_isPictureOf hχ
  exact ⟨T, exists_isTripleReading hS hT⟩

/-- **Every official triple is read by a coloured triple** of the same manifold, when the manifold
is closed and has a point. -/
theorem exists_reading {X : Canon.ClosedOrientedManifold 3} [Nonempty X.carrier]
    (T : RibbonGraphB.InManifold (WeightModuleB r) (Manifold.Orientation.ofOther X.orientation))
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    ∃ (G : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
        (CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) X.carrier) (hG : G.numEnds = 0)
      (θ : Canon.singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      IsTripleReading ⟨X, G, hG, θ⟩ T w := by
  obtain ⟨P, rfl⟩ := T.exists_graph_eq
  obtain ⟨R⟩ := P.diagram.exists_realisation
  obtain ⟨θ, hθ⟩ := exists_omega (X₀ := X) (e := Diffeomorph.refl (𝓡 3) X.carrier ∞)
    (T := P.graph) (K := (R.embedded (weightLabelling P.diagram.colouring) P.isEmbeddingOn
      P.support_subset_nhd P.diagram.not_isFree_empty).1.image)
    (by rw [R.image_embedded, ← P.support_graph]; simp) w
  exact ⟨(R.embedded (weightLabelling P.diagram.colouring) P.isEmbeddingOn P.support_subset_nhd
    P.diagram.not_isFree_empty).1, (R.embedded (weightLabelling P.diagram.colouring)
    P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty).2, θ,
    ⟨P, R, rfl, EmbeddedRibbonGraph.isCarriedBy_id _, fun γ γ' h => hθ γ γ' h⟩⟩

end Published2.Links.ColouredTriple

end
