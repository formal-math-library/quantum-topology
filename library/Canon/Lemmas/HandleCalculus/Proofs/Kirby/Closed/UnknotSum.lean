/-
Split unions with a zero-framed flat circle and sums of copies of the product of a circle and a
sphere.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Closed.HandleSum
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.SplitUnionKirby
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.Empty
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FlatUnknotSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpherePresentations
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.OrientedHomeomorph

/-!
# A zero-framed split circle adds one copy of `S¹ × S²`

Surgery on a split union with a zero-framed flat circle is a connected sum with `S¹ × S²`.  So it
is a sum of `k + 1` copies exactly when surgery on the other part is a sum of `k`, and it is never
the sphere.

## Main results

* `HandleCalculus.isHandleSum_succ_iff_of_isSplitUnion`
* `HandleCalculus.not_isHandleSum_zero_of_isSplitUnion`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Topology
open Canon (SpatialFramedLink ClosedOrientedManifold)

namespace HandleCalculus

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- Zero surgery on the flat circle gives the product of a circle and a sphere. -/
theorem isSurgeryPresentation_circleTimesSphere {U : SpatialFramedLink}
    (hU : U.toLink = Canon.Link.unlink 1) (hf : ∀ i, U.framingNumber i = 0) :
    U.IsSurgeryPresentation Canon.CircleSurgery.circleTimesSphereManifold.orientation := by
  obtain ⟨L, v, hv⟩ := U
  subst hU
  refine ⟨_, SpatialFramedLink.isIsotopicUnoriented_refl _, ?_⟩
  rw [show SpatialFramedLink.framingNumber _ = fun _ => 0 from funext hf]
  exact Canon.CircleSurgery.isIntegralSurgery_unlink_one_zero

/-- A presentation of a manifold homeomorphic to the sphere is Kirby equivalent to the empty
link. -/
theorem isKirbyEquivalent_flatUnlink_zero_of_homeomorph {A : SpatialFramedLink}
    {M : ClosedOrientedManifold 3} (hA : A.IsSurgeryPresentation M.orientation)
    (e : M.carrier ≃ₜ S3) : A.IsKirbyEquivalent (SpatialFramedLink.flatUnlink 0) := by
  have : ConnectedSpace M.carrier := hA.connectedSpace
  have : ConnectedSpace (Canon.UnitSphere 3) := e.surjective.connectedSpace e.continuous
  obtain ⟨f⟩ := Canon.nonempty_diffeomorph_of_homeomorph M.orientation
    (Canon.ManifoldOrientation.sphere 3) e
  exact (hA.areOrientedHomeomorphic_iff_isKirbyEquivalent
    (SpatialFramedLink.isSurgeryPresentation_of_numComponents_eq_zero rfl)).1
      (ClosedOrientedManifold.areOrientedHomeomorphic_sphere_of_diffeomorph f)

variable {A U G : SpatialFramedLink} {M N : ClosedOrientedManifold 3}

/-- The sum presented by a split union with a zero-framed flat circle: when the other part
presents a sphere, it is `S¹ × S²`. -/
theorem exists_isOrientedConnectedSum_of_isSplitUnion (h : A.IsSplitUnion U G)
    (hU : U.toLink = Canon.Link.unlink 1) (hf : ∀ i, U.framingNumber i = 0)
    (hA : A.IsSurgeryPresentation M.orientation) (hG : G.IsSurgeryPresentation N.orientation) :
    ∃ (Q X : ClosedOrientedManifold 3)
      (_ : Canon.IsOrientedConnectedSum M.orientation Q.orientation X.orientation),
      Nonempty (Q.carrier ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ConnectedSpace X.carrier ∧ Nonempty (X.carrier ≃ₜ N.carrier) ∧
      (Nonempty (M.carrier ≃ₜ S3) →
        Nonempty (X.carrier ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  have hQ := isSurgeryPresentation_circleTimesSphere hU hf
  obtain ⟨X, G', hX, hG', hXG⟩ := h.exists_presented_connectedSum hA hQ
  obtain ⟨g, hg⟩ := hXG
  obtain ⟨g', -⟩ :=
    (show G.IsKirbyEquivalent G from .refl G).areOrientedHomeomorphic hG' hG
  have : ConnectedSpace G'.carrier := hG'.connectedSpace
  refine ⟨_, X, hX, ⟨Homeomorph.refl _⟩, g.symm.surjective.connectedSpace g.symm.continuous,
    ⟨g.trans g'⟩, fun ⟨e⟩ => ?_⟩
  -- the link is then Kirby equivalent to the circle
  obtain ⟨L₀, hL₀⟩ := (SpatialFramedLink.flatUnlink 0).exists_isSplitUnion U
  have hU₀ : L₀.IsIsotopic U := by
    obtain ⟨E', U', hap, ⟨w, -⟩, hUU, -, -, hL⟩ := hL₀
    have h0 : E'.numComponents = 0 := (by simpa using (Fintype.card_congr w).symm :
      E'.numComponents = (SpatialFramedLink.flatUnlink 0).numComponents)
    exact (hL.trans (SpatialFramedLink.join_isIsotopic_self hap h0)).trans hUU.symm
  have hK : G.IsKirbyEquivalent U :=
    .trans _ L₀ _ (h.isKirbyEquivalent hL₀ (isKirbyEquivalent_flatUnlink_zero_of_homeomorph hA e)
      (.refl U)) (.rel _ _ (.inl hU₀.isIsotopicUnoriented))
  obtain ⟨q, -⟩ := hK.areOrientedHomeomorphic hG' hQ
  exact ⟨(g.trans q).trans (Homeomorph.refl _)⟩

/-- **A zero-framed split circle adds one copy of `S¹ × S²`.** -/
theorem isHandleSum_succ_iff_of_isSplitUnion (h : A.IsSplitUnion U G)
    (hU : U.toLink = Canon.Link.unlink 1) (hf : ∀ i, U.framingNumber i = 0)
    (hA : A.IsSurgeryPresentation M.orientation) (hG : G.IsSurgeryPresentation N.orientation)
    (k : ℕ) : IsHandleSum (k + 1) N ↔ IsHandleSum k M := by
  obtain ⟨Q, X, hX, hQ, hc, ⟨e⟩, hs⟩ :=
    exists_isOrientedConnectedSum_of_isSplitUnion h hU hf hA hG
  exact ⟨fun hN => (isHandleSum_succ_iff hX hQ hs k).1 (hN.of_homeomorph e.symm),
    fun hM => ((isHandleSum_succ_iff hX hQ hs k).2 hM).of_homeomorph e⟩

/-- Surgery on a split union with a zero-framed flat circle is not the sphere. -/
theorem not_isHandleSum_zero_of_isSplitUnion (h : A.IsSplitUnion U G)
    (hU : U.toLink = Canon.Link.unlink 1) (hf : ∀ i, U.framingNumber i = 0)
    (hA : A.IsSurgeryPresentation M.orientation) (hG : G.IsSurgeryPresentation N.orientation) :
    ¬ IsHandleSum 0 N := by
  rintro ⟨P, L, hL, -, hP, ⟨e⟩⟩
  obtain ⟨Q, X, hX, ⟨q⟩, hc, ⟨g⟩, -⟩ :=
    exists_isOrientedConnectedSum_of_isSplitUnion h hU hf hA hG
  rw [List.eq_nil_of_length_eq_zero hL] at hP
  obtain ⟨s⟩ := hP
  obtain ⟨hXt, ⟨oX⟩⟩ := exists_topological X
  obtain ⟨A', B, ⟨eA⟩, ⟨eB⟩, hsum⟩ := exists_isConnectedSum_of_smooth hX
    (⟨X.carrier, hXt, oX⟩ : TopManifold.OrientedManifold.{0} 3) (Homeomorph.refl _)
  obtain ⟨i₁, i₂, j₁, j₂, hd⟩ := KneserMilnor.exists_isSumBy hsum
  have := A'.isTopologicalManifold.t2Space
  have := B.isTopologicalManifold.t2Space
  have : ConnectedSpace M.carrier := hX.1
  have : ConnectedSpace Q.carrier := hX.2.1
  have : ConnectedSpace A'.carrier := eA.symm.surjective.connectedSpace eA.symm.continuous
  have : ConnectedSpace B.carrier := eB.symm.surjective.connectedSpace eB.symm.continuous
  obtain ⟨-, ⟨f⟩⟩ := KneserMilnor.nonempty_homeomorph_sphere_summands
    ((g.trans e.symm).trans s) hd.chart₁ hd.chart₂ hd.piece₁ hd.piece₂ hd.cover hd.meet hd.glue
  exact isEmpty_homeomorph_sphere.false ((q.symm.trans eB.symm).trans f)

end HandleCalculus

end
