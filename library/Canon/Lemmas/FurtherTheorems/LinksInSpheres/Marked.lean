/-
Links in 3-spheres marked by links of Euclidean space, and charts of the marked sphere.
-/
import Canon.Lemmas.FloerLinks.BallCoordinates.Parametrisation
import Canon.Lemmas.FoamCategories.Ball.LinkBall
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ChartReading
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.Marking
import Canon.FurtherTheorems.LinksInSpheres.Cobordism

/-!
# Marked links in 3-spheres

A marking of a link in a 3-sphere is a positive diffeomorphism from the unit sphere with a link of
space that goes to the link.  It makes the 3-sphere the boundary of the unit ball with that link, so
a chart of the unit sphere becomes a chart of the linked ball.

## Main definitions and results

* `FurtherTheorems.LinksInSpheres.Marking X`: markings of the link `X` in a 3-sphere.
* `FurtherTheorems.LinksInSpheres.Marking.toBall`: the 3-sphere as the boundary of the unit ball.
* `FurtherTheorems.LinksInSpheres.Marking.chart`: the standard chart.
* `FurtherTheorems.LinksInSpheres.Marking.exists_linkChart`: charts from charts of the unit sphere.
-/

open BordismB FoamCat Set Manifold Function Metric FloerLinks FloerLinks.Ball
open Lasagna.GlTwo (R3)
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A marking of a link in a 3-sphere: a positive diffeomorphism from the unit sphere that carries a
link of space to the link. -/
structure Marking (X : LinkInSphere) where
  /-- The number of components. -/
  numComponents : ℕ
  /-- The link of space. -/
  link : Knot.Link (𝓡 3) R3 numComponents
  /-- The diffeomorphism. -/
  toDiffeo : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ X.sphere.carrier
  /-- It keeps orientation. -/
  preserves' : (sphereOrientation 3).Preserves X.sphere.orientation toDiffeo
  /-- The link of space goes to the link. -/
  isLinkSeen' : IsLinkSeen X.link.tangents (fun x => toDiffeo (Knot.stereoInv x)) link

namespace Marking

variable {X : LinkInSphere}

instance : Nonempty (Marking X) := by
  obtain ⟨n, L, e, he, hL⟩ := exists_marking X.isSphere' X.link
  exact ⟨⟨n, L, e, he, hL⟩⟩

variable (P : Marking X)

include P in
/-- The 3-sphere is connected. -/
theorem preconnectedSpace : PreconnectedSpace X.sphere.carrier := by
  have : PreconnectedSpace S₃ := Subtype.preconnectedSpace (isPreconnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num) 0 1)
  exact P.toDiffeo.surjective.denseRange.preconnectedSpace P.toDiffeo.continuous

/-- The unit ball with the link of the marking. -/
abbrev ball : BallLink :=
  BallLink.unitBall P.link

/-- The 3-sphere as the boundary of the unit ball. -/
def toBall (x : X.sphere.carrier) : P.ball.space :=
  UnitBall.retract (P.toDiffeo.symm x : S₃)

/-- This map is smooth. -/
theorem contMDiff_toBall : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ P.toBall := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact UnitBall.contMDiffOn_retract.comp_contMDiff
    (contMDiff_coe_sphere.comp P.toDiffeo.symm.contMDiff) fun x => sphere_subset_closedBall
      (P.toDiffeo.symm x).2

/-- It makes the 3-sphere the oriented boundary. -/
theorem isBoundary_toBall : X.sphere.orientation.IsBoundary P.toBall P.ball.orientation :=
  UnitBall.isBoundary_retract_sphere.comp_of_preserves (P.toDiffeo.symm.contMDiff.of_le (by simp))
    P.toDiffeo.symm.toHomeomorph.isEmbedding P.toDiffeo.symm.surjective
    P.preserves'.diffeomorph_symm

/-- Stereographic projection from the north pole is a chart of the unit ball. -/
theorem isChart_chart :
    P.ball.IsChart (UnitBall.retract (EuclideanSpace.single 3 1)) UnitBall.chart :=
  ⟨UnitBall.pole_mem_boundary, UnitBall.pole_notMem_link P.link, UnitBall.contMDiff_chart,
    UnitBall.chart_injective, UnitBall.mfderiv_chart_injective, UnitBall.range_chart,
    fun x _ hν => UnitBall.exists_positive_chart_basis x hν⟩

/-- The standard chart of the unit ball with the link of the marking. -/
def chart : LinkChart P.ball where
  point := UnitBall.retract (EuclideanSpace.single 3 1)
  toFun := UnitBall.chart
  isChart' := P.isChart_chart
  link := P.link
  isLinkInChart' := ⟨⟨_, P.isChart_chart⟩, fun _ _ => rfl⟩

/-- A point goes to the link of the ball only if it lies on the link. -/
theorem mem_link_of_toBall_mem {x : X.sphere.carrier} (hx : P.toBall x ∈ P.ball.link.carrier) :
    x ∈ X.link.carrier := by
  obtain ⟨i, s, h⟩ := mem_iUnion.1 hx
  have h' : P.toBall (P.toDiffeo (Knot.stereoInv (P.link i s))) = P.toBall x := by
    rw [← h, toBall, P.toDiffeo.symm_apply_apply]
    exact UnitBall.retract_stereoInv _
  obtain rfl := P.isBoundary_toBall.2.1.injective h'
  have hv := P.isLinkSeen'.ge ⟨i, s, 1, one_pos, rfl⟩
  exact ⟨_, hv, rfl⟩

/-- The link of a chart of the unit ball is the link of the 3-sphere, seen in that chart. -/
theorem isLinkSeen_link {f : S₃ → X.sphere.carrier} {τ : R3 → S₃} {a : LinkChart P.ball}
    (ha : ∀ x, a.toFun x = P.toBall (f (τ x))) :
    IsLinkSeen X.link.tangents (fun x => f (τ x)) a.link := by
  have h : ∀ i, (fun r => f (τ (a.link i r))) = fun r => P.toDiffeo (Knot.stereoInv (P.link i r)) :=
    fun i => funext fun r => P.isBoundary_toBall.2.1.injective <| by
      rw [← ha, toBall, P.toDiffeo.symm_apply_apply]
      exact (a.isLinkInChart'.2 i r).trans (UnitBall.retract_stereoInv _).symm
  rw [P.isLinkSeen', IsLinkSeen]
  ext v
  refine exists_congr fun i => exists_congr fun s => exists_congr fun c =>
    and_congr_right fun _ => ?_
  have h1 : ∀ γ : ℝ → X.sphere.carrier, (fun r => f (τ (a.link i r))) = γ →
      (v = ⟨γ s, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s (1 : ℝ)⟩ ↔ v = ⟨f (τ (a.link i s)),
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => f (τ (a.link i r))) s (1 : ℝ)⟩) := by
    rintro _ rfl
    rfl
  exact h1 _ (h i)

/-- **Charts of the unit ball from charts of the unit sphere.** -/
theorem exists_linkChart {f : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ X.sphere.carrier}
    (hf : (sphereOrientation 3).Preserves X.sphere.orientation f) {q : S₃} {τ : R3 → S₃}
    (hτ : IsSphereChart q τ) (hq : f q ∉ X.link.carrier) :
    ∃ a : LinkChart P.ball, a.point = P.toBall (f q) ∧ ∀ x, a.toFun x = P.toBall (f (τ x)) := by
  obtain ⟨a, ha, ha'⟩ := Ball.exists_linkChart P.ball _ _ (isChart_comp_sphereChart
    (P.contMDiff_toBall.comp f.contMDiff) (isBoundary_comp P.isBoundary_toBall hf) hτ
    fun h => hq (P.mem_link_of_toBall_mem h))
  exact ⟨a, ha, fun x => congrFun ha' x⟩

end Marking

end FurtherTheorems.LinksInSpheres

end
