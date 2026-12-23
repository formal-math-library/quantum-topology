/-
Invariance under stabilisation depends only on the region of the point of the connected sum.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.ISO.Chain
import Canon.Lemmas.FloerAnalysis.Stab.Admissible
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.Proofs.Uniqueness

/-!
# Invariance at one point and in its region

Stabilisations at two points of one region are diffeomorphic, and diffeomorphic diagrams have
equivalent hat complexes.  So invariance under stabilisation at one point gives it at every point
of the region, and it is enough to prove it for one model at a point of each region.

## Main definitions

* `FloerAnalysis.Stab.HasDiffeomorphismInvariance`: what is used about diffeomorphisms.
* `FloerAnalysis.Stab.IsInvariantAt`: invariance under stabilisations at a point.

## Main results

* `FloerAnalysis.PointedDiagram.IsStabilisation.notMem_circles`: the further points of a
  stabilisation are off its circles.
* `FloerAnalysis.Stab.isInvariantAt_of_stabilisation`: one stabilisation settles a region.
-/

open Set
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

namespace PointedDiagram.IsStabilisation

open _root_.FloerAnalysis.PointedDiagram

variable {D D' : PointedDiagram} {z : Set D.Surface} {z' : Set D'.Surface}

/-- The images of points off the circles are off the circles of a stabilisation. -/
theorem notMem_circles (h : IsStabilisation D z D' z')
    (hz : ∀ x ∈ z, ∀ i, x ∉ range (D.lower i) ∪ range (D.upper i)) :
    ∀ y ∈ z', ∀ i, y ∉ range (D'.lower i) ∪ range (D'.upper i) := by
  obtain ⟨p, f, -, -, -, hpz, hsrc, -, hA, hB, -, hzz⟩ := h.exists_punctured_homeomorph
  intro y hy i
  obtain ⟨x, hx, rfl⟩ : y ∈ f '' z := hzz ▸ hy
  have hxs : x ∈ f.source := hsrc ▸ fun he => hpz (he ▸ hx)
  rintro (hi | hi)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 ((hA x hxs).2 (mem_iUnion.2 ⟨i, hi⟩))
    exact hz x hx k (Or.inl hk)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 ((hB x hxs).2 (mem_iUnion.2 ⟨i, hi⟩))
    exact hz x hx k (Or.inr hk)

end PointedDiagram.IsStabilisation

namespace Stab

open _root_.FloerAnalysis.Stab
open PointedDiagram

/-- Diffeomorphic admissible pointed diagrams have equivalent hat complexes. -/
def HasDiffeomorphismInvariance : Prop :=
  ∀ (D D' : PointedDiagram) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface),
    D.IsPointedDiffeomorphism D' e → D.IsAdmissible →
    ∀ (A : AnalyticData D) (A' : AnalyticData D') (z : Finset D.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i)) →
      AreHatEquivalentForGenericPaths A z A' (z.map e.toEquiv.toEmbedding)

variable (D : PointedDiagram) (z : Finset D.Surface)

/-- Every stabilisation of `D` at `p` that respects `z` has a hat complex equivalent to that of
`D`, for all data and generic paths. -/
def IsInvariantAt (p : D.Surface) : Prop :=
  ∀ (D' : PointedDiagram) (z' : Finset D'.Surface),
    IsStabilisationAt D (z : Set D.Surface) D' (z' : Set D'.Surface) p →
    ∀ (data : AnalyticData D) (data' : AnalyticData D'),
      AreHatEquivalentForGenericPaths data z data' z'

/-- The points at which a stabilisation may be made. -/
def avoided : Set D.Surface :=
  (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ (z : Set D.Surface)

variable {D z}

/-- The set of the points to avoid is closed. -/
theorem isClosed_avoided : IsClosed (avoided D z) :=
  D.isClosed_union_points z.finite_toSet.isClosed

/-- **One stabilisation settles a region.**  If some stabilisation at `p` has an equivalent hat
complex, then so has every stabilisation at a point of the region of `p`. -/
theorem isInvariantAt_of_stabilisation (hdiffeo : HasDiffeomorphismInvariance)
    (hz : ∀ x ∈ z, ∀ i, x ∉ range (D.lower i) ∪ range (D.upper i)) (hD : D.IsAdmissible)
    {D₁ : PointedDiagram} {z₁ : Finset D₁.Surface} {p q : D.Surface}
    (h₁ : IsStabilisationAt D (z : Set D.Surface) D₁ (z₁ : Set D₁.Surface) p)
    (he : ∀ (data : AnalyticData D) (data₁ : AnalyticData D₁),
      AreHatEquivalentForGenericPaths data z data₁ z₁)
    (hq : q ∈ connectedComponentIn (avoided D z)ᶜ p) : IsInvariantAt D z q := by
  intro D' z' h' data data'
  obtain ⟨e, hed, hez⟩ := h₁.areDiffeomorphic_of_mem z.finite_toSet.isClosed h' hq
  have hs₁ : D.IsStabilisation (z : Set D.Surface) D₁ (z₁ : Set D₁.Surface) :=
    (isStabilisation_iff _ _ _ _).2 ⟨p, h₁⟩
  obtain ⟨data₁⟩ := Diag.nonempty_analyticData D₁
  have hmap : z₁.map e.toEquiv.toEmbedding = z' := Finset.coe_injective <| by
    rw [Finset.coe_map]; exact hez
  have h₂ := hdiffeo D₁ D' e hed (hs₁.isAdmissible hD) data₁ data' z₁ fun x hx i =>
    ⟨fun h => hs₁.notMem_circles hz x hx i (Or.inl h),
      fun h => hs₁.notMem_circles hz x hx i (Or.inr h)⟩
  exact (he data data₁).comp (hmap ▸ h₂)

/-- Invariance is the same at all points of a region. -/
theorem isInvariantAt_of_mem (hdiffeo : HasDiffeomorphismInvariance)
    (hz : ∀ x ∈ z, ∀ i, x ∉ range (D.lower i) ∪ range (D.upper i)) (hD : D.IsAdmissible)
    {p q : D.Surface} (hp : IsInvariantAt D z p)
    (hq : q ∈ connectedComponentIn (avoided D z)ᶜ p) : IsInvariantAt D z q := by
  classical
  have hpa : p ∈ (avoided D z)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨q, hq⟩
  obtain ⟨c, hcp, hc, hcO⟩ := exists_coordinates isClosed_avoided.isOpen_compl hpa
  have hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w) :=
    Set.disjoint_left.2 fun x hx h => hcO hx (Or.inl h)
  have hcz : Disjoint (c.coord 0).source (z : Set D.Surface) :=
    Set.disjoint_left.2 fun x hx h => hcO hx (Or.inr h)
  have h₁ : IsStabilisationAt D (z : Set D.Surface) (modelDiagram D c hc hdis)
      ((z.image (oldMap c) : Finset (ModelSurface c)) : Set (ModelSurface c)) p := by
    rw [Finset.coe_image, ← hcp]
    exact isStabilisation_modelDiagram D c hc hdis hcz
  exact isInvariantAt_of_stabilisation hdiffeo hz hD h₁ (hp _ _ h₁) hq

end Stab

end FurtherProofs.RationalSurgery.FloerAnalysis
