/-
The foot of a point on the page of angle `π`.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.SmoothTurn

/-!
# The foot of a point on a page

The pages of angle `0` and `π` of an open book make, with the binding, a closed surface.  Off the
binding every point is carried to the page of angle `π` by the smooth turn of the pages; the point
reached is its foot, which depends smoothly on the point off the page of angle `0`.

## Main definitions

* `FurtherProofs.ContactClass.IsDoublePage L π ι`: the map `ι` is the closed surface.
* `FurtherProofs.ContactClass.pageFoot π H ι x`: the foot of `x`.

## Main results

* `FurtherProofs.ContactClass.exists_isDoublePage`: the surface exists.
* `FurtherProofs.ContactClass.IsDoublePage.contMDiffAt_pageFoot`: the foot is smooth.
-/

noncomputable section

open Set Function Filter ContactClass Topology
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {ι : X → M}

/-- The map `ι` embeds a closed surface as the union of the binding and the pages of angle `0` and
`π`. -/
structure IsDoublePage (L : Knot.Link (𝓡 3) M n) (π : M → ℂ) (ι : X → M) : Prop where
  /-- The surface is embedded. -/
  isEmbedding : IsEmbedding ι
  /-- The embedding is smooth. -/
  contMDiff : ContMDiff (𝓡 2) (𝓡 3) ∞ ι
  /-- It is an immersion. -/
  injective_mfderiv : ∀ y, Injective (mfderiv (𝓡 2) (𝓡 3) ι y)
  /-- Its image consists of the binding and two pages. -/
  range_eq : range ι = {q | q ∈ (⋃ i, range (L i)) ∨ π q = 1 ∨ π q = -1}
  /-- Maps to the surface are smooth where they are smooth in the manifold. -/
  lift : ∀ {E K Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
    {J : ModelWithCorners ℝ E K} [TopologicalSpace Z] [ChartedSpace K Z] {g : Z → X} {s : Set Z},
    ContMDiffOn J (𝓡 3) ∞ (ι ∘ g) s → ContMDiffOn J (𝓡 2) ∞ g s

/-- The closed surface of two opposite pages exists. -/
theorem exists_isDoublePage [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (h : IsSmoothTurn π T H) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X)
      (_ : IsManifold (𝓡 2) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (ι : X → M),
      IsDoublePage L π ι := by
  obtain ⟨X, i1, i2, i3, i4, i5, ι, -, -, h1, h2, h3, h4, -, -, -, -, -, h5⟩ :=
    FarFloer.Contact.exists_doubleSurface o h.angle h.angle_tube
  exact ⟨X, i1, i2, i3, i4, i5, ι, h1, h2, h3, h4, h5⟩

/-- The point of the page of angle `π` from which the turn of the pages comes to `x`. -/
def pageFoot [Nonempty X] (π : M → ℂ) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (ι : X → M) (x : M) : X :=
  invFun ι (H (-(-π x).arg) x)

namespace IsDoublePage

variable [Nonempty X] (hι : IsDoublePage L π ι) (h : IsSmoothTurn π T H)
include hι h

/-- The turn of the pages comes from the foot to the point. -/
theorem apply_pageFoot {x : M} (hx : x ∉ ⋃ i, range (L i)) :
    ι (pageFoot π H ι x) = H (-(-π x).arg) x ∧ H (-π x).arg (ι (pageFoot π H ι x)) = x := by
  have h1 : ι (pageFoot π H ι x) = H (-(-π x).arg) x :=
    invFun_eq (hι.range_eq.superset (.inr (.inr (h.turn_back hx).1)))
  exact ⟨h1, by rw [h1, ← h.add, add_neg_cancel, h.turn_zero]⟩

/-- The foot of a turned point of the page of angle `π`. -/
theorem pageFoot_turn {p : X} (hp : ι p ∈ openPage L π) {s : ℝ}
    (hs : s ∈ Ioc (-Real.pi) Real.pi) : pageFoot π H ι (H s (ι p)) = p := by
  rw [pageFoot, h.arg_neg_angle_turn hp hs, ← h.add, neg_add_cancel, h.turn_zero,
    leftInverse_invFun hι.isEmbedding.injective]

/-- The foot depends smoothly on the point off the binding and the page of angle `0`. -/
theorem contMDiffAt_pageFoot [T2Space M] {x : M} (hx : x ∉ ⋃ i, range (L i))
    (hπ : -π x ∈ Complex.slitPlane) :
    ContMDiffAt (𝓡 3) (𝓡 2) ∞ (pageFoot π H ι) x := by
  have hL : IsClosed (⋃ i, range (L i)) := L.isClosed_carrier
  have hc : ContinuousOn π (⋃ i, range (L i))ᶜ := fun y hy =>
    (h.angle y hy).1.continuousAt.continuousWithinAt
  have hO : IsOpen ((⋃ i, range (L i))ᶜ ∩ (fun y => -π y) ⁻¹' Complex.slitPlane) :=
    hc.neg.isOpen_inter_preimage hL.isOpen_compl Complex.isOpen_slitPlane
  refine (hι.lift (J := 𝓡 3) (g := pageFoot π H ι) (fun y hy => ?_)).contMDiffAt
    (hO.mem_nhds ⟨hx, hπ⟩)
  have hτ : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => -(-π y).arg) y :=
    ((((Manifold.contDiffAt_arg (n := ∞) hy.2).contMDiffAt).comp y (h.angle y hy.1).1.neg)).neg
  have hH : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => H (-(-π y).arg) y) y :=
    (h.contMDiff (-(-π y).arg, y)).comp (f := fun y => (-(-π y).arg, y)) y
      (hτ.prodMk contMDiffAt_id)
  refine (hH.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hL.isOpen_compl.mem_nhds hy.1] with z hz using (hι.apply_pageFoot h hz).1

end IsDoublePage

end FurtherProofs.ContactClass
