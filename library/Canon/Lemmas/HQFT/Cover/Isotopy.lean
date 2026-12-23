import Canon.Lemmas.HQFT.Cover.Lifts
import Mathlib.Topology.Covering.Basic

/-!
# Lifts through a covering map: isotopic X-homeomorphisms

A lift of the characteristic map of an X-manifold through a covering map is determined by its
values at the base points: every component of the manifold contains a base point, and two lifts
through a covering map that agree at one point of a connected set agree on the whole set.

Along an isotopy of X-homeomorphisms `M → N` the image of a base point of `M` is at every time a
base point of `N`, and it stays in one component of `N`, which contains only one base point; so
it does not move. Hence isotopic X-homeomorphisms agree on the base points, and they transport
the lifts through a covering map in the same way.

## Main results

* `HQFT.Model.Lifts.eq_of_basepoints`: lifts that agree at the base points are equal.
* `HQFT.Model.liftsCongr_eq_of_isotopic`, `HQFT.Model.coverAct_eq_of_isotopic`: isotopic
  X-homeomorphisms give the same bijection of lifts and the same isomorphism of the free modules
  on lifts.
-/

noncomputable section

namespace HQFT.Model

universe v w

variable {E : Type} [TopologicalSpace E] {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}
  {p : C(E, X)}

/-- Two lifts of the characteristic map of an X-manifold through a covering map that agree at the
base points are equal: every component of the manifold contains a base point. -/
theorem Lifts.eq_of_basepoints (hp : IsCoveringMap p) {M : XManifold.{0} X x n}
    {G G' : Lifts p M.charMap} (h : ∀ b ∈ M.basepoints, G.1 b = G'.1 b) : G = G' := by
  refine Lifts.ext fun z => ?_
  obtain ⟨b, ⟨hb, hbz⟩, -⟩ := M.existsUnique_basepoint z
  have key : (connectedComponent z).EqOn G.1 G'.1 :=
    hp.eqOn_of_comp_eqOn isPreconnected_connectedComponent G.1.continuous.continuousOn
      G'.1.continuous.continuousOn (fun m _ => (G.2 m).trans (G'.2 m).symm) hbz (h b hb)
  exact key mem_connectedComponent

/-- Isotopic X-homeomorphisms agree on the base points: along the isotopy the image of a base
point is a base point in one component of the target, and a component has only one. -/
theorem apply_basepoint_eq_of_isotopic {M N : XManifold.{0} X x n}
    (f g : M.XHomeomorph N) (h : f.Isotopic g) {b : M.M} (hb : b ∈ M.basepoints) :
    f.toDiffeomorph b = g.toDiffeomorph b := by
  obtain ⟨F, hcontF, hF₀, hF₁, hF⟩ := h
  have hcont : Continuous fun t : unitInterval => F (b, t) :=
    hcontF.comp (continuous_const.prodMk continuous_id)
  have hmem : ∀ t, F (b, t) ∈ N.basepoints := fun t => by
    obtain ⟨k, hk⟩ := hF t
    rw [← hk b, ← k.image_basepoints]
    exact Set.mem_image_of_mem _ hb
  have hcomp : ∀ t, F (b, t) ∈ connectedComponent (F (b, 0)) := fun t =>
    (isPreconnected_range hcont).subset_connectedComponent ⟨0, rfl⟩ ⟨t, rfl⟩
  obtain ⟨c, -, hc⟩ := N.existsUnique_basepoint (F (b, 0))
  have h0 : F (b, 0) = c := hc _ ⟨hmem 0, mem_connectedComponent⟩
  have h1 : F (b, 1) = c := hc _ ⟨hmem 1, hcomp 1⟩
  rw [← hF₀ b, ← hF₁ b, h0, h1]

/-- Isotopic X-homeomorphisms transport the lifts through a covering map in the same way. -/
theorem liftsCongr_eq_of_isotopic (hp : IsCoveringMap p) {M N : XManifold.{0} X x n}
    (f g : M.XHomeomorph N) (h : f.Isotopic g) : liftsCongr p f = liftsCongr p g := by
  refine Equiv.ext fun G => Lifts.eq_of_basepoints hp fun b hb => ?_
  rw [← f.image_basepoints] at hb
  obtain ⟨b', hb', rfl⟩ := hb
  rw [liftsCongr_apply, apply_basepoint_eq_of_isotopic f g h hb', liftsCongr_apply]

/-- Isotopic X-homeomorphisms give the same isomorphism of the free modules on lifts through a
covering map. -/
theorem coverAct_eq_of_isotopic (hp : IsCoveringMap p) (K : Type w) [CommRing K]
    {M N : XManifold.{0} X x n} (f g : M.XHomeomorph N) (h : f.Isotopic g) :
    coverAct p K f = coverAct p K g := by
  unfold coverAct
  rw [liftsCongr_eq_of_isotopic hp f g h]

end HQFT.Model
