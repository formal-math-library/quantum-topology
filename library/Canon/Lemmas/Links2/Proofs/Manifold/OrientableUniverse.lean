/-
Orientable topological manifolds in any universe.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Mathlib.Topology.Instances.Shrink

/-!
# Orientable topological manifolds in any universe

A manifold is second countable, so that it is homeomorphic to a space in `Type`.  An orientation in
local homology passes along a homeomorphism between spaces of different universes.  Hence the two
notions of an orientable manifold, by an atlas of local degree one and by local homology, agree for
spaces in every universe.

## Main results

* `Published2.Links.Manifold.nonempty_orientation_of_homeomorph`
* `Published2.Links.Manifold.isOrientableManifold_iff_orientation`
-/

open AlgebraicTopology Set TopManifold Topology TopologicalSpace

universe u v

namespace Published2.Links.Manifold

/-- A second countable `T₀` space has as many points as some type in the lowest universe. -/
theorem small_of_secondCountableTopology (M : Type u) [TopologicalSpace M] [T0Space M]
    [SecondCountableTopology M] : Small.{v} M := by
  have hb := isBasis_countableBasis M
  have := (countable_countableBasis M).to_subtype
  exact small_of_injective (f := fun x : M => {s : countableBasis M | x ∈ s.1}) fun x y h =>
    hb.eq_iff.2 fun s hs => Set.ext_iff.1 h ⟨s, hs⟩

variable {n : ℕ} [NeZero n]

/-- An orientation passes along a homeomorphism, whatever the universes. -/
theorem nonempty_orientation_of_homeomorph {X : Type u} [TopologicalSpace X] [T2Space X]
    {Y : Type v} [TopologicalSpace Y] (h : X ≃ₜ Y) (o : Orientation n X) :
    Nonempty (Orientation n Y) := by
  obtain ⟨μ, -⟩ := ROrientation.exists_of_isLocallyConsistent (fun x => (o.toFun x).val)
    (fun x => (o.toFun x).span_eq_top) fun x => by
      obtain ⟨e, hx, het, r, hr, μB, -, hμB⟩ := o.locally_consistent x
      exact ⟨e.symm '' Metric.ball (e x) r,
        e.isOpen_image_symm_of_subset_target Metric.isOpen_ball (het ▸ subset_univ _),
        ⟨e x, Metric.mem_ball_self hr, e.left_inv hx⟩, μB, hμB⟩
  let k : manifoldInterior n X ≃ₜ manifoldInterior n Y := h.subtype fun x =>
    forall_congr' fun _ => not_congr (mem_boundary_iff_of_isOpenEmbedding h.isOpenEmbedding x).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  obtain ⟨ν⟩ := ROrientation.nonempty_of_homeomorph k μ
  have := k.t2Space
  refine ⟨⟨ν.toFun, fun y => ?_⟩⟩
  obtain ⟨e, hx, het, -⟩ := o.locally_consistent (k.symm y)
  let c := k.symm.toOpenPartialHomeomorph.trans e
  let c' := c.transHomeomorph Homeomorph.ulift.{v}.symm
  have hy : y ∈ c.source := ⟨mem_univ _, hx⟩
  have hc : c.target = univ := by simp [c, het]
  obtain ⟨r, hr, hB⟩ := homologyAlong.exists_ball_of_isLocallyConsistent ℤ ν.isLocallyConsistent
    (fun y => (ν.toFun y).span_eq_top) c' hy
  have hball : c'.symm '' Metric.ball (c' y) r = c.symm '' Metric.ball (c y) r :=
    (image_comp c.symm ULift.down _).trans <| congrArg _ <|
      Set.ext fun v => ⟨fun ⟨_, hw, h⟩ => h ▸ hw, fun hv => ⟨⟨v⟩, hv, rfl⟩⟩
  rw [hball] at hB
  exact ⟨c, hy, hc, r, hr, hB⟩

/-- Orientability in the sense of the proofs passes along a homeomorphism, whatever the
universes. -/
theorem isOrientableManifold_of_homeomorph {X : Type u} [TopologicalSpace X] {Y : Type v}
    [TopologicalSpace Y] (h : X ≃ₜ Y) (hX : Canon.IsOrientableManifold n X) :
    Canon.IsOrientableManifold n Y :=
  Canon.isOrientableManifold_of_partialHomeomorph (hX.1.of_isOpenEmbedding h.symm.isOpenEmbedding)
    hX h.symm.toOpenPartialHomeomorph (subset_univ _)

/-- From dimension two on, a space in any universe is an orientable manifold in the sense of the
proofs exactly when it is a topological manifold, with or without boundary, that has an official
orientation in local homology. -/
theorem isOrientableManifold_iff_orientation (hn : 2 ≤ n) {M : Type u} [TopologicalSpace M] :
    Canon.IsOrientableManifold n M ↔ IsTopologicalManifold n M ∧ Nonempty (Orientation n M) := by
  have key : ∀ [T2Space M] [SecondCountableTopology M], Canon.IsOrientableManifold n M ↔
      IsTopologicalManifold n M ∧ Nonempty (Orientation n M) := by
    intro _ _
    have := small_of_secondCountableTopology.{u, 0} M
    let e := Shrink.homeomorph.{0} M
    have := e.t2Space
    refine ⟨fun h => ?_, fun ⟨hM, ⟨o⟩⟩ => ?_⟩
    · obtain ⟨hN, ⟨o⟩⟩ := (Export.isOrientableManifold_iff_orientation hn).1
        (isOrientableManifold_of_homeomorph e h)
      exact ⟨hN.of_homeomorph e.symm, nonempty_orientation_of_homeomorph e.symm o⟩
    · exact isOrientableManifold_of_homeomorph e.symm
        ((Export.isOrientableManifold_iff_orientation hn).2
          ⟨hM.of_homeomorph e, nonempty_orientation_of_homeomorph e o⟩)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.1.t2Space
    have := h.1.secondCountable
    exact key.1 h
  · have := h.1.t2Space
    have := h.1.secondCountableTopology
    exact key.2 h

end Published2.Links.Manifold
