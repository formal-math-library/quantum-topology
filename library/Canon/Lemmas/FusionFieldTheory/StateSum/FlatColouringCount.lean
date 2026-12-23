/-
Flat colourings of a triangulated space count its principal bundles.
-/
import Canon.FiniteGauge.PartitionFunction
import Canon.Lemmas.FiniteGauge.Colouring
import Canon.Lemmas.FiniteGauge.Evaluation
import Canon.Lemmas.FiniteGauge.PartitionFunction

/-!
# The number of flat colourings of a triangulation

For a finite group `G` the flat colourings of the edges of a triangulated space by `G` are the
principal `G`-bundles with a point chosen over every vertex, so there are `|G| ^ v` times as many as
the groupoid cardinality of the bundles, for `v` vertices; no connectedness is needed.

* `FusionFieldTheory.partitionFunction_eq_card_flatColouring_div`
* `FusionFieldTheory.card_flatColouring_mul_card`: the connected case, through the fundamental
  group.
-/

open CategoryTheory

universe u

namespace FusionFieldTheory

variable {G : Type} [Group G] [Finite G]

/-- The flat colourings of a triangulated space count its principal bundles: there are `|G| ^ v`
times as many as the groupoid cardinality of the bundles. -/
theorem partitionFunction_eq_card_flatColouring_div {X : Type u} [TopologicalSpace X]
    (T : TriangulationB X) :
    (FiniteGauge.partitionFunction G X : ℚ) =
      (Nat.card (T.FlatColouring G) : ℚ) / (Nat.card G : ℚ) ^ T.numVertices := by
  have := Fintype.ofFinite (T.FlatColouring G)
  unfold FiniteGauge.partitionFunction
  rw [FiniteGauge.finsum_isoClass_eq_finsum_framed_div
    (fun i => T.toHomeomorph (T.complex.vertex i)) T.exists_joined_vertex ℚ
    (fun P t => P.colouring T t)
    (fun f t t' h => FiniteGauge.PrincipalBundleB.colouring_eq_of_hom T f t t' h)
    (FiniteGauge.PrincipalBundleB.exists_colouring_eq T)
    (fun P Q t t' h => P.exists_hom_of_colouring_eq T Q t t' h) _
    (fun _ : T.FlatColouring G => (1 : ℚ)) (fun P _ => rfl)]
  rw [finsum_eq_sum_of_fintype, Nat.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, Nat.card_eq_fintype_card (α := T.FlatColouring G)]

/-- For a path-connected space: `#colourings * |G| = |G| ^ v * #Hom(π₁(X, x), G)`. -/
theorem card_flatColouring_mul_card {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X) (T : TriangulationB X)
    (x : X) :
    Nat.card (T.FlatColouring G) * Nat.card G =
      Nat.card G ^ T.numVertices * Nat.card (FundamentalGroup X x →* G) := by
  have h := partitionFunction_eq_card_flatColouring_div (G := G) T
  rw [FiniteGauge.partitionFunction_eq_card_div_card hX x] at h
  have hG : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  field_simp at h
  rw [mul_comm, mul_comm (Nat.card G ^ T.numVertices)]
  exact_mod_cast h.symm

end FusionFieldTheory
