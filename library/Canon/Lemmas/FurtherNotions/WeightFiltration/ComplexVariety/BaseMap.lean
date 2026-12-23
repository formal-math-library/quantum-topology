import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Compact
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Basic

/-!
# Hypercoverings of a compact variety

The levels of a compactified hypercovering of a compact variety map to the variety itself, and so
does the realisation of its first levels.

## Main definitions

* `FurtherNotions.CompactifiedHypercovering.baseMap`: the maps of the levels to the compact variety.
* `FurtherNotions.CompactifiedHypercovering.realisationMap`: the map of the realisation of the first
  levels.
-/

open Module Module.Grassmannian Topology

noncomputable section

namespace FurtherNotions.CompactifiedHypercovering

open WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] [CompactSpace M] {X : ComplexVariety M} {r r' : ℕ}
  (H : CompactifiedHypercovering X r)

/-- The map of a level to the compact variety. -/
def baseMap (p : Fin (r + 1)) : C((H.levels.obj p).points, M) where
  toFun x := (OnePoint.ne_infty_iff_exists.1 (H.toBase_ne_infty p x)).choose
  continuous_toFun := OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2 <|
    (H.continuous_toBase p).congr fun x =>
      (OnePoint.ne_infty_iff_exists.1 (H.toBase_ne_infty p x)).choose_spec.symm

@[simp]
theorem coe_baseMap (p : Fin (r + 1)) (x : (H.levels.obj p).points) :
    (H.baseMap p x : OnePoint M) = H.toBase p x :=
  (OnePoint.ne_infty_iff_exists.1 (H.toBase_ne_infty p x)).choose_spec

/-- The maps to the variety commute with the faces. -/
theorem baseMap_face (p : ℕ) (hp : p + 1 < r + 1) (i : Fin (p + 2))
    (x : (H.levels.obj ⟨p + 1, hp⟩).points) :
    H.baseMap ⟨p, Nat.lt_of_succ_lt hp⟩ (H.levels.face p hp i x) = H.baseMap ⟨p + 1, hp⟩ x :=
  OnePoint.coe_injective (by simpa using H.toBase_face p hp i x)

/-- The map of the realisation of the first levels to the compact variety. -/
def realisationMap (h : r' ≤ r + 1) : C((firstLevels H.levels h).Realisation, M) where
  toFun := Quot.lift (fun u => H.baseMap ⟨u.1.1, u.1.2.trans_le h⟩ u.2.1) fun u v huv => by
    obtain ⟨p, hp, i, x, t, rfl, rfl⟩ := huv
    exact (H.baseMap_face p (hp.trans_le h) i x).symm
  continuous_toFun := continuous_quot_lift _
    (continuous_sigma fun p => (H.baseMap ⟨p.1, p.2.trans_le h⟩).continuous.comp continuous_fst)

end FurtherNotions.CompactifiedHypercovering
