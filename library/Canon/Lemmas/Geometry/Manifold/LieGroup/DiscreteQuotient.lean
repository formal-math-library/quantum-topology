/-
The quotient of a Lie group by a discrete normal subgroup.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphFibres
import Canon.Lemmas.Manifold.QuotientManifold
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.Covering.Quotient

/-!
# The quotient of a Lie group by a discrete normal subgroup

It is a Lie group with the same model, and the projection is a local diffeomorphism.

## Main definitions

* `LieGroup.DiscreteQuotient`: the quotient, with its charts; `LieGroup.DiscreteQuotient.mk`: the
  projection.

## Main results

* `LieGroup.DiscreteQuotient.isLocalDiffeomorph_mk`: the projection is a local diffeomorphism.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup

/-- The quotient of a group by a normal subgroup, as a type with its own charts. -/
def DiscreteQuotient {G : Type*} [Group G] (N : Subgroup G) : Type _ := G ⧸ N

namespace DiscreteQuotient

section Group

variable {G : Type*} [Group G] (N : Subgroup G)

instance [TopologicalSpace G] : TopologicalSpace (DiscreteQuotient N) :=
  inferInstanceAs (TopologicalSpace (G ⧸ N))

variable [N.Normal]

instance : Group (DiscreteQuotient N) := inferInstanceAs (Group (G ⧸ N))

instance [TopologicalSpace G] [IsTopologicalGroup G] : IsTopologicalGroup (DiscreteQuotient N) :=
  inferInstanceAs (IsTopologicalGroup (G ⧸ N))

/-- The projection. -/
def mk : G →* DiscreteQuotient N := QuotientGroup.mk' N

/-- Two elements have the same class when they differ by an element of the subgroup. -/
theorem mk_eq_mk_iff {a b : G} : mk N a = mk N b ↔ a⁻¹ * b ∈ N := QuotientGroup.eq

/-- The projection is surjective. -/
theorem mk_surjective : Function.Surjective (mk N) := QuotientGroup.mk'_surjective N

/-- Two elements of one class are exchanged by a translation. -/
theorem exists_deck {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace G] [ChartedSpace H G]
    [LieGroup I ∞ G] (a b : G) (h : mk N a = mk N b) :
    ∃ φ : G → G, ContMDiffAt I I ∞ φ a ∧ φ a = b ∧ ∀ᶠ z in 𝓝 a, mk N (φ z) = mk N z :=
  ⟨(· * (a⁻¹ * b)), (contMDiff_mul_right (I := I) (a := a⁻¹ * b)) a, by simp,
    Eventually.of_forall fun z => by
      have h1 : mk N (a⁻¹ * b) = 1 :=
        (QuotientGroup.eq_one_iff (N := N) (a⁻¹ * b)).2 ((mk_eq_mk_iff N).1 h)
      rw [map_mul, h1, mul_one]⟩

end Group

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (N : Subgroup G) [N.Normal] [IsTopologicalGroup G] [DiscreteTopology N]

/-- The projection is a local homeomorphism. -/
theorem isLocalHomeomorph_mk : IsLocalHomeomorph (mk N) :=
  (N.isQuotientCoveringMap ⟨‹_›⟩).isCoveringMap.isLocalHomeomorph

instance : ChartedSpace H (DiscreteQuotient N) :=
  (isLocalHomeomorph_mk N).chartedSpaceOfRightInverse (g := Quotient.out) Quotient.out_eq

variable [LieGroup I ∞ G]

/-- The quotient is a manifold. -/
theorem isManifold : IsManifold I ∞ (DiscreteQuotient N) :=
  (isLocalHomeomorph_mk N).isManifold_chartedSpaceOfRightInverse Quotient.out_eq (exists_deck N I)

/-- The projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph_mk : IsLocalDiffeomorph I I ∞ (mk N) :=
  (isLocalHomeomorph_mk N).isLocalDiffeomorph_of_chartedSpaceOfRightInverse Quotient.out_eq rfl
    (exists_deck N I)

/-- The quotient is a Lie group. -/
instance : LieGroup I ∞ (DiscreteQuotient N) where
  toIsManifold := isManifold I N
  contMDiff_mul :=
    have hd := isLocalDiffeomorph_mk I N
    (hd.prodMap hd).contMDiff_of_comp ((mk_surjective N).prodMap (mk_surjective N))
      (hd.contMDiff.comp (contMDiff_mul I ∞))
  contMDiff_inv :=
    have hd := isLocalDiffeomorph_mk I N
    hd.contMDiff_of_comp (mk_surjective N) (hd.contMDiff.comp (_root_.contMDiff_inv I ∞))

end DiscreteQuotient

end LieGroup
