import Canon.ClassicalLanglands.GraphNeighbourhood
import Canon.Lemmas.ClassicalLanglands.DiscSubtuple
import Canon.Lemmas.ClassicalLanglands.GraphsIdeal

/-!
# Incidences and the formal neighbourhood of the graphs

A point lies in the graphs of a tuple exactly when its graph lies in their union in `X × S`.  Over
a reduced test scheme this says that the graph factors through the closed subscheme of the
graphs, that is through the formal neighbourhood of their union: an incidence with values in a
reduced ring is a point of the formal disc around the tuple.

## Main results

* `LanglandsTheory.GraphUnion.liesInGraphs_iff_range_subset`: the union of the graphs.
* `LanglandsTheory.GraphUnion.liesInGraphs_iff_graphsIdeal_le_ker`,
  `liesInGraphs_iff_exists_pow_le_ker`: reduced test schemes.
-/

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands
open Scheme (IdealSheafData)

noncomputable section

namespace LanglandsTheory.GraphUnion

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v}

/-- A point lies in the graphs of a tuple exactly when its graph lies in their union. -/
theorem liesInGraphs_iff_range_subset (x : ι → (S ⟶ X)) (z : S ⟶ X) :
    LiesInGraphs (fun i => (x i).left) (𝟙 S.left) z.left ↔
      Set.range (pullback.lift z.left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom) ⊆
        ⋃ i, Set.range (pullback.lift (x i).left (𝟙 S.left) (by simp) :
          S.left ⟶ pullback X.hom S.hom) := by
  set γ : S.left ⟶ pullback X.hom S.hom := pullback.lift z.left (𝟙 S.left) (by simp)
  refine ⟨fun h => ?_, fun h t => ?_⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨i, hi⟩ := h t
    refine Set.mem_iUnion.2 ⟨i, t, ?_⟩
    simp only [Category.id_comp] at hi
    set δ : S.left ⟶ pullback X.hom S.hom := pullback.lift (x i).left (𝟙 S.left) (by simp)
    have key : S.left.fromSpecResidueField t ≫ δ = S.left.fromSpecResidueField t ≫ γ :=
      pullback.hom_ext (by simpa [γ, δ, pullback.lift_fst] using hi.symm)
        (by simp [γ, δ, pullback.lift_snd])
    obtain ⟨p⟩ : Nonempty (Spec (S.left.residueField t)) := inferInstance
    have h' := congrArg (fun φ => φ p) key
    have hp : S.left.fromSpecResidueField t p = t := by simp
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hp] at h'
    exact h'
  · obtain ⟨i, t', ht'⟩ := Set.mem_iUnion.1 (h ⟨t, rfl⟩)
    set δ : S.left ⟶ pullback X.hom S.hom := pullback.lift (x i).left (𝟙 S.left) (by simp)
    obtain rfl : t' = t := by
      have := congrArg (fun p => pullback.snd X.hom S.hom p) ht'
      simpa [γ, δ, ← Scheme.Hom.comp_apply, pullback.lift_snd] using this
    refine ⟨i, ?_⟩
    have key : S.left.fromSpecResidueField t' ≫ δ = S.left.fromSpecResidueField t' ≫ γ :=
      fromSpecResidueField_comp_eq_of_sections (π := pullback.snd X.hom S.hom)
        (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) ht'
    simpa [γ, δ, pullback.lift_fst] using (congrArg (· ≫ pullback.fst X.hom S.hom) key).symm

variable [Fintype ι] [IsSeparated X.hom] [IsReduced S.left]

/-- Over a reduced test scheme a point lies in the graphs exactly when its graph factors through
the closed subscheme that the graphs cut out. -/
theorem liesInGraphs_iff_graphsIdeal_le_ker (x : ι → (S ⟶ X)) (z : S ⟶ X) :
    LiesInGraphs (fun i => (x i).left) (𝟙 S.left) z.left ↔
      graphsIdeal x ≤
        (pullback.lift z.left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom).ker := by
  rw [liesInGraphs_iff_range_subset, ← support_graphsIdeal, ← IdealSheafData.map_bot,
    IdealSheafData.le_map_iff_comap_le, le_bot_iff, ← IdealSheafData.support_eq_top_iff,
    IdealSheafData.support_comap]
  refine ⟨fun h => TopologicalSpace.Closeds.ext ?_, fun h => ?_⟩
  · exact Set.eq_univ_of_forall fun t => h ⟨t, rfl⟩
  · rintro _ ⟨t, rfl⟩
    exact (congrArg SetLike.coe h).ge (Set.mem_univ t)

/-- Over a reduced test scheme a point lies in the graphs exactly when its graph factors through
one of their infinitesimal neighbourhoods, that is through the formal completion. -/
theorem liesInGraphs_iff_exists_pow_le_ker (x : ι → (S ⟶ X)) (z : S ⟶ X) :
    LiesInGraphs (fun i => (x i).left) (𝟙 S.left) z.left ↔
      ∃ n : ℕ, graphsIdeal x ^ (n + 1) ≤
        (pullback.lift z.left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom).ker := by
  rw [liesInGraphs_iff_graphsIdeal_le_ker]
  refine ⟨fun h => ⟨0, by rwa [zero_add, pow_one]⟩, fun ⟨n, h⟩ => ?_⟩
  rw [← IdealSheafData.map_bot, IdealSheafData.le_map_iff_comap_le, le_bot_iff,
    ← IdealSheafData.support_eq_top_iff, IdealSheafData.support_comap] at h ⊢
  rwa [IdealSheafData.support_pow_succ] at h

end LanglandsTheory.GraphUnion
