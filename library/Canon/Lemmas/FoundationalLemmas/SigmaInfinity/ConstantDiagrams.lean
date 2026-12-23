import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.Lemmas.InfinityCat.ColimitFamilyUnique
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Colimits of constant diagrams

Isomorphic objects give isomorphic constant diagrams, so colimit-preserving functors with
isomorphic values at an object take isomorphic values at every colimit of a constant diagram at
that object.

## Main results

* `FoundationalLemmas.SigmaInfinity.vertexIso_app_of_constant_diagram`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MapEdge (mapVertex)

namespace FoundationalLemmas.SigmaInfinity

/-- Isomorphic objects give isomorphic constant diagrams. -/
theorem nonempty_iso_mapVertex_const {C : SSet.{u}} [Quasicategory C] (K : SSet.{u}) {a b : C _⦋0⦌}
    (h : VertexIso C a b) :
    Nonempty (Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (SimplicialCategory.sHom K C)) (mapVertex (SSet.const a)) ≅
      Truncated.HomotopyCategory.mk (mapVertex (SSet.const b))) := by
  obtain ⟨i⟩ := h
  obtain ⟨e, g, l, ⟨sg⟩, ⟨sl⟩⟩ := InfinityCat.exists_isInvertibleEdge_of_iso i
  have hg := (constCls_comp (K := K) sg).trans (constCls_id K a)
  have hl := (constCls_comp (K := K) sl).trans (constCls_id K b)
  have hgl : constCls K l = constCls K g := by
    rw [← Category.comp_id (constCls K l), ← hg, ← Category.assoc, hl, Category.id_comp]
  exact ⟨⟨constCls K e, constCls K g, hg, hgl ▸ hl⟩⟩

/-- Two functors that preserve small colimits and have isomorphic values at an object have
isomorphic values at the colimit of every small constant diagram at that object. -/
theorem vertexIso_app_of_constant_diagram {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {F G : C ⟶ D} (hF : PreservesSmallColimits.{w} F) (hG : PreservesSmallColimits.{w} G)
    {K : SSet.{u}} (hK : ∀ n, Small.{w} (K.obj n)) {h : K ⊗ Δ[1] ⟶ C} {a x : C _⦋0⦌}
    (hh : InfinityCat.IsColimitCocone h x) (h₀ : ι₀ ≫ h = SSet.const a)
    (ha : VertexIso D (F.app _ a) (G.app _ a)) : VertexIso D (F.app _ x) (G.app _ x) := by
  have hF' := (preservesSmallColimits_iff F).1 hF K hK h x hh
  have hG' := (preservesSmallColimits_iff G).1 hG K hK h x hh
  obtain ⟨m⟩ := nonempty_iso_mapVertex_const K ha
  exact hF'.nonempty_iso_of_isIso hG'
    (by rw [← Category.assoc, h₀, const_comp]) (by rw [← Category.assoc, h₀, const_comp]) m

end FoundationalLemmas.SigmaInfinity
