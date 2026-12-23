import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy

/-!
# Cocontinuous functors as edges

The edges of the infinity-category of infinity-categories that are functors preserving small
colimits, between infinity-categories of a given class, are closed under composition and homotopy.

## Main definitions and results

* `InfinityCat.BarRealization.cocontinuousEdges`: these edges.
* `InfinityCat.BarRealization.cocontinuousEdges_comp`: they are closed under composition.
* `InfinityCat.BarRealization.cocontinuousEdges_of_constant`: and under homotopy.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.BarRealization

/-- Every triangle is a triangle of edges. -/
theorem exists_compStruct_simplex {X : SSet.{u}} (t : X _⦋2⦌) :
    ∃ (x y z : X _⦋0⦌) (a : Edge x y) (b : Edge y z) (c : Edge x z) (s : Edge.CompStruct a b c),
      s.simplex = t :=
  ⟨_, _, _, Edge.mk (X.δ 2 t) rfl rfl,
    Edge.mk (X.δ 0 t) (SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) t).symm rfl,
    Edge.mk (X.δ 1 t) (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl t).symm
      (SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl t), Edge.CompStruct.mk t rfl rfl rfl, rfl⟩

/-- The functors that preserve small colimits, between infinity-categories of a given class. -/
def cocontinuousEdges (Q : SSet.{u} → Prop) : Set (CatInfty.{u} _⦋1⦌) :=
  {e | Q (CatInfty.obj (CatInfty.{u}.δ 1 e)).obj ∧ Q (CatInfty.obj (CatInfty.{u}.δ 0 e)).obj ∧
    SSet.PreservesSmallColimits.{w} (CatInfty.mapOf e).hom}

variable {Q : SSet.{u} → Prop}

theorem edge_mem_cocontinuousEdges {x y : CatInfty.{u} _⦋0⦌} (e : Edge x y) :
    e.edge ∈ cocontinuousEdges.{w} Q ↔ Q (CatInfty.obj x).obj ∧ Q (CatInfty.obj y).obj ∧
      SSet.PreservesSmallColimits.{w} (CatInfty.functor e).hom := by
  obtain ⟨e, rfl, rfl⟩ := e
  have h : (CatInfty.functor (Edge.mk e rfl rfl)).hom = (CatInfty.mapOf e).hom :=
    congrArg InducedCategory.Hom.hom ((Category.id_comp _).trans (Category.comp_id _))
  exact and_congr_right fun _ => and_congr_right fun _ =>
    iff_of_eq (congrArg SSet.PreservesSmallColimits.{w} h.symm)

/-- The objects of the subcategory of cocontinuous functors are the infinity-categories of the given
class. -/
theorem mem_edgeSubcomplex_cocontinuousEdges_iff {x : CatInfty.{u} _⦋0⦌} :
    x ∈ (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q)).obj (op ⦋0⦌) ↔
      Q (CatInfty.obj x).obj := by
  have h : (Edge.id x).edge ∈ cocontinuousEdges.{w} Q ↔ Q (CatInfty.obj x).obj :=
    (edge_mem_cocontinuousEdges (Edge.id x)).trans ⟨fun h => h.1, fun h => ⟨h, h,
      (CatTransfer.functor_edgeId _).symm ▸ PresentableObj.preservesSmallColimits_id _⟩⟩
  rw [← h]
  refine ⟨fun hx => edge_mem_of_mem_edgeSubcomplex
    ((edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q)).map (SimplexCategory.σ 0).op hx),
    fun hx e => ?_⟩
  exact Set.mem_of_eq_of_mem (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => CatInfty.{u}.map φ.op x)
    (SimplexCategory.isTerminalZero.hom_ext _ _)) hx

/-- Cocontinuous functors compose. -/
theorem cocontinuousEdges_comp (t : CatInfty.{u} _⦋2⦌)
    (h₂ : CatInfty.{u}.δ 2 t ∈ cocontinuousEdges.{w} Q)
    (h₀ : CatInfty.{u}.δ 0 t ∈ cocontinuousEdges.{w} Q) :
    CatInfty.{u}.δ 1 t ∈ cocontinuousEdges.{w} Q := by
  obtain ⟨x, y, z, a, b, c, s, rfl⟩ := exists_compStruct_simplex t
  rw [s.d₂, edge_mem_cocontinuousEdges] at h₂
  rw [s.d₀, edge_mem_cocontinuousEdges] at h₀
  rw [s.d₁, edge_mem_cocontinuousEdges]
  have : Quasicategory (CatInfty.obj z).obj := (CatInfty.obj z).property
  exact ⟨h₂.1, h₀.2.1, (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
    (CatTransfer.areNaturallyEquivalent_functor_compStruct s)).2
      (PresentableObj.preservesSmallColimits_comp h₂.2.2 h₀.2.2)⟩

/-- The second side of a triangle with constant first side is cocontinuous if the long side is. -/
theorem cocontinuousEdges_of_constant (t : CatInfty.{u} _⦋2⦌) (x : CatInfty.{u} _⦋0⦌)
    (h₂ : CatInfty.{u}.δ 2 t = CatInfty.{u}.σ 0 x)
    (h₁ : CatInfty.{u}.δ 1 t ∈ cocontinuousEdges.{w} Q) :
    CatInfty.{u}.δ 0 t ∈ cocontinuousEdges.{w} Q := by
  obtain ⟨x', y, z, a, b, c, s, rfl⟩ := exists_compStruct_simplex t
  rw [s.d₂] at h₂
  rw [s.d₁, edge_mem_cocontinuousEdges] at h₁
  obtain rfl : x' = x :=
    a.src_eq.symm.trans ((congrArg (CatInfty.{u}.δ 1) h₂).trans (Edge.id x).src_eq)
  obtain rfl : x' = y :=
    ((congrArg (CatInfty.{u}.δ 0) h₂).trans (Edge.id x').tgt_eq).symm.trans a.tgt_eq
  obtain rfl : a = Edge.id x' := Edge.ext h₂
  rw [s.d₀, edge_mem_cocontinuousEdges]
  have : Quasicategory (CatInfty.obj z).obj := (CatInfty.obj z).property
  have e := CatTransfer.areNaturallyEquivalent_functor_compStruct s
  rw [CatTransfer.functor_edgeId, Category.id_comp] at e
  exact ⟨h₁.1, h₁.2.1,
    (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent e).1 h₁.2.2⟩

end InfinityCat.BarRealization
