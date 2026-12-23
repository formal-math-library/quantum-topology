import Canon.Lemmas.InfinityCat.MappingClassesPoint
import Canon.Lemmas.InfinityCat.RightFibrationSpheres

/-!
# Classes of maps into a mapping space at a vertex

The class of a map into a mapping space evaluates at each vertex to the class of an edge, in a
manner compatible with composition.  It is constant along edges, and on a simplex it is the
constant class of its first vertex.

## Main results

* `LanglandsTheory.homMk_comp_edge_of_constCls_comp`: evaluation at a vertex.
* `LanglandsTheory.cls_from_comp`: the class of a constant map.
* `LanglandsTheory.cls_eq_constCls_simplex`: maps from a simplex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat InfinityCat.MappingClass
open InfinityCat.MapEdge (mapVertex component)

namespace LanglandsTheory

variable {C K : SSet.{u}} {x y z : C _⦋0⦌}

/-- The edge of a map into a mapping space at a vertex is the component of its homotopy. -/
theorem edge_const_comp (g : K ⟶ C.mapSpace x y) (k : K _⦋0⦌) :
    (mapSpace.edge (SSet.const k ≫ g)).edge =
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ cylinder g) := by
  change SSet.yonedaEquiv (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
    mapSpace.arrows (SSet.const k ≫ g)) = _
  rw [mapSpace.arrows_comp, lift_whiskerLeft_assoc, comp_const]
  rfl

/-- The homotopy of a map that factors through a point is that of its edge. -/
theorem cylinder_from_comp (g : (Δ[0] : SSet.{u}) ⟶ C.mapSpace x y) :
    cylinder ((stdSimplex.isTerminalObj₀.from K) ≫ g) = constEdge K (mapSpace.edge g) := by
  change _ = snd K Δ[1] ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫ mapSpace.arrows g))
  rw [Equiv.symm_apply_apply, cylinder, mapSpace.arrows_comp, ← Category.assoc,
    ← Category.assoc]
  refine congrArg (· ≫ mapSpace.arrows g) (CartesianMonoidalCategory.hom_ext _ _ ?_
    (stdSimplex.isTerminalObj₀.hom_ext _ _))
  simp

/-- The class of a map that factors through a point is that of its edge. -/
theorem cls_from_comp (g : (Δ[0] : SSet.{u}) ⟶ C.mapSpace x y) :
    cls ((stdSimplex.isTerminalObj₀.from K) ≫ g) = constCls K (mapSpace.edge g) := by
  unfold cls constCls
  congr 1
  exact cylinder_from_comp g

variable [Quasicategory C]

/-- The edges at a vertex of maps whose classes differ by a constant class differ by its edge. -/
theorem homMk_comp_edge_of_constCls_comp (u : Edge x y) (g : K ⟶ C.mapSpace y z)
    (g' : K ⟶ C.mapSpace x z) (h : constCls K u ≫ cls g = cls g') (k : K _⦋0⦌) :
    HomotopyCategory.homMk u.toTruncated ≫
        HomotopyCategory.homMk (mapSpace.edge (SSet.const k ≫ g)).toTruncated =
      HomotopyCategory.homMk (mapSpace.edge (SSet.const k ≫ g')).toTruncated := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 h
  obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component
    (a₀ := ι₀_constEdge u) (a₁ := ι₁_constEdge u) (b₀ := ι₀_cylinder g) (b₁ := ι₁_cylinder g)
    (c₀ := ι₀_cylinder g') (c₁ := ι₁_cylinder g') h₂ h₀ h₁ k
  refine Truncated.HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (e₀₁ := u) (e₁₂ := mapSpace.edge (SSet.const k ≫ g))
      (e₀₂ := mapSpace.edge (SSet.const k ≫ g')) s.simplex ?_ (s.d₀.trans ?_)
      (s.d₁.trans ?_)).toTruncated
  · refine s.d₂.trans ?_
    change SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ constEdge K u) = _
    rw [constEdge, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  · exact (edge_const_comp g k).symm
  · exact (edge_const_comp g' k).symm

/-- A constant class evaluates to its edge. -/
theorem homMk_edge_eq_of_cls_eq_constCls {u : Edge x y} {g : K ⟶ C.mapSpace x y}
    (h : cls g = constCls K u) (k : K _⦋0⦌) :
    HomotopyCategory.homMk (mapSpace.edge (SSet.const k ≫ g)).toTruncated =
      HomotopyCategory.homMk u.toTruncated := by
  obtain ⟨v, hv⟩ := mapSpace.edge_bijective.2 u
  subst hv
  obtain ⟨H⟩ := nonempty_homotopy_precomp (SSet.const k)
    (nonempty_homotopy_of_cls_eq (h.trans (cls_from_comp v).symm)).some rfl
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) (stdSimplex.isTerminalObj₀.hom_ext
      (SSet.const k ≫ stdSimplex.isTerminalObj₀.from K) (𝟙 _)))).trans (Category.id_comp v))
  have := cls_eq_cls_of_homotopy H
  refine homMk_eq_of_constCls_eq ((cls_from_comp _).symm.trans (Eq.trans ?_ (cls_from_comp _)))
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _),
    Category.id_comp, Category.id_comp]
  exact this

/-- The edges of a map into a mapping space at the ends of an edge have one class. -/
theorem homMk_edge_eq_of_edge (g : K ⟶ C.mapSpace x y) {k k' : K _⦋0⦌} (e : SSet.Edge k k') :
    HomotopyCategory.homMk (mapSpace.edge (SSet.const k ≫ g)).toTruncated =
      HomotopyCategory.homMk (mapSpace.edge (SSet.const k' ≫ g)).toTruncated := by
  let H : SSet.Homotopy (SSet.const k ≫ g : (Δ[0] : SSet.{u}) ⟶ _) (SSet.const k' ≫ g) :=
    { h := constEdge Δ[0] e ≫ g
      h₀ := by rw [← Category.assoc, ι₀_constEdge]; rfl
      h₁ := by rw [← Category.assoc, ι₁_constEdge]; rfl
      rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }
  refine homMk_eq_of_constCls_eq ((cls_from_comp _).symm.trans (Eq.trans ?_ (cls_from_comp _)))
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _),
    Category.id_comp, Category.id_comp]
  exact cls_eq_cls_of_homotopy H

/-- A map from a simplex into a mapping space has the class of its first vertex. -/
theorem cls_eq_constCls_simplex {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C.mapSpace x y) :
    cls σ = constCls Δ[n]
      (mapSpace.edge (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ σ)) := by
  let H : SSet.Homotopy (stdSimplex.isTerminalObj₀.from Δ[n] ≫
      SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ σ) σ :=
    { h := contractToFirst n ≫ σ
      h₀ := by
        rw [← Category.assoc, ι₀_contractToFirst]
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ)
          (comp_const (stdSimplex.isTerminalObj₀.from Δ[n]) _))).symm
      h₁ := by
        rw [← Category.assoc, ι₁_contractToFirst, Category.id_comp]
        rfl
      rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }
  exact (cls_eq_cls_of_homotopy H).symm.trans (cls_from_comp _)

end LanglandsTheory
