import Canon.Lemmas.InfinityCat.MappingClasses
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.TerminalObject

/-!
# Morphisms of the homotopy category from mapping spaces

The classes of maps from the point into a mapping space are the morphisms of the homotopy
category.  So where a functor induces a homotopy equivalence of mapping spaces it is bijective on
the morphisms of homotopy categories.

## Main results

* `InfinityCat.MappingClass.bijective_map_of_isHomotopyEquivalence`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SimplicialCategory
open SSet.Truncated (mapHomotopyCategory)
open InfinityCat.MapEdge (mapVertex component)

namespace InfinityCat.MappingClass

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {x y : C _⦋0⦌}

/-- An edge whose constant homotopy over the point has the class of another has that class. -/
theorem homMk_eq_of_constCls_eq {u v : Edge x y}
    (h : constCls (Δ[0] : SSet.{u}) u = constCls Δ[0] v) :
    Truncated.HomotopyCategory.homMk u.toTruncated =
      Truncated.HomotopyCategory.homMk v.toTruncated := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff (constEdge _ u) (constEdge _ (Edge.id y))
    (constEdge _ v) (ι₀_constEdge u) (ι₁_constEdge u) (ι₀_constEdge _) (ι₁_constEdge _)
    (ι₀_constEdge v) (ι₁_constEdge v)).1
    ((congrArg (constCls Δ[0] u ≫ ·) (constCls_id _ y)).trans ((Category.comp_id _).trans h))
  let k : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component
    (a₀ := ι₀_constEdge u) (a₁ := ι₁_constEdge u) (b₀ := ι₀_constEdge _) (b₁ := ι₁_constEdge _)
    (c₀ := ι₀_constEdge v) (c₁ := ι₁_constEdge v) h₂ h₀ h₁ k
  let s' : Edge.CompStruct u (Edge.id y) v := Edge.CompStruct.mk s.simplex
    (s.d₂.trans (component_constEdge_edge u k)) (s.d₀.trans (component_constEdge_edge _ k))
    (s.d₁.trans (component_constEdge_edge v k))
  exact ((congrArg (Truncated.HomotopyCategory.homMk u.toTruncated ≫ ·)
    (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm.trans
    ((TwoCells.nonempty_compStruct_iff u (Edge.id y) v).1 ⟨s'⟩)

omit [Quasicategory C] [Quasicategory D] in
/-- The image under composition with a functor of the class of an edge. -/
theorem map_constCls (F : C ⟶ D) (u : Edge x y) (K : SSet.{u}) :
    eqToHom (obj_mk_const F x).symm ≫
      (mapHomotopyCategory ((truncation 2).map (postcomp (K := K) F))).map (constCls K u) ≫
        eqToHom (obj_mk_const F y) = constCls K (u.map F) := by
  refine TwoCells.eqToHom_homMk_eqToHom (E := sHom K D) _ _ ?_ _ _
  change (postcomp F).app _ (TwoCells.funSimplex (constEdge K u)) =
    TwoCells.funSimplex (constEdge K (u.map F))
  rw [show constEdge K (u.map F) = constEdge K u ≫ F by
    rw [constEdge, constEdge, Category.assoc]
    refine congrArg (snd K Δ[1] ≫ ·) (SSet.yonedaEquiv.injective ?_)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl]
  apply Functor.functorHom_ext
  intro d p
  rfl

/-- Every class over the point is that of an edge. -/
theorem exists_constCls_eq
    (m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom (Δ[0] : SSet.{u}) C))
        (mapVertex (SSet.const x)) ⟶
      Truncated.HomotopyCategory.mk (mapVertex (SSet.const y))) :
    ∃ u : Edge x y, constCls Δ[0] u = m := by
  obtain ⟨h, h₀, h₁, rfl⟩ := MapEdge.exists_cls_eq m
  let k : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨(component h h₀ h₁ k).ofEq (const_app_zero x k) (const_app_zero y k), ?_⟩
  unfold constCls
  congr 1
  refine (congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.symm_apply_apply _)).trans ?_
  rw [← Category.assoc, comp_lift, comp_const, Category.comp_id]
  refine (congrArg (· ≫ h) (?_ : _ = 𝟙 _)).trans (Category.id_comp h)
  exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)

/-- If a functor induces a homotopy equivalence of the mapping spaces at `x` and `y`, it is
bijective on the morphisms from `x` to `y` in the homotopy categories. -/
theorem bijective_map_of_isHomotopyEquivalence (F : C ⟶ D)
    (h : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F x y)) :
    Function.Bijective ((mapHomotopyCategory ((truncation 2).map F)).map :
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x ⟶
        Truncated.HomotopyCategory.mk y) → _) := by
  have hB := bijective_of_isHomotopyEquivalence (K := (Δ[0] : SSet.{u})) F h
  have hmap : ∀ e : Edge x y, (mapHomotopyCategory ((truncation 2).map F)).map
      (Truncated.HomotopyCategory.homMk e.toTruncated) =
        Truncated.HomotopyCategory.homMk (e.map F).toTruncated :=
    fun e => Truncated.mapHomotopyCategory_homMk _ _
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq a
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq b
    refine homMk_eq_of_constCls_eq (hB.1 ((eqToHom_conj_bijective (obj_mk_const F x).symm
      (obj_mk_const F y)).1 ?_))
    refine (map_constCls F e _).trans (Eq.trans ?_ (map_constCls F e' _).symm)
    exact constCls_eq_of_homMk_eq _ ((hmap e).symm.trans (hab.trans (hmap e')))
  · obtain ⟨s, rfl⟩ := TwoCells.exists_homMk_eq (E := D) n
    obtain ⟨m', hm'⟩ := (eqToHom_conj_bijective (obj_mk_const (K := (Δ[0] : SSet.{u})) F x).symm
      (obj_mk_const F y)).2 (constCls Δ[0] s)
    obtain ⟨m, hm⟩ := hB.2 m'
    obtain ⟨e, rfl⟩ := exists_constCls_eq m
    subst hm
    refine ⟨Truncated.HomotopyCategory.homMk e.toTruncated, (hmap e).trans ?_⟩
    exact homMk_eq_of_constCls_eq ((map_constCls F e _).symm.trans hm')

end InfinityCat.MappingClass
