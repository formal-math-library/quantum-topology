import Canon.AlgebraicTopology.Quasicategory.FullyFaithful
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.MappingClasses

/-!
# Fully faithful functors are fully faithful on homotopy categories

A functor that is a homotopy equivalence on mapping spaces is bijective on homotopy classes of
edges: an edge is the homotopy between constant maps out of a point, and composition is bijective
on the classes of those.

## Main results

* `InfinityCat.faithful_mapHomotopyCategory_of_isFullyFaithful`,
  `InfinityCat.full_mapHomotopyCategory_of_isFullyFaithful`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  SimplicialCategory

namespace InfinityCat

variable {C D K : SSet.{u}}

/-- The component of the homotopy of an edge is the edge. -/
theorem edge_component_constEdge {x y : C _⦋0⦌} (e : Edge x y) (k : K _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ constEdge K e) = e.edge := by
  rw [constEdge, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

/-- Homotopies of edges with one class come from edges with one class. -/
theorem homMk_eq_of_constCls_eq [Quasicategory C] (k : K _⦋0⦌) {x y : C _⦋0⦌} {e e' : Edge x y}
    (h : constCls K e = constCls K e') :
    Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated := by
  have h' : constCls K e ≫ constCls K (Edge.id y) = constCls K e' := by
    rw [constCls_id, Category.comp_id, h]
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 h'
  obtain ⟨t⟩ := MapEdge.nonempty_compStruct_component (a₀ := ι₀_constEdge e)
    (a₁ := ι₁_constEdge e) (b₀ := ι₀_constEdge (Edge.id y)) (b₁ := ι₁_constEdge (Edge.id y))
    (c₀ := ι₀_constEdge e') (c₁ := ι₁_constEdge e') h₂ h₀ h₁ k
  let t' : Edge.CompStruct e (Edge.id y) e' := Edge.CompStruct.mk t.simplex
    (t.d₂.trans (edge_component_constEdge e k))
    (t.d₀.trans (edge_component_constEdge (Edge.id y) k))
    (t.d₁.trans (edge_component_constEdge e' k))
  exact (Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id
      (V := (truncation 2).obj C) y).symm).trans
      (Truncated.HomotopyCategory.homMk_comp_homMk t'.toTruncated))

/-- Composition takes the homotopy of an edge to that of its image. -/
theorem map_constCls [Quasicategory D] (f : C ⟶ D) {x y : C _⦋0⦌} (e : Edge x y) :
    eqToHom (MappingClass.obj_mk_const f x).symm ≫
      (Truncated.mapHomotopyCategory ((truncation 2).map (MappingClass.postcomp (K := K) f))).map
          (constCls K e) ≫
        eqToHom (MappingClass.obj_mk_const f y) = constCls K (e.map f) := by
  unfold constCls MapEdge.cls
  refine TwoCells.eqToHom_homMk_eqToHom (E := sHom K D) _ _ ?_ _ _
  show (MappingClass.postcomp f).app _ (TwoCells.funSimplex (constEdge K e)) =
    TwoCells.funSimplex (constEdge K (e.map f))
  rw [show constEdge K (e.map f) = constEdge K e ≫ f by
    rw [constEdge, constEdge, Category.assoc]
    refine congrArg (snd K Δ[1] ≫ ·) (SSet.yonedaEquiv.injective ?_)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl]
  apply Functor.functorHom_ext
  intro d p
  rfl

variable [Quasicategory C] [Quasicategory D] {f : C ⟶ D}
  (hf : SSet.Quasicategory.IsFullyFaithful f)

include hf in
/-- **A fully faithful functor is faithful on homotopy categories.** -/
theorem faithful_mapHomotopyCategory_of_isFullyFaithful :
    (Truncated.mapHomotopyCategory ((truncation 2).map f)).Faithful where
  map_injective := fun {a b m m'} h => by
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨b⟩⟩ := b
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq m'
    have h' : constCls Δ[0] (e.map f) = constCls Δ[0] (e'.map f) :=
      constCls_eq_of_homMk_eq _ h
    refine homMk_eq_of_constCls_eq (stdSimplex.obj₀Equiv.symm 0)
      ((MappingClass.bijective_of_isHomotopyEquivalence (K := Δ[0]) f (hf a b)).1 ?_)
    exact (eqToHom_conj_bijective (MappingClass.obj_mk_const f a).symm
      (MappingClass.obj_mk_const f b)).1
      ((map_constCls f e).trans (h'.trans (map_constCls f e').symm))

include hf in
/-- **A fully faithful functor is full on homotopy categories.** -/
theorem full_mapHomotopyCategory_of_isFullyFaithful :
    (Truncated.mapHomotopyCategory ((truncation 2).map f)).Full where
  map_surjective := fun {a b} m => by
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨b⟩⟩ := b
    obtain ⟨d, rfl⟩ := TwoCells.exists_homMk_eq m
    obtain ⟨d', hd⟩ := exists_homMk_map_eq_of_isFullyFaithful hf (x := a) (y := b) d
    exact ⟨Truncated.HomotopyCategory.homMk d'.toTruncated, hd⟩

end InfinityCat
