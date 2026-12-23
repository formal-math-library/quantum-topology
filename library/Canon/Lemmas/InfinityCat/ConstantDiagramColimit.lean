import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.ComparisonMap

/-!
# Colimits of constant diagrams and mapping spaces

Composition with an edge `y ⟶ z` gives a map `Map(a, y) ⟶ Map(a, z)`, characterised by classes of
families, and a weak equivalence when the edge is invertible in the homotopy category.  So if two
families `M ⟶ Map(a, y)` and `M ⟶ Map(a, z)` are colimit cocones of the constant diagram at `a`,
the one is a weak equivalence as soon as the other is, the comparison edge being invertible.

See more: Lurie, *Higher topos theory*, Corollary 4.4.4.9.

## Main results

* `InfinityCat.MapSpace.exists_postcomp`: composition with an edge.
* `InfinityCat.isWeakEquivalence_of_isColimitCocone_family`: the comparison.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {S M N : SSet.{u}} [Quasicategory S] {a x y z : S _⦋0⦌}

namespace MapSpace

/-- A map into a mapping space whose class is composed with an edge keeps this after
precomposition. -/
theorem cls_comp_of_eq_comp_constCls {φ : N ⟶ SSet.mapSpace S a y}
    {ψ : N ⟶ SSet.mapSpace S a z} {v : Edge y z} (h : cls ψ = cls φ ≫ constCls N v)
    (χ : M ⟶ N) : cls (χ ≫ ψ) = cls (χ ≫ φ) ≫ constCls M v := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 h.symm
  refine ((MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨χ ▷ Δ[2] ≫ σ, ?_, ?_, ?_⟩).symm
  · rw [reassoc_of% whisker_exchange χ (stdSimplex.δ (2 : Fin 3)), h₂, family_comp]
  · rw [reassoc_of% whisker_exchange χ (stdSimplex.δ (0 : Fin 3)), h₀, constEdge,
      whiskerRight_snd_assoc]
    rfl
  · rw [reassoc_of% whisker_exchange χ (stdSimplex.δ (1 : Fin 3)), h₁, family_comp]

/-- Composition with an edge, on mapping spaces. -/
theorem exists_postcomp (a : S _⦋0⦌) (v : Edge y z) :
    ∃ g : SSet.mapSpace S a y ⟶ SSet.mapSpace S a z,
      ∀ {M : SSet.{u}} (χ : M ⟶ SSet.mapSpace S a y),
        cls (χ ≫ g) = cls χ ≫ constCls M v := by
  obtain ⟨h, h₀, h₁, hh⟩ := MapEdge.exists_cls_eq
    (cls (𝟙 (SSet.mapSpace S a y)) ≫ constCls (SSet.mapSpace S a y) v)
  obtain ⟨g, rfl⟩ := exists_family_eq h h₀ h₁
  refine ⟨g, fun χ => ?_⟩
  have e := cls_comp_of_eq_comp_constCls (v := v) (φ := 𝟙 _) (ψ := g) hh χ
  simpa only [Category.comp_id] using e

/-- Homotopic maps into a mapping space have the same homotopy class. -/
theorem homotopyClass_mk_eq {φ ψ : M ⟶ SSet.mapSpace S a y} (h : cls φ = cls ψ) :
    HigherCat.HomotopyClass.mk φ = HigherCat.HomotopyClass.mk ψ := by
  obtain ⟨H⟩ := (nonempty_homotopy_iff φ ψ).2 h
  exact HigherCat.HomotopyClass.mk_eq_of_homotopy H

end MapSpace

open MapSpace in
/-- If families `θ` and `ν` of arrows out of `a` are colimit cocones and `ν` is a weak equivalence
onto the mapping space, so is `θ`. -/
theorem isWeakEquivalence_of_isColimitCocone_family {θ : M ⟶ SSet.mapSpace S a z}
    (hθ : IsColimitCocone (family θ) z) {ν : M ⟶ SSet.mapSpace S a y}
    (hν : IsColimitCocone (family ν) y) (hw : HigherCat.IsWeakEquivalence ν) :
    HigherCat.IsWeakEquivalence θ := by
  obtain ⟨u, hu⟩ := hθ.exists_cls_comp_constCls_eq (ι₀_family θ) (ι₁_family θ) (cls ν)
  obtain ⟨v, hv⟩ := hν.exists_cls_comp_constCls_eq (ι₀_family ν) (ι₁_family ν) (cls θ)
  -- the comparison edges are inverse to each other
  have hid : ∀ {p q : S _⦋0⦌} {χ : M ⟶ SSet.mapSpace S a p} {χ' : M ⟶ SSet.mapSpace S a q}
      (_ : IsColimitCocone (family χ) p) {e : Edge p q} {e' : Edge q p}
      (_ : cls χ ≫ constCls M e = cls χ') (_ : cls χ' ≫ constCls M e' = cls χ) (W : SSet.{u}),
      constCls W e ≫ constCls W e' = 𝟙 _ := by
    intro p q χ χ' hχ e e' he he' W
    obtain ⟨w, ⟨s⟩⟩ := exists_compStruct e e'
    rw [constCls_comp s, ← constCls_id W p]
    refine constCls_eq_of_homMk_eq W (hχ.homMk_eq_of_cls_comp_eq (ι₀_family χ) (ι₁_family χ) _ _ ?_)
    rw [constCls_id, Category.comp_id, ← constCls_comp s]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he).trans he')
  obtain ⟨g, hg⟩ := exists_postcomp a v
  obtain ⟨f, hf⟩ := exists_postcomp a u
  have hgw : HigherCat.IsWeakEquivalence g := by
    refine HigherCat.isWeakEquivalence_of_homotopyInverse g f (homotopyClass_mk_eq ?_)
      (homotopyClass_mk_eq ?_)
    · have e := hg (𝟙 _)
      rw [Category.id_comp] at e
      rw [hf, e, Category.assoc, hid hν hv hu, Category.comp_id]
    · have e := hf (𝟙 _)
      rw [Category.id_comp] at e
      rw [hg, e, Category.assoc, hid hθ hu hv, Category.comp_id]
  refine HigherCat.IsWeakEquivalence.of_homotopyClass_eq (f := ν ≫ g) (hw.comp hgw)
    (homotopyClass_mk_eq ?_)
  exact (hg ν).trans hv

end InfinityCat
