import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.MappingClasses

/-!
# Full faithfulness on representatives

A functor of quasicategories is fully faithful as soon as it is a homotopy equivalence on the
mapping spaces between objects of a class that meets every object up to equivalence: equivalent
objects give isomorphic constant maps in the homotopy category of the maps out of any simplicial
set.

## Main results

* `InfinityCat.isFullyFaithful_of_representatives`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  SimplicialCategory

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]

/-- A functor is fully faithful if it is a homotopy equivalence on the mapping spaces between
representatives of all objects. -/
theorem isFullyFaithful_of_representatives (F : C ⟶ D) (S : Set (C _⦋0⦌))
    (hS : ∀ x, ∃ x' ∈ S, ∃ e : Edge x' x, IsInvertibleEdge e)
    (h : ∀ x ∈ S, ∀ y ∈ S,
      InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F x y)) :
    IsFullyFaithful F := by
  refine isFullyFaithful_of_bijective F fun K x y => ?_
  obtain ⟨x', hx', e, he⟩ := hS x
  obtain ⟨y', hy', e', he'⟩ := hS y
  have hiso : ∀ {a b : C _⦋0⦌} {u : Edge a b}, IsInvertibleEdge u →
      Nonempty (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom K C))
        (MapEdge.mapVertex (SSet.const a)) ≅
          Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const b))) := fun {_ _ u} hu =>
    have := MapEdge.isIso_cls (constEdge K u) (ι₀_constEdge u) (ι₁_constEdge u)
      (fun k => isInvertibleEdge_of_edge_eq (f := u) (by
        show u.edge = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ snd K Δ[1] ≫
          SSet.yonedaEquiv.symm u.edge)
        rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]) hu)
    ⟨asIso (MapEdge.cls (constEdge K u) (ι₀_constEdge u) (ι₁_constEdge u))⟩
  obtain ⟨i⟩ := hiso he
  obtain ⟨j⟩ := hiso he'
  let L := Truncated.mapHomotopyCategory ((truncation 2).map (MappingClass.postcomp (K := K) F))
  have hbij := MappingClass.bijective_of_isHomotopyEquivalence (K := K) F (h x' hx' y' hy')
  have : (fun m => L.map m) = (L.mapIso i).homCongr (L.mapIso j) ∘
      (fun m => L.map m) ∘ (i.homCongr j).symm := by
    funext m
    simp [Iso.homCongr]
  change Function.Bijective fun m => L.map m
  rw [this]
  exact ((L.mapIso i).homCongr (L.mapIso j)).bijective.comp
    (hbij.comp (i.homCongr j).symm.bijective)

end InfinityCat
