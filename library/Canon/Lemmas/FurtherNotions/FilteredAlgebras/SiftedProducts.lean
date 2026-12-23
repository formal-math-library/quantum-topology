import Canon.Lemmas.FoundationalLemmas.SiftedComplete.JointPreservation
import Canon.Lemmas.InfinityCat.SpacesPointwiseProducts
import Canon.Lemmas.SatakeTheory.IndCompletion.SpacesColimits

/-!
# Sifted colimits of spaces commute with finite products

The product of two spaces preserves sifted colimits in both variables together, as it preserves all
colimits in each.  So a functor to spaces whose values at a sifted diagram are finite products of
the values of others has such a product as its value at a colimit that all of them preserve.

See more: Lurie, *Higher topos theory*, Section 5.5.8.

## Main results

* `FurtherNotions.preservesColimitsOfShape_spacesProduct`: products of two spaces.
* `FurtherNotions.nonempty_isLimit_fan_of_isColimitCocone`: finite products of values of functors.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Limits Opposite SSet CoherentNerve
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat InfinityCat.SpacesProduct
open MapEdge (cls component)

noncomputable section

namespace FurtherNotions

variable {T K : SSet.{u + 1}} (hK : IsSifted K) (hKs : ∀ n, Small.{u} (K.obj n))

include hK hKs

/-- The product of two spaces preserves small sifted colimits. -/
theorem preservesColimitsOfShape_spacesProduct :
    InfinityCat.PreservesColimitsOfShape K SpacesProduct.map.{u} := by
  have : Quasicategory kanComplexNerve.{u} := CoherentNerve.quasicategory_simplicialNerve
  have hc : InfinityCat.HasColimitsOfShape K kanComplexNerve.{u} :=
    SatakeTheory.IndCompletion.hasColimitsOfShape_spaces hKs
  refine (FoundationalLemmas.preservesColimitsOfShape_tensor_iff_of_isSifted hK hc hc hc _).2
    ⟨fun y h x hh => ?_, fun x h y hh => ?_⟩
  · rw [lift_id_const_comp_map]
    exact isColimitCocone_tensorRight _ hh
  · rw [lift_const_id_comp_map]
    exact isColimitCocone_tensorLeft _ hh

/-- **Sifted colimits of spaces commute with finite products.**  If the values of a functor at a
sifted diagram are products of those of finitely many others, by given transformations, then so is
its value at a colimit that all of them preserve. -/
theorem nonempty_isLimit_fan_of_isColimitCocone {k : K ⊗ Δ[1] ⟶ T} {x : T _⦋0⦌}
    (hx : ι₁ ≫ k = SSet.const x) {f : T ⟶ kanComplexNerve.{u}}
    (hf : IsColimitCocone (k ≫ f) (f.app _ x)) {n : ℕ} {g : Fin n → (T ⟶ kanComplexNerve.{u})}
    (hg : ∀ s, IsColimitCocone (k ≫ g s) ((g s).app _ x))
    (α : Fin n → (T ⊗ Δ[1] ⟶ kanComplexNerve.{u})) (α₀ : ∀ s, ι₀ ≫ α s = f)
    (α₁ : ∀ s, ι₁ ≫ α s = g s)
    (hprod : ∀ a : K _⦋0⦌, Nonempty (IsLimit (Fan.mk _ fun s =>
      homotopyHom (component (α s) (α₀ s) (α₁ s) ((ι₀ ≫ k).app _ a))))) :
    Nonempty (IsLimit (Fan.mk _ fun s => homotopyHom (component (α s) (α₀ s) (α₁ s) x))) := by
  have : Quasicategory kanComplexNerve.{u} := CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨G, hG, π, π₀, π₁, hlim, hfac⟩ := exists_pointwiseProduct
    (fun g => IsColimitCocone (k ≫ g) (g.app _ x))
    (by
      rw [comp_const, SSet.const_app_vertex]
      exact FoundationalLemmas.isColimitCocone_const_of_isSifted hK _)
    (fun g g' h h' => by
      have := preservesColimitsOfShape_spacesProduct hK hKs _ _
        (FoundationalLemmas.isColimitCocone_lift h h')
      rwa [← CartesianMonoidalCategory.comp_lift, Category.assoc] at this) n g hg
  obtain ⟨θ, θ₀, θ₁, hθ⟩ := hfac f α α₀ α₁
  have hcomp : ∀ (t : T _⦋0⦌) (s), homotopyHom (component θ θ₀ θ₁ t) ≫
      homotopyHom (component (π s) (π₀ s) (π₁ s) t) =
        homotopyHom (component (α s) (α₀ s) (α₁ s) t) := fun t s =>
    MapEdge.homotopyHom_component_of_cls_comp (hθ s) t
  have hiso : IsIso (homotopyHom (component θ θ₀ θ₁ x)) := by
    refine (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl
      (IsColimitCocone.isInvertibleEdge_component θ hx (by rwa [θ₀]) (by rwa [θ₁]) fun a => ?_))
    refine isInvertibleEdge_of_edge_eq (f := component θ θ₀ θ₁ ((ι₀ ≫ k).app _ a)) rfl
      ((isInvertibleEdge_iff_isIso_class _).2 ?_)
    obtain ⟨L⟩ := hlim ((ι₀ ≫ k).app _ a)
    obtain ⟨L₀⟩ := hprod a
    let m : Fan.mk _ (fun s => homotopyHom (component (α s) (α₀ s) (α₁ s) ((ι₀ ≫ k).app _ a))) ⟶
        Fan.mk _ (fun s => homotopyHom (component (π s) (π₀ s) (π₁ s) ((ι₀ ≫ k).app _ a))) :=
      { hom := homotopyHom (component θ θ₀ θ₁ ((ι₀ ≫ k).app _ a))
        w := fun ⟨s⟩ => hcomp _ s }
    have := L₀.hom_isIso L m
    exact inferInstanceAs (IsIso ((Cone.forget _).map m))
  obtain ⟨L⟩ := hlim x
  exact ⟨L.ofIsoLimit (Cone.ext (asIso (homotopyHom (component θ θ₀ θ₁ x))).symm fun ⟨s⟩ =>
    ((congrArg (_ ≫ ·) (hcomp x s).symm).trans (IsIso.inv_hom_id_assoc _ _)).symm)⟩

end FurtherNotions

end
