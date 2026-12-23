import Canon.Lemmas.HigherFusion.Condensation.SigmaSpace
import Canon.Lemmas.InfinityCat.CoherentCoproduct
import Canon.Lemmas.InfinityCat.DiscreteDiagram
import Canon.Lemmas.InfinityCat.KanNerveConstColimit
import Canon.Lemmas.InfinityCat.SpacesProduct
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint

/-!
# A small family of spaces has a coproduct

The disjoint union of a small family of Kan complexes is their coproduct for the enrichment in
simplicial sets, so it gives a colimit cocone in the coherent nerve of Kan complexes.

See more: Lurie, *Higher topos theory*, Theorem 4.2.4.1.

## Main results

* `FoundationalLemmas.hasColimitsOfShape_discrete_spaces`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Limits Opposite SSet
open InfinityCat.DiscreteDiagram (sset)
open InfinityCat.SpacesProduct (Kan)

noncomputable section

namespace FoundationalLemmas

/-- A discrete simplicial set is the coproduct of its points. -/
theorem nonempty_sigmaPoint_iso_sset (S : Type u) :
    Nonempty ((∐ fun _ : S => (Δ[0] : SSet.{u})) ≅ sset S) := by
  let P : S → SSet.{u} := fun _ => Δ[0]
  let f : ∐ P ⟶ sset S := Sigma.desc fun s => SSet.const (show (sset S) _⦋0⦌ from s)
  let g : sset S ⟶ ∐ P := InfinityCat.DiscreteDiagram.hom fun s =>
    (Sigma.ι P s).app _ (stdSimplex.obj₀Equiv.symm 0)
  refine ⟨⟨f, g, Sigma.hom_ext _ _ fun s => SSet.yonedaEquiv.injective ?_, ?_⟩⟩
  · rw [← Category.assoc, Sigma.ι_desc, const_comp, yonedaEquiv_const, Category.comp_id,
      InfinityCat.DiscreteDiagram.hom_app_zero]
    exact congrArg ((Sigma.ι P s).app (op ⦋0⦌))
      (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
  · ext d s
    have h := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ sset S =>
      φ.app d ((Δ[0] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm 0)))
      (Sigma.ι_desc (f := P) (fun t => SSet.const (show (sset S) _⦋0⦌ from t)) s)
    refine Eq.trans ?_ h
    exact congrArg (f.app d) (NatTrans.naturality_apply (Sigma.ι P s) _ _).symm

/-- The infinity-category of spaces has small coproducts. -/
theorem hasColimitsOfShape_discrete_spaces (S : Type u) :
    InfinityCat.HasColimitsOfShape (sset (ULift.{u + 1} S)) kanComplexNerve.{u} := by
  have : Quasicategory kanComplexNerve.{u} := CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨e⟩ := nonempty_sigmaPoint_iso_sset.{u + 1} (ULift.{u + 1} S)
  refine InfinityCat.hasColimitsOfShape_of_iso_shape e.symm fun q => ?_
  let m : ULift.{u + 1} S → Kan.{u} := fun s =>
    (SSet.yonedaEquiv (Sigma.ι (fun _ => (Δ[0] : SSet.{u + 1})) s ≫ q)).obj ⟨⟨0⟩⟩
  have hm : ∀ s, Sigma.ι (fun _ => (Δ[0] : SSet.{u + 1})) s ≫ q =
      SSet.const (CoherentNerve.vertexOf (m s)) := fun s => by
    rw [← Equiv.apply_eq_iff_eq SSet.yonedaEquiv, yonedaEquiv_const]
    exact KanNerveConstColimit.eq_vertexOf _
  let X : S → SSet.{u} := fun s => (m ⟨s⟩).obj
  have : ∀ s, KanComplex (X s) := fun s => (m ⟨s⟩).property
  let P : Kan.{u} := ⟨HigherFusion.sigmaSpace X, inferInstanceAs (KanComplex _)⟩
  let inc : ∀ s, m s ⟶ P := fun s =>
    ObjectProperty.homMk (HigherFusion.sigmaSpace.ι X s.down)
  have hinc : ∀ (y : Kan.{u}) (d : SimplexCategoryᵒᵖ), Function.Bijective
      fun (x : (sHom P y).obj d) s =>
        CoherentNerve.sComp (CoherentNerve.constSimplex (inc s) d) x := by
    intro y d
    refine ⟨fun x x' h => ?_, fun z => ?_⟩
    · refine Functor.functorHom_ext fun c f => ?_
      ext ⟨s, a⟩
      exact congrArg (fun ψ : (sHom (m ⟨s⟩) y).obj d => ψ.app c f a) (congrFun h ⟨s⟩)
    · refine ⟨(show (sHom P y).obj d from
        { app := fun c f => ↾fun a =>
            (show (sHom (m ⟨a.1⟩) y).obj d from z ⟨a.1⟩).app c f a.2
          naturality := fun {c c'} g f => by
            ext ⟨s, a⟩
            exact ConcreteCategory.congr_hom
              ((show (sHom (m ⟨s⟩) y).obj d from z ⟨s⟩).naturality g f) a }), ?_⟩
      funext s
      refine Functor.functorHom_ext fun c f => ?_
      ext a
      rfl
  obtain ⟨c, hc⟩ := CoherentNerve.exists_isStronglyInitial_coproduct inc hinc q hm
  obtain ⟨h, x, hp, hx, rfl⟩ := InfinityCat.altSlice.exists_eq_coconeVertexOf c
  exact ⟨h, x, hp,
    (InfinityCat.isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x hp hx).2 hc⟩

end FoundationalLemmas

end
