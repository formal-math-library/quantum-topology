/-
The space of composite algebras of the proofs and the official uple space of composite algebras.
-/
import Canon.Bridge.Proofs.HigherCat.Morita.OuterDiagram
import Canon.Bridge.Proofs.HigherCat.Morita.RelativeNerveFamily
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Good
import Canon.Lemmas.HigherCat.AlgUpleUnique

/-!
# Two forms of the space of composite algebras

Some proofs write an `E_n`-monoidal quasicategory as a diagram of quasicategories on `(Δᵒᵖ)ⁿ`, and
the space of its composite algebras as families of sections; the official notion takes a map to the
nerve of `(Δᵒᵖ)ⁿ`, and describes its uple space of composite algebras by a property. If relative
tensor products are good, the space of the proofs has this property for the relative nerve of the
diagram, and up to isomorphism it is the only one.

## Main results

* `Published3.Links.MoritaSpace.isAlgUple_moritaSpace`: the space at a parameter of a family.
* `Published3.Links.MoritaSpace.isAlgUple_iff_nonempty_iso`: the space of one `E_n`-monoidal
  quasicategory.
-/

universe u

open CategoryTheory Opposite SSet

namespace Published3.Links.MoritaSpace

open HigherCat HigherCat.Bridge InfinityCat
open Canon (MultiSimplex moritaSpace HasStableFamilies)

variable {n : ℕ}

/-- Two properties that agree on the maps over the base have the same chains of maps. -/
theorem predIncl_range_congr {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    {P Q : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop}
    (h : ∀ I (M : NDelta.over.{u} I ⟶ C), M ≫ p = NDelta.overProj.{u} I → (P I M ↔ Q I M))
    (K : Fin (n + 1) → SimplexCategory) :
    Subcomplex.range (predIncl p P K) = Subcomplex.range (predIncl p Q K) := by
  have e : predAlg p P ((initFunctor n).obj K) = predAlg p Q ((initFunctor n).obj K) :=
    le_antisymm
      (fun _ s hs => ⟨hs.1, fun v => (h _ _ ((predAlg_le_over _ _ hs).2 v).1).1 (hs.2 v)⟩)
      (fun _ s hs => ⟨hs.1, fun v => (h _ _ ((predAlg_le_over _ _ hs).2 v).1).2 (hs.2 v)⟩)
  rw [predIncl, e]
  rfl

/-- **Composite algebras.** If relative tensor products are good, composite algebras in the relative
nerve of an `E_n`-monoidal quasicategory are the stably composite sections. -/
theorem isComposite_iff (E : Canon.EnMonoidalQuasicategory.{u} n)
    (hE : Canon.HasGoodEnRelativeTensorProducts E) (I : Fin n → SimplexCategory)
    (M : NDelta.over.{u} I ⟶ Canon.relativeNerve E.diagram)
    (hM : M ≫ diagramBase E.diagram = NDelta.overProj.{u} I) :
    DeltaAlg.IsComposite (diagramBase E.diagram) I M ↔ IsStableAlg E.diagram I M := by
  have := isDeltaMonoidal_diagramBase E
  have hline : E.HasLineBarColimits := by
    obtain rfl | hn := n.eq_zero_or_pos
    · exact fun j => j.elim0
    · exact Canon.EnMonoidalQuasicategory.hasLineBarColimits_of_hasBarColimits hn E hE
  exact isComposite_iff_isStableAlg_of_hasLineBarColimits E hline
    (fun j _ _ hr => (hasGoodRelativeTensorProducts_iff_hasBarColimits E j hr).2 (hE j)) I M hM

/-- **The space of composite algebras of a family.** Let `F` be a family of diagrams of
quasicategories along which composite algebras stay composite. If its value at `j` is an
`E_n`-monoidal quasicategory with good relative tensor products, the space of composite algebras at
`j` is the official uple space of composite algebras of the relative nerve. -/
theorem isAlgUple_moritaSpace {J : Type} [SmallCategory J]
    (F : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u})
    (hF : ∀ j c, SSet.Quasicategory ((F.obj j).obj c)) (hst : ∀ j, HasStableFamilies F j) (j : J)
    (E : Canon.EnMonoidalQuasicategory.{u} n) (hE : E.diagram = F.obj j)
    (hgood : Canon.HasGoodEnRelativeTensorProducts E) :
    IsAlgUple (diagramBase (F.obj j)) ((Functor.curry.obj (moritaSpace F)).obj j) := by
  refine ⟨(moritaSpaceIncl F).app j, fun K =>
    ⟨(mono_and_range_moritaSpaceIncl F hF hst j (op K)).1,
      (mono_and_range_moritaSpaceIncl F hF hst j (op K)).2.trans
        ((predIncl_range_congr (fun I => ?_) K).trans (range_predIncl_eq K))⟩⟩
  rw [← hE]
  exact fun M hM => (isComposite_iff E hgood I M hM).symm

/-- **The space of composite algebras.** For an `E_n`-monoidal quasicategory `C` with good relative
tensor products, the uple spaces of composite algebras of the relative nerve are the simplicial
spaces that are isomorphic to the space of composite algebras of `C`. -/
theorem isAlgUple_iff_nonempty_iso (C : Canon.EnMonoidalQuasicategory.{u} n)
    (hC : Canon.HasGoodEnRelativeTensorProducts C) (Y : NUpleSimplicialSpace.{u} (n + 1)) :
    IsAlgUple (diagramBase C.diagram) Y ↔
      Nonempty (Y ≅ (Functor.curry.obj (moritaSpace
        ((Functor.const (Discrete PUnit.{1})).obj C.diagram))).obj ⟨⟨⟩⟩) := by
  have h := isAlgUple_moritaSpace ((Functor.const (Discrete PUnit.{1})).obj C.diagram)
    (fun _ => C.isQuasicategory) (fun _ _ _ _ hs => hs) ⟨⟨⟩⟩ C rfl hC
  exact ⟨fun hY => hY.nonempty_iso h, fun ⟨e⟩ => h.of_iso e.symm⟩

end Published3.Links.MoritaSpace
