import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.InfinityCat.TwoCells
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Isomorphisms in the derived category give invertible edges

A map out of the nerve of the category of complexes into a quasicategory that inverts
quasi-isomorphisms gives a functor on the derived category with values in the homotopy category,
so complexes isomorphic in the derived category have images joined by an invertible edge.

## Main results

* `InfinityCat.exists_isInvertibleEdge_of_iso_derived`
-/

noncomputable section

universe w v u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {D : SSet.{max u v}} [Quasicategory D] {loc : nerve (CochainComplex A ℤ) ⟶ D}

/-- Complexes that are isomorphic in the derived category are joined by an invertible edge after
a map out of the nerve that inverts quasi-isomorphisms. -/
theorem exists_isInvertibleEdge_of_iso_derived
    (hloc : ∀ e, nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) e →
      D.IsInvertibleEdge (loc.app _ e))
    {K L : CochainComplex A ℤ} (h : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L) :
    ∃ e : Edge (loc.app _ (nerveEquiv.symm K)) (loc.app _ (nerveEquiv.symm L)),
      IsInvertibleEdge e := by
  let G : CochainComplex A ℤ ⥤ ((truncation 2).obj D).HomotopyCategory :=
    { obj := fun M => Truncated.HomotopyCategory.mk (loc.app _ (nerveEquiv.symm M))
      map := fun f => Truncated.HomotopyCategory.homMk ((nerve.edgeMk f).map loc).toTruncated
      map_id := fun M => (congrArg (fun t => Truncated.HomotopyCategory.homMk (Edge.toTruncated t))
        ((congrArg (fun t : Edge _ _ => t.map loc) (nerve.edgeMk_id M)).trans (Edge.map_id _ _))).trans
          (Truncated.HomotopyCategory.homMk_id _)
      map_comp := fun f g => (Truncated.HomotopyCategory.homMk_comp_homMk
        (((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some.map loc).toTruncated).symm }
  have hG : (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).IsInvertedBy G :=
    fun M N f hf => (isInvertibleEdge_iff_isIso_homMk ((nerve.edgeMk f).map loc)).1
      (hloc (ComposableArrows.mk₁ f) hf)
  let ψ := (Localization.fac G hG DerivedCategory.Q).symm.app K ≪≫
    (Localization.lift G hG DerivedCategory.Q).mapIso h ≪≫
      (Localization.fac G hG DerivedCategory.Q).app L
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq ψ.hom
  have : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := he ▸ inferInstance
  obtain ⟨I⟩ := nonempty_invStruct_of_isIso_homMk e this
  exact ⟨e, I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end InfinityCat
