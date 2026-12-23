/-
Equivalent sections of a relative nerve and natural equivalences over the base.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.Links2.Proofs.HigherCategory.NerveSection
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Equivalence

/-!
# Equivalent sections

Two sections of the relative nerve of a diagram of quasicategories are equivalent in the sense of
`Canon.NerveSection.IsEquivalentTo` exactly when their maps into the official relative nerve are
naturally equivalent over the base in the official sense.

## Main results

* `Published2.Links.HigherCategory.isEquivalentTo_iff`: for two sections.
* `Published2.Links.HigherCategory.isEquivalentTo_iff_exists`: for a section and a family of values.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite InfinityCat
open Canon (NerveSection)

noncomputable section

namespace Published2.Links.HigherCategory

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}}

/-- The inclusion of an end of the cylinder. -/
def endIncl (X : SSet.{0}) (i : Fin 2) : X ⟶ X ⊗ (Δ[1] : SSet.{0}) where
  app m := ↾fun x => (x, SSet.stdSimplex.const 1 i m)

/-- The value of a section over a cylinder along an edge in time is an equivalence exactly when the
edge of its map is one. -/
theorem isEquivalenceEdge_sectionMap_iff (hF : ∀ i, Quasicategory (F.obj i))
    (H : NerveSection (fst X (Δ[1] : SSet.{0}) ≫ p) F) (x : X _⦋0⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (((uliftProdIso X ⦋1⦌).hom ≫ sectionMap H).app _
        ((SSet.uliftFunctor.{u, 0}.obj X).σ 0 ⟨x⟩, SSet.stdSimplex.objMk₁ 1))) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌)
        (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
          SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
  have := Monadicity.innerFibration_proj (smallDiagram F) fun i => hF (AsSmall.down.obj i)
  have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  let w : (X ⊗ (Δ[1] : SSet.{0})) _⦋1⦌ :=
    (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hw : (uliftProdIso X ⦋1⦌).hom.app (op ⦋1⦌)
      ((SSet.uliftFunctor.{u, 0}.obj X).σ 0 ⟨x⟩, SSet.stdSimplex.objMk₁ 1) = ⟨w⟩ :=
    congrArg ULift.up (Prod.ext
      (congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ => X.map k.op x) hσ.symm)
      (SSet.stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl))
  have hd : (Export.relativeNerve.proj (smallDiagram F)).app _ ((sectionMap H).app _ ⟨w⟩) =
      (nerve (AsSmall.{u} I)).σ 0 ((smallNerveIso I).hom.app _ ⟨p.app _ x⟩) := by
    change (smallNerveIso I).hom.app _ ⟨p.app _ (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x)⟩ = _
    rw [hσ]
    exact congrArg (fun c => (smallNerveIso I).hom.app (op ⦋1⦌) ⟨c⟩)
      (NatTrans.naturality_apply p (SimplexCategory.σ 0).op x)
  have e := congrArg ((sectionMap H).app (op ⦋1⦌)) hw
  refine Iff.trans ⟨fun h => isCoCartesianEdge_of_invStruct _ ?_, fun h => ?_⟩
    (isCoCartesianEdge_sectionMap_iff hF H w)
  · exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) e h
  · exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) e.symm
      (h.invStruct_of_degenerate hd)

/-- **Equivalence of sections is the official natural equivalence over the base.** -/
theorem isEquivalentTo_iff (hF : ∀ i, Quasicategory (F.obj i)) (s t : NerveSection p F) :
    s.IsEquivalentTo t.app ↔ AreNaturallyEquivalentOver
      (Export.relativeNerve.proj (smallDiagram F)) (sectionMap s) (sectionMap t) := by
  have := Monadicity.innerFibration_proj (smallDiagram F) fun i => hF (AsSmall.down.obj i)
  have := quasicategory_of_innerFibration (Export.relativeNerve.proj (smallDiagram F))
  constructor
  · rintro ⟨H, h₀, h₁, hH⟩
    refine areNaturallyEquivalentOver_of_transformation
      ((uliftProdIso X ⦋1⦌).hom ≫ sectionMap H) ?_ ?_ rfl
      ((isInvertibleTransformation_iff_edges _).2 fun b =>
        (isEquivalenceEdge_sectionMap_iff hF H b.down).2 (hH b.down))
    · have h := uliftMap_sectionMap H (endIncl X 0)
      exact h.trans (congrArg sectionMap (NerveSection.ext (funext fun _ => funext fun x => h₀ x)))
    · have h := uliftMap_sectionMap H (endIncl X 1)
      exact h.trans (congrArg sectionMap (NerveSection.ext (funext fun _ => funext fun x => h₁ x)))
  · intro hst
    obtain ⟨h, h₀, h₁, hb, hh⟩ := hst.exists_invertibleTransformation
    obtain ⟨H, hH⟩ := exists_sectionMap_eq (p := fst X (Δ[1] : SSet.{0}) ≫ p)
      ((uliftProdIso X ⦋1⦌).inv ≫ h) (by
        rw [Category.assoc, hb, sectionMap_proj]
        rfl)
    have hH' : (uliftProdIso X ⦋1⦌).hom ≫ sectionMap H = h := by
      rw [hH, Iso.hom_inv_id_assoc]
    have e₀ : H.pullback (endIncl X 0) = s := sectionMap_injective
      ((uliftMap_sectionMap H (endIncl X 0)).symm.trans ((congrArg (ι₀ ≫ ·) hH').trans h₀))
    have e₁ : H.pullback (endIncl X 1) = t := sectionMap_injective
      ((uliftMap_sectionMap H (endIncl X 1)).symm.trans ((congrArg (ι₁ ≫ ·) hH').trans h₁))
    refine ⟨H, fun x => congrArg (fun r : NerveSection p _ => r.app x) e₀,
      fun x => congrArg (fun r : NerveSection p _ => r.app x) e₁, fun x => ?_⟩
    refine (isEquivalenceEdge_sectionMap_iff hF H x).1 ?_
    rw [hH']
    exact (isInvertibleTransformation_iff_edges _).1 hh ⟨x⟩

/-- A section is equivalent to given values exactly when these are the values of a section whose map
is naturally equivalent to that of the first one over the base, in the official sense. -/
theorem isEquivalentTo_iff_exists (hF : ∀ i, Quasicategory (F.obj i)) (s : NerveSection p F)
    (t : ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), (F.obj (NerveSection.chain p x).right).obj m) :
    s.IsEquivalentTo t ↔ ∃ r : NerveSection p F,
      (∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), r.app x = t x) ∧ AreNaturallyEquivalentOver
        (Export.relativeNerve.proj (smallDiagram F)) (sectionMap s) (sectionMap r) := by
  constructor
  · rintro ⟨H, h₀, h₁, hH⟩
    exact ⟨H.pullback (endIncl X 1), h₁,
      (isEquivalentTo_iff hF s _).1 ⟨H, h₀, fun _ => rfl, hH⟩⟩
  · rintro ⟨r, hr, h⟩
    obtain ⟨H, h₀, h₁, hH⟩ := (isEquivalentTo_iff hF s r).2 h
    exact ⟨H, h₀, fun x => (h₁ x).trans (hr x), hH⟩

end Published2.Links.HigherCategory
