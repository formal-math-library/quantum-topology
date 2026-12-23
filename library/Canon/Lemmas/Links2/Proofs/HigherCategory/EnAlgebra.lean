/-
Algebras with `n` compatible multiplications: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Sections
import Canon.Lemmas.Links2.Proofs.HigherCategory.NerveSection

/-!
# Algebras with compatible multiplications

The proofs give an infinity-category with `n` compatible tensor products by a diagram `F` of
quasicategories on `(Δⁿ)ᵒᵖ`, and an algebra in it as `A : Canon.EnAlgebra F`.  The official
algebras of `InfinityCat.IsDeltaAlg` belong to a map with target the nerve of `(Δⁿ)ᵒᵖ`.  For the
official relative nerve of `F` and its projection the two notions agree.

## Main definitions

* `Published2.Links.HigherCategory.deltaProj`: the projection of the official relative nerve.
* `Published2.Links.HigherCategory.algebraMap`: the map over the nerve given by an algebra.
* `Published2.Links.HigherCategory.enAlgebraEquiv`: the algebras of the proofs are exactly the
  official ones.

## Main results

* `Published2.Links.HigherCategory.isDeltaAlg_algebraMap`, `algebraMap_injective`,
  `exists_algebraMap_eq`: the three parts of that comparison.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open Canon (NerveSection MultiSimplex EnAlgebra)

noncomputable section

namespace Published2.Links.HigherCategory

variable {n : ℕ}

/-- The functor that forgets the universe of the objects of `Δⁿ`. -/
def shapeFunctor (n : ℕ) : DeltaN.{u} n ⥤ MultiSimplex n where
  obj := DeltaN.shape
  map f := f

/-- The nerve of the multi-simplices in a larger universe is the official base. -/
def nDeltaIso (n : ℕ) : nerve (AsSmall.{u} (MultiSimplex n)ᵒᵖ) ≅ NDelta.{u} n where
  hom := { app := fun _ => ↾fun c => c ⋙ AsSmall.down ⋙ (DeltaN.lift n).op }
  inv := { app := fun _ => ↾fun c => c ⋙ (shapeFunctor n).op ⋙ AsSmall.up }

variable {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

variable (F) in
/-- The projection of the official relative nerve of a diagram on `(Δⁿ)ᵒᵖ` to the official base. -/
def deltaProj : Export.relativeNerve (smallDiagram F) ⟶ NDelta.{u} n :=
  Export.relativeNerve.proj _ ≫ (nDeltaIso n).hom

/-- The map over the base given by an algebra in the sense of the proofs. -/
def algebraMap (A : EnAlgebra F) : NDelta.{u} n ⟶ Export.relativeNerve (smallDiagram F) :=
  (nDeltaIso n).inv ≫ (smallNerveIso _).inv ≫ sectionMap A.1

/-- The coCartesian edges over the official base are those over the nerve. -/
theorem isCoCartesianEdge_deltaProj_iff {e : (Export.relativeNerve (smallDiagram F)) _⦋1⦌} :
    IsCoCartesianEdge (deltaProj F) e ↔ IsCoCartesianEdge (Export.relativeNerve.proj _) e := by
  refine ⟨fun h => ?_, Monadicity.isCoCartesianEdge_comp_iso _⟩
  have := Monadicity.isCoCartesianEdge_comp_iso (nDeltaIso n).inv h
  rwa [deltaProj, Category.assoc, Iso.hom_inv_id, Category.comp_id] at this

/-- An algebra in the sense of the proofs is an official algebra. -/
theorem isDeltaAlg_algebraMap (hF : ∀ c, Quasicategory (F.obj c)) (A : EnAlgebra F) :
    IsDeltaAlg (𝟙 (NDelta.{u} n)) (deltaProj F) (algebraMap A) := by
  refine ⟨rfl, fun e _ he => isCoCartesianEdge_deltaProj_iff.2 ?_⟩
  refine (isCoCartesianEdge_sectionMap_iff hF A.1 _).2 (A.2 _ ?_ ?_)
  · exact isStronglyCocartesian_id _
  · exact (DeltaN.isInert_iff_multiSimplex _).1 he

/-- Different algebras give different maps. -/
theorem algebraMap_injective : Function.Injective (algebraMap (F := F)) := fun _ _ h =>
  Subtype.ext (sectionMap_injective ((cancel_epi _).1 ((cancel_epi _).1 h)))

/-- Every official algebra is given by an algebra in the sense of the proofs. -/
theorem exists_algebraMap_eq (hF : ∀ c, Quasicategory (F.obj c))
    {B : NDelta.{u} n ⟶ Export.relativeNerve (smallDiagram F)}
    (hB : IsDeltaAlg (𝟙 (NDelta.{u} n)) (deltaProj F) B) : ∃ A : EnAlgebra F, algebraMap A = B := by
  obtain ⟨s, hs⟩ := exists_sectionMap_eq (p := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ)) (F := F)
    ((smallNerveIso _).hom ≫ (nDeltaIso n).hom ≫ B) (by
      have h : B ≫ Export.relativeNerve.proj _ = (nDeltaIso n).inv :=
        (Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans hB.1)
      rw [Category.assoc, Category.assoc, h, Iso.hom_inv_id, Category.comp_id]
      rfl)
  refine ⟨⟨s, fun e _ he => ?_⟩, ?_⟩
  · refine (isCoCartesianEdge_sectionMap_iff hF s e).1 ?_
    rw [hs]
    refine isCoCartesianEdge_deltaProj_iff.1 (hB.2 _ (isCoCartesianEdge_id _) ?_)
    exact (DeltaN.isInert_iff_multiSimplex _).2 he
  · change (nDeltaIso n).inv ≫ (smallNerveIso _).inv ≫ sectionMap s = B
    rw [hs, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]

/-- **The algebras of the proofs are the official ones.** -/
def enAlgebraEquiv (hF : ∀ c, Quasicategory (F.obj c)) :
    EnAlgebra F ≃ {B : NDelta.{u} n ⟶ Export.relativeNerve (smallDiagram F) //
      IsDeltaAlg (𝟙 (NDelta.{u} n)) (deltaProj F) B} :=
  Equiv.ofBijective (fun A => ⟨algebraMap A, isDeltaAlg_algebraMap hF A⟩)
    ⟨fun _ _ h => algebraMap_injective (congrArg Subtype.val h), fun B =>
      (exists_algebraMap_eq hF B.2).imp fun _ h => Subtype.ext h⟩

end Published2.Links.HigherCategory
