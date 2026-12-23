/-
Tuples of open subsets and the ∞-operad of open subsets.
-/
import Canon.FactorizationHomology.OpenFamilies
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.DiscsAndOpens

/-!
# Maps of tuples of opens are the edges of the ∞-operad of opens

## Main results

* `Published3.Links.OpenTuples.isIncluded_iff`: a map of pointed finite sets is a map of tuples of
  opens when an edge of the ∞-operad of opens lies over it.
-/

open CategoryTheory Opposite Simplicial SSet FactorizationHomology

namespace Published3.Links.OpenTuples

variable {X : Type} [TopologicalSpace X]

/-- A tuple of opens as a finite family of opens. -/
def toFam (U : Canon.OpenTuple X) : OpenFam X := ⟨U.index.card, U.member⟩

/-- The maps of tuples are the morphisms of families. -/
theorem isIncluded_iff_isHom (U V : Canon.OpenTuple X) (f : U.index ⟶ V.index) :
    U.IsIncluded V f ↔ OpenFam.IsHom (toFam U) (toFam V) f.toFun := by
  refine and_congr Iff.rfl ⟨fun h a a' b ha ha' hne => ?_, fun h a a' b hne ha ha' => ?_⟩
  · exact TopologicalSpace.Opens.coe_disjoint.2 (h a a' b hne ha ha')
  · exact TopologicalSpace.Opens.coe_disjoint.1 (h a a' b ha ha' hne)

/-- Arrows with the same ends that are equal as chains of length one are equal. -/
theorem mk₁_injective {C : Type*} [Category C] {x y : C} :
    Function.Injective (ComposableArrows.mk₁ : (x ⟶ y) → ComposableArrows C 1) := by
  intro f g h
  have h' := Functor.congr_hom h (homOfLE zero_le_one : (0 : Fin 2) ⟶ 1)
  exact h'.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The pointed map under an edge. -/
theorem proj_mk₁ {U V : OpenFam X} (g : U ⟶ V) :
    (OpenFam.proj X).app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
      ComposableArrows.mk₁ ((OpenFam.index X).map g) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A map of pointed finite sets is a map of tuples of opens when there is an edge of the ∞-operad
of opens over it between the two families, which is then unique. -/
theorem isIncluded_iff (U V : Canon.OpenTuple X) (f : U.index ⟶ V.index) :
    U.IsIncluded V f ↔ ∃! g : toFam U ⟶ toFam V,
      (OpenFam.proj X).app (op ⦋1⦌) (ComposableArrows.mk₁ g) = ComposableArrows.mk₁
        (show InfinityCat.FinPtd.of U.index.card ⟶ InfinityCat.FinPtd.of V.index.card from
          f.toFun) := by
  rw [isIncluded_iff_isHom]
  simp only [proj_mk₁]
  constructor
  · intro h
    exact ⟨⟨f.toFun, h⟩, rfl, fun g hg => Subtype.ext (mk₁_injective hg)⟩
  · rintro ⟨g, hg, -⟩
    exact mk₁_injective hg ▸ g.2

end Published3.Links.OpenTuples
