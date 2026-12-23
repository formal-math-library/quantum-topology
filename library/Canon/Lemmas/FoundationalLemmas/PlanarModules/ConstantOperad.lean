import Canon.AlgebraicTopology.Quasicategory.Enriched.Lurie.Module
import Canon.Lemmas.FoundationalLemmas.PlanarModules.RightModuleCategory

/-!
# Right modules and the inert maps onto `[0]`

The product of `Δᵒᵖ` with the two-element chain is a generalized non-symmetric ∞-operad. Over
`Δᵒᵖ` it receives a functor from `RM` that takes the value `1` at the module object `(0)` over
`[0]` and `0` at every other object, and so sends the inert morphism `(0, 1) → (0)` to a
morphism from `0` to `1`. It is a witness that the inert maps onto `[0]` cannot be left out of
the condition on a right module.

## Main results

* `FoundationalLemmas.PlanarModules.isGeneralizedNonSymmetricOperad_chainProj`
* `FoundationalLemmas.PlanarModules.lastPlaceFunctor`, `modulePointHom`
-/

open CategoryTheory Limits Simplicial Opposite SimplexCategory

noncomputable section

namespace FoundationalLemmas.PlanarModules

open InfinityCat (OrderedElements)

/-- The constant functor at the two-element chain. -/
abbrev chainFunctor : SimplexCategoryᵒᵖ ⥤ PartOrd.{0} :=
  (CategoryTheory.Functor.const _).obj (PartOrd.of (Fin 2))

/-- The projection to `N(Δᵒᵖ)` of the product of `Δᵒᵖ` with the two-element chain. -/
abbrev chainProj : liftedNerve (OrderedElements chainFunctor) ⟶ SSet.deltaOpNerve.{0} :=
  elementsProj chainFunctor

/-- Any two objects of `G_{[n]/}` have the same value in a compatible family of a constant
functor. -/
theorem gluesFamilies_chainFunctor : GluesFamilies chainFunctor := by
  intro n y hy
  have hend : ∀ (j : Fin n) (e : Fin 2) (i : Fin (n + 1)), (i : ℕ) = (j : ℕ) + e →
      y (cellObj j) = y (placeObj i) := fun j e i h => hy _ _ (endHom j e i h)
  have hplace : ∀ i : Fin (n + 1), y (placeObj i) = y (placeObj 0) := fun i => by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih => exact ((hend j 1 j.succ rfl).symm.trans (hend j 0 j.castSucc rfl)).trans ih
  refine ⟨y (placeObj 0), fun k => ?_⟩
  obtain ⟨⟨⟨⟩⟩, ⟨⟨⟨b⟩⟩, hb⟩, ⟨w, hw⟩⟩ := k
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = ⦋m⦌ := ⟨b.len, rfl⟩
  obtain ⟨c, hc⟩ := hw
  have hlast : c + m < n + 1 :=
    lt_of_eq_of_lt (hc (Fin.last m)).symm (w.unop.toOrderHom (Fin.last m)).isLt
  obtain rfl | rfl : m = 0 ∨ m = 1 := by
    have h : m ≤ 1 := hb
    omega
  · obtain rfl : w = (SimplexCategory.const ⦋0⦌ ⦋n⦌ ⟨c, by omega⟩).op :=
      Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l =>
        Fin.ext ((hc l).trans (by fin_cases l; rfl)))))
    exact (hplace ⟨c, by omega⟩).symm
  · obtain rfl : w = (SimplexCategory.mkOfSucc (⟨c, by omega⟩ : Fin n)).op :=
      Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l =>
        Fin.ext ((hc l).trans (by fin_cases l <;> rfl)))))
    exact ((hend ⟨c, by omega⟩ 0 ⟨c, by omega⟩ rfl).trans (hplace _)).symm

/-- The product of `Δᵒᵖ` with the two-element chain is a generalized non-symmetric ∞-operad. -/
theorem isGeneralizedNonSymmetricOperad_chainProj :
    SSet.IsGeneralizedNonSymmetricOperad chainProj :=
  isGeneralizedNonSymmetricOperad_elementsProj (fun _ _ _ h => h (placeObj 0))
    gluesFamilies_chainFunctor

/-- The functor from `RM` with the value `1` at the module object `(0)` and `0` elsewhere: the
value at an object is `1` exactly when its last entry is `0`. -/
def lastPlaceFunctor : SSet.PlanarRM ⥤ OrderedElements chainFunctor where
  obj X := ⟨X.obj.1, Fin.rev (places X.obj (Fin.last _))⟩
  map {X Y} f := ⟨f.hom.1, by
    change Fin.rev (places X.obj (Fin.last _)) ≤ Fin.rev (places Y.obj (Fin.last _))
    rw [Fin.rev_le_rev, ← places_comp f.hom]
    exact (places X.obj).monotone (Fin.le_last _)⟩

/-- The module object `(0)` over `[0]`. -/
def modulePointObj : SSet.PlanarRM :=
  ⟨Functor.elementsMk (Δ[1] : SSet.{0}) (op ⦋0⦌) (SSet.stdSimplex.const 1 0 _), by
    unfold SSet.IsPlanarRMObject; decide⟩

/-- The inert morphism `(0, 1) → (0)` of `RM`. -/
def modulePointHom : moduleObj ⟶ modulePointObj :=
  ObjectProperty.homMk (CategoryOfElements.homMk _ _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
    (SSet.stdSimplex.ext _ _ (by decide)))

end FoundationalLemmas.PlanarModules
