import Canon.HigherCat.FullyDualizablePart
import Canon.Lemmas.CobordismLow.ObjectPart
import Canon.Lemmas.FurtherTheory.FusionLoops.Marked.Full
import Canon.Lemmas.HigherCat.DeloopingSegal

/-!
# Fully dualizable sub-3-categories

A fully dualizable sub-3-category of a symmetric monoidal 3-category includes each of its levels as
a union of path components. So it is a monomorphism, and a functor of symmetric monoidal
3-categories factors through it as soon as the images of the cells lie in it. When the levels of the
3-category are discrete, every monomorphism from a 3-category with duals is such an inclusion.

## Main results

* `HigherCat.IsFullyDualizablePart.IsSubcategory.mono`
* `HigherCat.IsFullyDualizablePart.IsSubcategory.exists_comp_eq`
* `HigherCat.IsFullyDualizablePart.isSubcategory_of_mono`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace HigherCat

open CobordismLow.DualLink (IsComponentInclusion)

/-- An injective map into a discrete space includes a union of path components. -/
theorem isPathComponentInclusion_of_mono {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f]
    (hY : ∀ (k : ℕ) (v : ⦋0⦌ ⟶ ⦋k⦌), Function.Injective (Y.map v.op)) :
    CobordismLurie.IsPathComponentInclusion f := by
  refine ⟨fun l => (mono_iff_injective _).1 inferInstance, fun {k} s v ⟨a, ha⟩ => ?_⟩
  let p : ⦋k⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋k⦌ ⦋0⦌ 0
  refine ⟨X.map p.op a, hY k v ?_⟩
  rw [← NatTrans.naturality_apply, ← Functor.map_comp_apply, ← op_comp,
    Subsingleton.elim (v ≫ p) (𝟙 _), op_id, X.map_id]
  exact ha

namespace IsFullyDualizablePart

variable {A D B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3} {ι : D ⟶ A}

/-- The levels of a fully dualizable sub-3-category are component inclusions. -/
theorem IsSubcategory.isComponentInclusion (h : IsSubcategory ι) (m : SegalGamma)
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) : IsComponentInclusion ((ι.app m).app K) :=
  ⟨(h.1 m K).1, (h.1 m K).2⟩

/-- A fully dualizable sub-3-category is a monomorphism. -/
theorem IsSubcategory.mono (h : IsSubcategory ι) : Mono ι := by
  have : ∀ m, Mono (ι.app m) := fun m =>
    have : ∀ K, Mono ((ι.app m).app K) := fun K => (h.isComponentInclusion m K).mono
    NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- A symmetric monoidal 3-category with duals is a fully dualizable sub-3-category of itself. -/
theorem isSubcategory_id (hA : HasDuals A) : IsSubcategory (𝟙 A) :=
  ⟨fun _ _ => ⟨fun _ => Function.injective_id, fun s _ _ => ⟨s, rfl⟩⟩, hA⟩

/-- A natural map whose vertices lie in a fully dualizable sub-3-category factors through it. -/
theorem IsSubcategory.exists_comp_eq (h : IsSubcategory ι) (F : B ⟶ A)
    (hF : ∀ m K b, ((F.app m).app K).app (op ⦋0⦌) b ∈
      Set.range (((ι.app m).app K).app (op ⦋0⦌))) : ∃ κ : B ⟶ D, κ ≫ ι = F :=
  CobordismLow.DualLink.exists_hom_lift h.isComponentInclusion F hF

/-- Cells of a fully dualizable sub-3-category in one path component of the whole lie in one path
component of the sub-3-category. -/
theorem IsSubcategory.π₀_mk_eq (h : IsSubcategory ι) (hA : IsSymmetricMonoidalComplete A)
    {m : SegalGamma} {K : (Fin 3 → SimplexCategory)ᵒᵖ} {x y : ((D.obj m).obj K) _⦋0⦌}
    (e : SSet.π₀.mk (((ι.app m).app K).app (op ⦋0⦌) x) =
      SSet.π₀.mk (((ι.app m).app K).app (op ⦋0⦌) y)) : SSet.π₀.mk x = SSet.π₀.mk y := by
  have : SSet.KanComplex ((A.obj m).obj K) := (hA.2 m).2.1 K.unop
  refine FurtherTheory.FusionLoops.CobordismLow.DimensionTwo.DualPart.injective_mapπ₀_of_componentInclusion
    (h.isComponentInclusion m K) ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, e]

/-- A fully dualizable sub-3-category of a symmetric monoidal 3-category holds all cells over
`⟨0⟩`. -/
theorem IsSubcategory.exists_app_zero_eq (h : IsSubcategory ι) (hA : IsSymmetricMonoidal A)
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) (v : ((A.obj (0 : ℕ)).obj K) _⦋0⦌) :
    ∃ u, ((ι.app (0 : ℕ)).app K).app (op ⦋0⦌) u = v := by
  obtain ⟨p, -⟩ := (h.2.1.1.isWeakEquivalence_toUnit_obj_zero K).bijective_mapπ₀.2
    (SSet.π₀.mk (PUnit.unit : (𝟙_ SSet.{u}) _⦋0⦌))
  obtain ⟨u, -⟩ := p.mk_surjective
  refine ((h.isComponentInclusion (0 : ℕ) K).mem_range_of_π₀_eq
    ((hA.isWeakEquivalence_toUnit_obj_zero K).bijective_mapπ₀.1 ?_)).1 ⟨u, rfl⟩
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  rfl

/-- In a symmetric monoidal 3-category with discrete levels, every monomorphism from one that has
duals is a fully dualizable sub-3-category. -/
theorem isSubcategory_of_mono (ι : D ⟶ A) [Mono ι]
    (hA : ∀ m K (k : ℕ) (v : ⦋0⦌ ⟶ ⦋k⦌), Function.Injective (((A.obj m).obj K).map v.op))
    (hD : HasDuals D) : IsSubcategory ι := by
  have : ∀ m, Mono (ι.app m) := (NatTrans.mono_iff_mono_app ι).1 inferInstance
  have : ∀ m K, Mono ((ι.app m).app K) := fun m => (NatTrans.mono_iff_mono_app _).1 inferInstance
  exact ⟨fun m K => isPathComponentInclusion_of_mono _ (hA m K), hD⟩

end IsFullyDualizablePart

end HigherCat
