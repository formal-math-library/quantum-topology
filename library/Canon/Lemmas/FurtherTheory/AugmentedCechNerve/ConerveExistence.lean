import Canon.InfinityCat.AugmentedCechNerve
import Canon.Lemmas.FurtherTheory.AugmentedCechNerve.PowerFunctorExistence
import Canon.Lemmas.FoundationalLemmas.CatInftyStar.EquivalenceInvariance
import Canon.Lemmas.InfinityCat.AltSliceOpposite
import Canon.Lemmas.InfinityCat.AugmentedReverse
import Canon.Lemmas.InfinityCat.CommutativeModules.UnderlyingColimits
import Canon.Lemmas.InfinityCat.CompactObjects.CompactVertices
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Čech conerves exist where slices have finite coproducts

A morphism `f : a ⟶ b` of a quasicategory has an augmented Čech conerve as soon as the slice under
`a` has finite coproducts: the opposite slice then has a power functor of `f`.  The slice under an
initial object has the colimits of the quasicategory.

## Main results

* `FurtherTheory.AugmentedCechNerve.exists_isAugmentedCechConerve`: conerves.
* `FurtherTheory.AugmentedCechNerve.hasColimitsOfShape_altSlice`: slices under initial objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

noncomputable section

namespace FurtherTheory.AugmentedCechNerve

variable {C : SSet.{u}}

/-- An augmented simplicial object of an opposite is the opposite of an augmented cosimplicial
object. -/
theorem exists_oppositeAugmentedObject_eq
    (X : nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) ⟶ C.op) :
    ∃ Y : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C, oppositeAugmentedObject Y = X := by
  refine ⟨augmentedReverse ≫ opFunctor.map X ≫ opFunctorCompOpFunctorIso.hom.app C, ?_⟩
  ext m σ
  have h : ∀ {a b a' b' : Fin (m.unop.len + 1)} (f : a ⟶ b) (f' : a' ⟶ b'), a = a' → b = b' →
      HEq ((σ : ComposableArrows _ m.unop.len).map f) (σ.map f') := by
    rintro _ _ _ _ f f' rfl rfl
    rw [Subsingleton.elim f f']
  exact congrArg (X.app m) (CategoryTheory.Functor.hext (fun i => congrArg σ.obj (Fin.rev_rev i))
    fun i j g => h _ g (Fin.rev_rev i) (Fin.rev_rev j))

/-- **Morphisms have augmented Čech conerves where the slice under their source has finite
coproducts.** -/
theorem exists_isAugmentedCechConerve [Quasicategory C] {a b : C _⦋0⦌} (f : SSet.Edge a b)
    (h : ∀ n : ℕ, InfinityCat.HasColimitsOfShape (nerve (Discrete (ULift.{u} (Fin n))))
      (altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C))) :
    ∃ X, IsAugmentedCechConerve f X := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  let d : C.op _⦋0⦌ := opObjEquiv.symm a
  have := quasicategory_altSliceOver d
  let U : SSet.{u} := altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)
  let τ : U.op ⟶ altSliceOver (yonedaEquiv.symm d) := altSlice.toOverOp a
  let φ : U ≅ (altSliceOver (yonedaEquiv.symm d)).op :=
    (opFunctorCompOpFunctorIso.{u}.app U).symm ≪≫ opFunctor.mapIso (asIso τ)
  obtain ⟨F, hF⟩ := exists_isPowerFunctor (fun n => hasColimitsOfShape_of_isIso φ.hom (h n))
    (altSliceOver.coneVertex d (opEdge f).edge (opEdge f).tgt_eq)
  obtain ⟨X, hX⟩ := exists_oppositeAugmentedObject_eq
    (augmentedSimplicialPower F ≫ altSliceOver.forget (yonedaEquiv.symm d))
  exact ⟨X, F, hF, hX ▸ areNaturallyEquivalent_refl _⟩

/-- **The slice under an initial object has the colimits of the quasicategory.** -/
theorem hasColimitsOfShape_altSlice [Quasicategory C] {K : SSet.{u}} {a : C _⦋0⦌}
    (ha : IsStronglyInitial a) (hC : InfinityCat.HasColimitsOfShape K C) :
    InfinityCat.HasColimitsOfShape K (altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)) := by
  have hπ := HomInitial.trivialFibrations_forget ha.isHomInitial
  have := quasicategory_of_trivialFibrations hπ
  intro p
  obtain ⟨c, hc⟩ := (FoundationalLemmas.exists_isColimitCocone_iff_of_trivialFibration hπ K).2
    (fun q => by
      obtain ⟨h, x, rfl, hh⟩ := hC q
      obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
      rw [← hc, ← hx] at hh
      exact ⟨c, hh.sset⟩) p
  exact ⟨coconeCylinder c, coconeApex c, ι₀_coconeCylinder c, isColimitCocone_of_sset hc⟩

end FurtherTheory.AugmentedCechNerve
