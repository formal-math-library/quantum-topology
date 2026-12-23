import Canon.Lemmas.InfinityCat.HochschildTrace.Trivial
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionAlgebra
import Canon.Lemmas.InfinityCat.TraceFunctor.Elements

/-!
# Truth values and constant functors

The truth values with conjunction are a commutative algebra of presentable infinity-categories.  The
conjunction of two truth values is not a constant functor.  A constant functor may come from a map
of everything that the cone of the trace classifies which is the identity over the apex, if it need
not invert coCartesian edges.

## Main results

* `InfinityCat.TrivialTrace.const_ne_all`
* `InfinityCat.TrivialTrace.exists_supported`
-/

open CategoryTheory SSet Simplicial Limits Opposite
open InfinityCat.Conjunction (Truth all all_app_zero nerve_hom_ext)

noncomputable section

namespace InfinityCat

/-- A family of one infinity-category is the infinity-category. -/
theorem isIso_piSSetProj (X : SSet.{0}) : IsIso (piSSetProj (X := fun _ : Fin 1 ↦ X) 0) :=
  ⟨piSSetLift fun _ ↦ 𝟙 _, piSSet_hom_ext fun k ↦ by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [Category.assoc, piSSetLift_proj, Category.comp_id, Category.id_comp], piSSetLift_proj _ _⟩

namespace TrivialTrace

/-- Conjunction is not constant. -/
theorem const_ne_all (t : (nerve Truth.{0}) _⦋0⦌) :
    SSet.const t ≠ all.{0} (ι := Fin 2) := by
  intro h
  have key (b : Bool) : (nerveEquiv t).down = true ↔ b = true := by
    let v : (piSSet fun _ : Fin 2 ↦ nerve Truth.{0}) _⦋0⦌ := fun _ ↦ nerveEquiv.symm ⟨b⟩
    have e := (const_app_vertex t v).symm.trans (congrArg (fun φ ↦ φ.app (op ⦋0⦌) v) h)
    rw [e]
    exact (all_app_zero v).trans ⟨fun h ↦ h 0, fun h _ ↦ h⟩
  exact absurd ((key false).1 ((key true).2 rfl)) (by decide)

/-- The infinity-categories of the cone of the trace: families of truth values. -/
abbrev truthCone :
    SSet.uliftFunctor.{1, 0}.obj (nerve (Join (DeltaN.{0} 1)ᵒᵖ (Fin 1))) ⟶ CatInfty.{0} :=
  liftedNerveMap (Join.mapPair (DeltaN.changeUniverse 1) (𝟭 (Fin 1))) ≫
    (nerveMap cone ≫ Conjunction.sectionMap.{0, 0}) ≫ PrLTensor.inclusion ≫ CatInftyTimes.product

/-- The one truth value over the apex. -/
def apexProj : (CatInfty.obj (truthCone.app _ ⟨nerveEquiv.symm (Join.right 0)⟩)).obj ⟶
    nerve Truth.{0} :=
  piSSetProj (X := fun _ : Fin 1 ↦ nerve Truth.{0}) 0

/-- The truth value that is true at the apex of a cone only. -/
def apexTruth (J : Type) [Category.{0} J] : Join J (Fin 1) ⥤ Truth.{0} where
  obj x := match x with
    | .left _ => ⟨false⟩
    | .right _ => ⟨true⟩
  map {x y} f := homOfLE (match x, y, f with
    | .left _, _, _ => Bool.false_le _
    | .right _, .right _, _ => le_rfl
    | .right _, .left _, f => (Join.false_of_right_to_left f).elim)

/-- **A map that does not invert coCartesian edges**: it is the identity over the apex, and makes
everything away from the apex false. -/
theorem exists_supported :
    ∃ R : catElements truthCone ⟶ nerve Truth.{0},
      IsEquivalence (catElements.inclusion _ (nerveEquiv.symm (Join.right 0)) ≫ R) ∧
        elementsPull CatObj.forget (nerveMap (Join.inclLeft _ _)) truthCone ≫ R =
          SSet.const (nerveEquiv.symm ⟨false⟩) := by
  obtain ⟨R, -, hR⟩ := exists_apexRetraction_of_isTerminal (p := truthCone)
    (isTerminalRightZero (DeltaN.{0} 1)ᵒᵖ)
  let R' : catElements truthCone ⟶ nerve Truth.{0} :=
    piSSetLift ![R ≫ apexProj, catElements.proj _ ≫ nerveMap (apexTruth _)] ≫ all
  have hR' (v : (catElements truthCone) _⦋0⦌) : (nerveEquiv (R'.app _ v)).down = true ↔
      (nerveEquiv ((R ≫ apexProj).app _ v)).down = true ∧
        ((apexTruth _).obj (nerveEquiv ((catElements.proj _).app _ v))).down = true :=
    (all_app_zero _).trans Fin.forall_fin_two
  have e := eq_of_areNaturallyEquivalent_nerve (J := Truth.{0}) (fun x y i ↦
    le_antisymm (leOfHom i.hom) (leOfHom i.inv)) (hR.comp_right apexProj)
  have h₁ : catElements.inclusion truthCone (nerveEquiv.symm (Join.right 0)) ≫ R' =
      apexProj := nerve_hom_ext fun v ↦ nerveEquiv.injective (ULift.ext _ _ (Bool.eq_iff_iff.2
        ((hR' _).trans ((and_iff_left rfl).trans
          (congrArg (fun φ ↦ (nerveEquiv (φ.app (op ⦋0⦌) v)).down = true) e).to_iff))))
  refine ⟨R', ?_, nerve_hom_ext fun v ↦ nerveEquiv.injective (ULift.ext _ _
    (Bool.eq_false_iff.2 fun h ↦ Bool.false_ne_true ((hR' _).1 h).2))⟩
  rw [h₁]
  have : IsIso apexProj := isIso_piSSetProj _
  have := (CatInfty.obj (truthCone.app (op ⦋0⦌) ⟨nerveEquiv.symm (Join.right 0)⟩)).property
  exact isEquivalence_of_isIso apexProj

end TrivialTrace

end InfinityCat
