/-
The powers of an invertible object of a symmetric monoidal higher category.
-/
import Canon.Lemmas.HigherCat.InvertibleClasses
import Canon.Lemmas.FurtherProofs.WittPowers.Basic
import Canon.Lemmas.FurtherProofs.WittPowers.Family

/-!
# The powers of an invertible object

The path components of the spaces of objects of a symmetric monoidal complete n-fold Segal space
form a special `Γ`-set, the `Γ`-set of a commutative monoid.  An invertible object is a unit of this
monoid, so its powers are the image of a map from the tuples of integers.

## Main results

* `FurtherProofs.WittPowers.exists_tuples_of_isInvertibleObj`: the powers.
-/

open CategoryTheory CobordismGeneral HigherCat Limits NUpleSimplicialSpace Opposite Simplicial

noncomputable section

namespace FurtherProofs.WittPowers

/-- **The powers of an invertible object**, as a map of `Γ`-sets to the path components. -/
theorem exists_tuples_of_isInvertibleObj {n : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hB : IsSymmetricMonoidalComplete B) {w : (B.obj (1 : ℕ)).Obj} (hw : IsInvertibleObj B w) :
    ∃ θ : integerTuples ⟶ coreGamma B ⋙ SSet.π₀Functor,
      θ.app (1 : ℕ) (fun _ => (1 : ℤ)) = (SSet.π₀.mk w : SSet.π₀ (B.obj (1 : ℕ)).core) := by
  have h := bijective_components_objectClasses hB.1
  let _ := GammaSetMonoid.addCommMonoid h
  let S := coreGamma B ⋙ SSet.π₀Functor
  let w' : S.obj (1 : ℕ) := (SSet.π₀.mk w : SSet.π₀ (B.obj (1 : ℕ)).core)
  obtain ⟨u, hu⟩ : IsAddUnit w' := (isInvertibleObj_iff_isAddUnit hB w).1 hw
  let ψ : ℤ →+ S.obj (1 : ℕ) := (AddUnits.coeHom _).comp (zmultiplesHom _ u)
  have hψ : ψ 1 = w' := by simp [ψ, hu]
  have : IsIso (GammaSetMonoid.toGammaSet h) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun m => (isIso_iff_bijective _).2 (h m)
  refine ⟨gammaSet.map (AddCommMonCat.ofHom ψ) ≫ inv (GammaSetMonoid.toGammaSet h), ?_⟩
  have h4 : (GammaSetMonoid.toGammaSet h).app (1 : ℕ) w' = fun _ => ψ 1 := by
    refine funext fun i => ?_
    have h5 : SegalGamma.segalMorphism 1 i = @CategoryStruct.id SegalGamma _ (1 : ℕ) :=
      GammaHom.ext_succ fun j => by
        fin_cases i
        fin_cases j
        rfl
    show S.map (SegalGamma.segalMorphism 1 i) w' = ψ 1
    rw [h5, S.map_id, hψ]
    rfl
  have h5 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (IsIso.hom_inv_id (GammaSetMonoid.toGammaSet h)) (1 : ℕ)) w'
  exact (congrArg ((inv (GammaSetMonoid.toGammaSet h)).app (1 : ℕ)) h4.symm).trans h5

end FurtherProofs.WittPowers
