/-
Collapsing columns onto a string with one term more in front.
-/
import Canon.Lemmas.FoamCategories.Invariance.NatComplexes
import Mathlib.Algebra.Homology.Single

/-!
# A collapsed source with one term in front

When a complex `L` that begins in degree zero becomes contractible after one term `E` is put in
front of it, `E` in degree zero is homotopy equivalent to `L` by the new differential
(`FoamCat.natSingleEquiv`).  A cone only depends on the homotopy type of the source
(`FoamCat.nonempty_coneEquiv_of_source`), so the cone of a map out of `L` is homotopy equivalent
to the cone of the map out of `E`, which is the target with `E` in front.

## Main results

* `FoamCat.natSingleEquiv`, `FoamCat.nonempty_coneEquiv_of_source`.
-/

open CategoryTheory Limits HomologicalComplex CochainComplex

noncomputable section

namespace FoamCat

variable {V : Type*} [Category V] [Preadditive V]

/-- A cone only depends on the homotopy type of the source. -/
theorem nonempty_coneEquiv_of_source [HasZeroObject V] [HasBinaryBiproducts V]
    {A B W : CochainComplex V ℤ} (f : HomotopyEquiv A B) (φ : B ⟶ W) :
    Nonempty (HomotopyEquiv (mappingCone (f.hom ≫ φ)) (mappingCone φ)) := by
  let F := mappingCone.trianglehMapOfHomotopy (φ₁ := f.hom ≫ φ) (φ₂ := φ) (a := f.hom) (b := 𝟙 W)
    (Homotopy.ofEq (Category.comp_id _))
  have h₁ : IsIso F.hom₁ := (HomotopyCategory.isoOfHomotopyEquiv f).isIso_hom
  have h₂ : IsIso F.hom₂ := by
    change IsIso ((HomotopyCategory.quotient V (ComplexShape.up ℤ)).map (𝟙 W))
    infer_instance
  have := Pretriangulated.isIso₃_of_isIso₁₂ F
    (HomotopyCategory.mappingCone_triangleh_distinguished _)
    (HomotopyCategory.mappingCone_triangleh_distinguished _) h₁ h₂
  exact ⟨HomotopyCategory.homotopyEquivOfIso (@asIso _ _ _ _ F.hom₃ this)⟩

variable [HasZeroObject V] {Z : V} (hZ : IsZero Z) {X : ℕ → V} (dX : ∀ q, X q ⟶ X (q + 1))
  (hX : ∀ q, dX q ≫ dX (q + 1) = 0) {E : V} (dE : E ⟶ X 0) (hE : dE ≫ dX 0 = 0)

/-- The map of the term in front into a complex that begins in degree zero. -/
def natFromFirst : (single V (ComplexShape.up ℤ) 0).obj E ⟶ natComplex Z dX hX :=
  mkHomFromSingle dE fun p hp => by
    obtain rfl : (0 : ℤ) + 1 = p := hp
    rw [natComplex_d]
    exact hE

omit [HasZeroObject V] in
include hZ in
/-- A map back to the term in front vanishes on the differential into degree zero. -/
theorem natDiff_first (e₀ : X 0 ⟶ E) (p : ℤ) (hp : (ComplexShape.up ℤ).Rel p 0) :
    (natComplex Z dX hX).d p 0 ≫ e₀ = 0 := by
  obtain rfl : p = Int.negSucc 0 := by
    change p + 1 = 0 at hp
    omega
  exact hZ.eq_of_src _ _

/-- The map back to the term in front. -/
def natToFirst (e₀ : X 0 ⟶ E) : natComplex Z dX hX ⟶ (single V (ComplexShape.up ℤ) 0).obj E :=
  mkHomToSingle e₀ (natDiff_first hZ dX hX e₀)

/-- The component in degree zero of the map of the term in front. -/
theorem natFromFirst_f :
    (natFromFirst (Z := Z) dX hX dE hE).f 0 =
      ((singleObjXSelf (ComplexShape.up ℤ) 0 E).hom ≫ dE :
        ((single V (ComplexShape.up ℤ) 0).obj E).X 0 ⟶ X 0) :=
  mkHomFromSingle_f _ _

/-- The component in degree zero of the map back to the term in front. -/
theorem natToFirst_f (e₀ : X 0 ⟶ E) :
    (natToFirst hZ dX hX e₀).f 0 =
      (e₀ ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 E).inv :
        X 0 ⟶ ((single V (ComplexShape.up ℤ) 0).obj E).X 0) :=
  mkHomToSingle_f _ _

/-- **The term in front is homotopy equivalent to the complex** when together they contract. -/
def natSingleEquiv (e₀ : X 0 ⟶ E) (back : ∀ q, X (q + 1) ⟶ X q) (front : dE ≫ e₀ = 𝟙 E)
    (zero : dX 0 ≫ back 0 + e₀ ≫ dE = 𝟙 _)
    (succ : ∀ q, dX (q + 1) ≫ back (q + 1) + back q ≫ dX q = 𝟙 _) :
    HomotopyEquiv ((single V (ComplexShape.up ℤ) 0).obj E) (natComplex Z dX hX) where
  hom := natFromFirst dX hX dE hE
  inv := natToFirst hZ dX hX e₀
  homotopyHomInvId := Homotopy.ofEq (from_single_hom_ext (by
    rw [comp_f, natFromFirst_f, natToFirst_f, id_f]
    exact ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) front).trans (Category.id_comp _))))).trans (Iso.hom_inv_id _)))
  homotopyInvHomId :=
    { hom := natHomotopy Z fun q => -back q
      zero := fun p p' hp => dif_neg hp
      comm := fun p => by
        have e1 : ∀ p, dNext (C := natComplex Z dX hX) (D := natComplex Z dX hX) p
            (natHomotopy Z fun q => -back q) = natDiff Z dX p ≫ natBack Z (fun q => -back q) p :=
          fun p => (dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl)).trans
            (congrArg₂ (· ≫ ·) (natComplex_d dX hX p) (natHomotopy_succ _ p))
        have e2 : ∀ p, prevD (C := natComplex Z dX hX) (D := natComplex Z dX hX) (p + 1)
            (natHomotopy Z fun q => -back q) = natBack Z (fun q => -back q) p ≫ natDiff Z dX p :=
          fun p => (prevD_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl)).trans
            (congrArg₂ (· ≫ ·) (natHomotopy_succ _ p) (natComplex_d dX hX p))
        rw [e1]
        match p with
        | .negSucc n => exact hZ.eq_of_src _ _
        | .ofNat 0 =>
          refine Eq.trans ?_ (congrArg (fun x => _ + x + (𝟙 (natComplex Z dX hX) :
            natComplex Z dX hX ⟶ _).f (Int.ofNat 0)) ((e2 (Int.negSucc 0)).trans zero_comp)).symm
          change (natToFirst hZ dX hX e₀).f 0 ≫ (natFromFirst dX hX dE hE).f 0 =
            (dX 0 ≫ (-back 0) + 0 + 𝟙 (X 0) : X 0 ⟶ X 0)
          rw [natFromFirst_f, natToFirst_f, add_zero, ← zero, Preadditive.comp_neg,
            neg_add_cancel_left]
          exact (Category.assoc _ _ _).trans (congrArg _ (Iso.inv_hom_id_assoc _ _))
        | .ofNat (q + 1) =>
          rw [show prevD (C := natComplex Z dX hX) (D := natComplex Z dX hX) (Int.ofNat (q + 1))
              (natHomotopy Z fun q => -back q) = (-back q) ≫ dX q from e2 (Int.ofNat q), comp_f,
            show (natFromFirst dX hX dE hE).f (Int.ofNat (q + 1)) = 0 from
              (isZero_single_obj_X (ComplexShape.up ℤ) 0 E (Int.ofNat (q + 1))
                (by simp; omega)).eq_of_src _ _, comp_zero]
          change (0 : X (q + 1) ⟶ X (q + 1)) =
            (dX (q + 1) ≫ (-back (q + 1)) + (-back q) ≫ dX q + 𝟙 (X (q + 1)) :
              X (q + 1) ⟶ X (q + 1))
          rw [← succ q, Preadditive.comp_neg, Preadditive.neg_comp]
          abel }

end FoamCat

end
