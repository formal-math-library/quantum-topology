/-
The bidegrees in which the foams from the identity web to a complex of webs have homology.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.ShiftedHoms
import Canon.Lemmas.FoamCategories.Sl2.TrivialDegrees
import Canon.Lemmas.FoamCategories.Sl2.WebNonzero
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.SingleHomology

/-!
# The bidegrees of a complex of webs

For labels `0` and `2` the identity web multiplied by `q ^ k` in homological degree `h` has foams
from the identity web in the bidegree `(h, k)` alone. So two complexes that are sums of such webs in
different bidegrees are not homotopy equivalent.

* `FurtherTheory.ShiftedHoms.HasHoms`: the foams from the identity web have homology in a bidegree.
* `FurtherTheory.ShiftedHoms.hasHoms_congr`: homotopy equivalent complexes have the same bidegrees.
* `FurtherTheory.ShiftedHoms.hasHoms_shift`, `FurtherTheory.ShiftedHoms.hasHoms_translate`: the
  bidegrees of moved complexes.
* `FurtherTheory.ShiftedHoms.hasHoms_biprod`, `FurtherTheory.ShiftedHoms.hasHoms_single`: the
  bidegrees of sums and of shifted identity webs.
-/

open CategoryTheory Bicategory Limits PresentedBicategory
open FoamCat FoamCat.Sl2

noncomputable section

namespace FurtherTheory.ShiftedHoms

variable {m : ℕ} {ℓ : Labels m}

/-- The foams of degree `k` from the identity web to a complex have homology in degree `h`. -/
def HasHoms (K : CochainComplex (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ℤ) (h k : ℤ) :
    Prop :=
  ¬ IsZero (homology ℓ K h k)

variable {K L : CochainComplex (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ℤ} {h k : ℤ}

/-- Homotopy equivalent complexes have homology in the same bidegrees. -/
theorem hasHoms_congr (e : HomotopyEquiv K L) : HasHoms K h k ↔ HasHoms L h k :=
  not_congr (((homs ℓ k).mapHomotopyEquiv e).toHomologyIso h).isZero_iff

/-- The bidegrees of a complex in other degrees. -/
theorem hasHoms_shift {s : ℤ} : HasHoms ((shiftFunctor _ s).obj K) h k ↔ HasHoms K (h + s) k :=
  not_congr (homologyShiftIso ℓ K rfl k).isZero_iff

/-- The bidegrees of a translated complex. -/
theorem hasHoms_translate {t : ℤ} :
    HasHoms (((translate _ _ t).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) h k ↔
      HasHoms K h (k + t) :=
  not_congr (homologyTranslateIso ℓ K h rfl).isZero_iff

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts in
/-- The bidegrees of a sum. -/
theorem hasHoms_biprod : HasHoms (K ⊞ L) h k ↔ HasHoms K h k ∨ HasHoms L h k := by
  let F := (homs ℓ k).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ) h
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  have e : IsZero (F.obj (K ⊞ L)) ↔ IsZero (F.obj K) ∧ IsZero (F.obj L) :=
    (F.mapBiprod K L).isZero_iff.trans (biprod_isZero_iff _ _)
  exact (not_congr e).trans not_and_or

/-- There are foams of degree `k` from the identity web to a shift of it only if `k` is the shift.
-/
theorem isZero_homs_iff (hℓ : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {t : ℤ} :
    IsZero ((homs ℓ k).obj (FoamZero.web [] t rfl)) ↔ k ≠ -t := by
  constructor
  · rintro hz rfl
    have hs : Subsingleton ((FoamZero.web [] (- -t) rfl : FoamZero.obj m (some ℓ) ⟶
        FoamZero.obj m (some ℓ)) ⟶ FoamZero.web [] t rfl) := AddCommGrpCat.subsingleton_of_isZero hz
    rw [neg_neg] at hs
    exact not_isZero_web (t := t) (h := rfl) (fun h1 =>
      Colouring.smul_one_notMem_relationsZero (ℓ := ℓ)
        (fun j hj => by rcases hℓ j with h | h <;> simp [h] at hj)
        (fun c hc => bottom_of_mem_foamCells hc) one_ne_zero (by rwa [one_smul]))
      ((IsZero.iff_id_eq_zero _).2 (hs.elim _ _))
  · intro hk
    have h0 : ∀ f : (FoamZero.web [] (-k) rfl : FoamZero.obj m (some ℓ) ⟶
        FoamZero.obj m (some ℓ)) ⟶ FoamZero.web [] t rfl, f = 0 := fun f => by
      obtain ⟨c, hc, rfl⟩ := exists_webHom f
      have h := mem_zeroIdeal_of_degree_ne hℓ (by omega) hc.1 hc.2
      exact (webHom_eq_iff.2 (by rwa [sub_zero])).trans webHom_zero
    exact @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun f g => (h0 f).trans (h0 g).symm⟩

/-- The bidegree of a shifted identity web. -/
theorem hasHoms_single [HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ))]
    (hℓ : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {p t : ℤ} :
    HasHoms ((HomologicalComplex.single (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ))
      (ComplexShape.up ℤ) p).obj (FoamZero.web [] t rfl)) h k ↔ h = p ∧ k = -t := by
  have e := (HomologicalComplex.homologyFunctor _ _ h).mapIso
    ((HomologicalComplex.singleMapHomologicalComplex (homs ℓ k) (ComplexShape.up ℤ) p).app
      (FoamZero.web [] t rfl))
  refine (not_congr e.isZero_iff).trans ?_
  by_cases hp : h = p
  · subst hp
    refine (not_congr ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) h
      ((homs ℓ k).obj (FoamZero.web [] t rfl))).isZero_iff.trans (isZero_homs_iff hℓ))).trans ?_
    simp
  · simp only [hp, false_and, iff_false, not_not]
    exact HomologicalComplex.isZero_single_obj_homology _ _ _ _ hp

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts in
/-- The bidegrees of a sum of four shifted identity webs. -/
theorem hasHoms_four [HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ))]
    (hℓ : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {p₁ p₂ p₃ p₄ t₁ t₂ t₃ t₄ : ℤ} :
    let X p t := (HomologicalComplex.single (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ))
      (ComplexShape.up ℤ) p).obj (FoamZero.web [] t rfl)
    HasHoms ((X p₁ t₁ ⊞ X p₂ t₂) ⊞ (X p₃ t₃ ⊞ X p₄ t₄)) h k ↔
      ((h = p₁ ∧ k = -t₁) ∨ (h = p₂ ∧ k = -t₂)) ∨ (h = p₃ ∧ k = -t₃) ∨ (h = p₄ ∧ k = -t₄) :=
  hasHoms_biprod.trans (or_congr
    (hasHoms_biprod.trans (or_congr (hasHoms_single hℓ) (hasHoms_single hℓ)))
    (hasHoms_biprod.trans (or_congr (hasHoms_single hℓ) (hasHoms_single hℓ))))

end FurtherTheory.ShiftedHoms

end
