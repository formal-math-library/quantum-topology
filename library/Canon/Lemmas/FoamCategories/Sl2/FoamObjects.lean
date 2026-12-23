/-
The objects and 1-morphisms of the 2-category of sl_2 foams.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.DotIndependence
import Canon.Lemmas.FoamCategories.Sl2.WebNonzero
import Canon.Lemmas.FoamCategories.Sl2.ZeroObject

/-!
# The objects and 1-morphisms of the 2-category of foams

* `FoamCat.Sl2.FoamZero.obj_bijective_isZero`: the objects are the sequences of labels and a zero
  object.
* `FoamCat.Sl2.FoamZero.isZero_id_obj_iff`: no sequence of labels is a zero object.
* `FoamCat.Sl2.FoamZero.exists_iso_biproduct_web`: the 1-morphisms are the formal sums of shifted
  ladders.
-/

open CategoryTheory CategoryTheory.Limits PresentedBicategory

namespace FoamCat.Sl2

/-- **The objects of the 2-category of foams** are the sequences of labels, each one once, and a
zero object: every 1-morphism to it or from it is zero. -/
theorem FoamZero.obj_bijective_isZero (m : ℕ) : Function.Bijective (FoamZero.obj m) ∧
    ∀ x : Option (Labels m), (∀ f : FoamZero.obj m x ⟶ FoamZero.obj m none, IsZero f) ∧
      ∀ f : FoamZero.obj m none ⟶ FoamZero.obj m x, IsZero f := by
  have h : ∀ (y : Option (Labels m)) (f : FoamZero.obj m y ⟶ FoamZero.obj m none), IsZero f :=
    fun _ f => isZero_formalSum_of_act_eq_none (R := relationsZero)
      (fun _ _ _ _ h => Or.inl h) f rfl
  let l (a : FoamZero m) : Option (Labels m) :=
    (Bicategory.FormalSums.as (C := Bicategory.Shifted (FoamZeroDiagrams m)) a).as.as
  refine ⟨⟨fun _ _ h => congrArg l h, fun a => ⟨l a, rfl⟩⟩, fun x => ⟨h x, fun f => ?_⟩⟩
  rcases x with _ | ℓ
  · exact h none f
  · refine (IsZero.iff_id_eq_zero _).2 (funext fun i => ?_)
    have e : none = some ℓ := (wordAct_none _).symm.trans (f.X i).hom.2
    exact nomatch e

/-- **No sequence of labels is a zero object**: the identity of an object is zero only for the zero
object of the 2-category of foams. -/
theorem FoamZero.isZero_id_obj_iff {m : ℕ} {x : Option (Labels m)} :
    IsZero (𝟙 (FoamZero.obj m x)) ↔ x = none := by
  refine ⟨fun h => ?_, fun h => h ▸ ((FoamZero.obj_bijective_isZero m).2 none).1 _⟩
  rcases x with _ | ℓ
  · rfl
  · exact absurd h (not_isZero_web (t := 0) (u := []) (h := rfl) fun h1 => one_ne_zero
      (FurtherTheory.FreeFoam.eq_zero_of_smul_one_mem_zeroIdeal (a := 1) (by rwa [one_smul])))

/-- **The 1-morphisms of the 2-category of foams** are the finite formal sums of shifted ladders. -/
theorem FoamZero.exists_iso_biproduct_web {m : ℕ} {x y : Option (Labels m)}
    (f : FoamZero.obj m x ⟶ FoamZero.obj m y) : ∃ (ι : Type) (_ : Fintype ι)
      (w : ι → List (Rung m)) (t : ι → ℤ) (h : ∀ i, wordAct Rung.act (w i) x = y),
        Nonempty (f ≅ ⨁ fun i => FoamZero.web (w i) (t i) (h i)) :=
  ⟨f.ι, inferInstance, fun i => (f.X i).1.1, fun i => (f.X i).2, fun i => (f.X i).1.2,
    ⟨f.isoBiproductEmbedding⟩⟩

end FoamCat.Sl2
