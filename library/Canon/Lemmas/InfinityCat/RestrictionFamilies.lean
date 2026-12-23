import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.PresentableTensor.FullParts
import Canon.Lemmas.InfinityCat.RestrictionWhisker

/-!
# Restriction equivalences in families

Let `P` be a class of functors `A ⟶ E` on which restriction along `j : X ⟶ A`, or evaluation at an
object of `A`, is an equivalence.  Then the same holds for functors of two variables `Y × A ⟶ E`
all of whose rows lie in `P`, for every simplicial set `Y`: currying turns them into families of
members of `P` indexed by `Y`.  For spectra, with `P` the colimit-preserving functors and
evaluation at the sphere, this says that a functor that is linear in a spectrum variable is
determined by its value at the sphere, with the transformations between two such functors.

See more: Lurie, *Higher algebra*, Corollary 1.4.4.6.

## Main results

* `InfinityCat.exists_isEquivalence_rowFunctors`: restriction along `j`, in families.
* `InfinityCat.exists_isEquivalence_rowFunctors_const`: evaluation at an object, in families.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (pre)

namespace InfinityCat

variable {A X E : SSet.{u}}

/-- The maps of two variables all of whose rows in the second variable lie in `P`. -/
def rowFunctors (P : Set (((ihom A).obj E) _⦋0⦌)) (Y : SSet.{u}) :
    Set (((ihom (Y ⊗ A)).obj E) _⦋0⦌) :=
  {G | ∀ y : Y _⦋0⦌, SSet.diagramVertex (lift (SSet.const y) (𝟙 A) ≫ homOfVertex G) ∈ P}

/-- Currying commutes with restriction in the second variable. -/
theorem pre_comp_curryFunctors (j : X ⟶ A) (Y : SSet.{u}) :
    (pre (Y ◁ j)).app E ≫ curryFunctors Y X E =
      curryFunctors Y A E ≫ (ihom Y).map ((pre j).app E) := by
  rw [← Category.id_comp (curryFunctors Y A E), Category.assoc]
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  refine MonoidalClosed.uncurry_injective ?_
  simp only [curryFunctors, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
    MonoidalClosed.uncurry_eq]
  ext m ⟨x, ⟨y, G⟩⟩
  rfl

/-- Currying followed by evaluation at an object of the second variable is restriction to it. -/
theorem curryFunctors_comp_evalAt (a : A _⦋0⦌) (Y : SSet.{u}) :
    curryFunctors Y A E ≫ (ihom Y).map (SSet.evalAt E a) =
      (pre (lift (𝟙 Y) (SSet.const a))).app E := by
  rw [← Category.id_comp (curryFunctors Y A E), Category.assoc]
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left]
  simp only [MonoidalClosed.uncurry_natural_right, curryFunctors, MonoidalClosed.uncurry_curry,
    comp_evalAt, MonoidalClosed.uncurry_pre]
  ext m ⟨y, G⟩
  rfl

/-- Currying identifies the maps with rows in `P` with the families of members of `P`. -/
theorem nonempty_curryRowIso (P : Set (((ihom A).obj E) _⦋0⦌)) (Y : SSet.{u}) :
    Nonempty {e : (fullSubcomplex _ (rowFunctors P Y) : SSet.{u}) ≅
        (ihom Y).obj (fullSubcomplex _ P : SSet.{u}) //
      e.hom ≫ (ihom Y).map (fullSubcomplex _ P).ι =
        (fullSubcomplex _ (rowFunctors P Y)).ι ≫ curryFunctors Y A E} := by
  obtain ⟨⟨e, he⟩⟩ := nonempty_curryIso (C := Y) (D := A) (E := E) (P := rowFunctors P Y) (Q := P)
    (R := Set.univ) fun G => by
    simp only [rowFunctors, Set.mem_ofPred_eq, ← evalAt_curry_eq,
      SSet.diagramVertex_homOfVertex_eq, Set.mem_univ, and_true]
    refine ⟨fun h => ⟨Subcomplex.lift _ (range_le_fullSubcomplex _ h), Subcomplex.lift_ι _ _⟩, ?_⟩
    rintro ⟨g, hg⟩ y
    rw [← hg]
    exact (vertex_mem_fullSubcomplex_iff _).1 (g.app _ y).2
  let i : (fullSubcomplex _ (Set.univ : Set (((ihom Y).obj
      (fullSubcomplex _ P : SSet.{u})) _⦋0⦌)) : SSet.{u}) ≅
        (ihom Y).obj (fullSubcomplex _ P : SSet.{u}) :=
    { hom := (fullSubcomplex _ _).ι
      inv := Subcomplex.lift (𝟙 _) (range_le_fullSubcomplex _ fun _ => Set.mem_univ _)
      hom_inv_id := (cancel_mono (fullSubcomplex _ _).ι).1 (by
        rw [Category.assoc, Subcomplex.lift_ι, Category.comp_id, Category.id_comp])
      inv_hom_id := Subcomplex.lift_ι _ _ }
  exact ⟨⟨e ≪≫ i, (Category.assoc _ _ _).trans he⟩⟩

variable [Quasicategory E]

/-- **Restriction in families.**  If restriction along `j` is an equivalence from the maps in `P`
to those in `Q`, so it is from the maps with rows in `P` to those with rows in `Q`. -/
theorem exists_isEquivalence_rowFunctors {j : X ⟶ A} {P : Set (((ihom A).obj E) _⦋0⦌)}
    {Q : Set (((ihom X).obj E) _⦋0⦌)}
    {R : (fullSubcomplex _ P : SSet.{u}) ⟶ fullSubcomplex _ Q}
    (hR : R ≫ (fullSubcomplex _ Q).ι = (fullSubcomplex _ P).ι ≫ (pre j).app E)
    (hRe : IsEquivalence R) (Y : SSet.{u}) :
    ∃ R' : (fullSubcomplex _ (rowFunctors P Y) : SSet.{u}) ⟶
        fullSubcomplex _ (rowFunctors Q Y),
      R' ≫ (fullSubcomplex _ _).ι = (fullSubcomplex _ _).ι ≫ (pre (Y ◁ j)).app E ∧
        IsEquivalence R' := by
  obtain ⟨⟨eP, hP⟩⟩ := nonempty_curryRowIso P Y
  obtain ⟨⟨eQ, hQ⟩⟩ := nonempty_curryRowIso Q Y
  refine ⟨eP.hom ≫ (ihom Y).map R ≫ eQ.inv, ?_, ((isEquivalence_of_isIso_map eP.hom).comp
    ((hRe.ihom_map Y).comp (isEquivalence_of_isIso_map eQ.inv)))⟩
  have hQ' : eQ.inv ≫ (fullSubcomplex _ (rowFunctors Q Y)).ι ≫ curryFunctors Y X E =
      (ihom Y).map (fullSubcomplex _ Q).ι := by
    rw [← hQ, Iso.inv_hom_id_assoc]
  refine (cancel_mono (curryFunctorsIso Y X E).hom).1 ?_
  change (_ ≫ _) ≫ curryFunctors Y X E = (_ ≫ _) ≫ curryFunctors Y X E
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hQ',
    pre_comp_curryFunctors, ← Functor.map_comp, hR, Functor.map_comp, reassoc_of% hP]

/-- **Evaluation in families.**  If evaluation at `a` is an equivalence on the maps in `P`, then
restriction to `a` in the second variable is one on the maps with rows in `P`. -/
theorem exists_isEquivalence_rowFunctors_const {a : A _⦋0⦌} {P : Set (((ihom A).obj E) _⦋0⦌)}
    (h : IsEquivalence ((fullSubcomplex _ P).ι ≫ SSet.evalAt E a)) (Y : SSet.{u}) :
    ∃ R : (fullSubcomplex _ (rowFunctors P Y) : SSet.{u}) ⟶
        fullSubcomplex ((ihom Y).obj E) Set.univ,
      R ≫ (fullSubcomplex _ _).ι =
          (fullSubcomplex _ _).ι ≫ (pre (lift (𝟙 Y) (SSet.const a))).app E ∧
        IsEquivalence R := by
  obtain ⟨⟨eP, hP⟩⟩ := nonempty_curryRowIso P Y
  let top : (ihom Y).obj E ⟶ (fullSubcomplex _ (Set.univ : Set (((ihom Y).obj E) _⦋0⦌)) :
      SSet.{u}) := Subcomplex.lift (𝟙 _) (range_le_fullSubcomplex _ fun _ => Set.mem_univ _)
  have ht : top ≫ (fullSubcomplex _ _).ι = 𝟙 _ := Subcomplex.lift_ι _ _
  have : IsIso top := ⟨(fullSubcomplex _ _).ι, ht, (cancel_mono (fullSubcomplex _ _).ι).1
    (by rw [Category.assoc, ht, Category.comp_id, Category.id_comp])⟩
  refine ⟨eP.hom ≫ (ihom Y).map ((fullSubcomplex _ P).ι ≫ SSet.evalAt E a) ≫ top, ?_,
    (isEquivalence_of_isIso_map eP.hom).comp ((h.ihom_map Y).comp
      (isEquivalence_of_isIso_map top))⟩
  rw [Category.assoc, Category.assoc, ht, Category.comp_id, Functor.map_comp, reassoc_of% hP,
    curryFunctors_comp_evalAt]

end InfinityCat
