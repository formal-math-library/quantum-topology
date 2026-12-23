/-
Complexes whose terms are honest 1-morphisms in a completed hom category.
-/
import Canon.FoamCategories.LadderComplex
import Canon.Lemmas.FoamCategories.Complexes.HorizontalLaws
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Idempotents.Biproducts

/-!
# Terms in the essential image of the embedding into images of idempotents

The objects of an idempotent completion that come from the category itself contain the zero
objects and are closed under horizontal composition and under the total sums of composites of
bounded complexes.  So if all terms of the layers of a diagram are such objects, so are the terms
of its complex.

* `FoamCat.mem_essImage_of_isZero`, `FoamCat.mem_essImage_of_finite_sum`: zero objects and sums.
* `FoamCat.mem_essImage_comp`: composites.
* `FoamCat.mem_essImage_hcompComplex`, `FoamCat.mem_essImage_pathComplex`: composites of
  complexes.
-/

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Idempotents HomologicalComplex

namespace FoamCat

section Category

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- A zero object of the completion comes from the category. -/
theorem mem_essImage_of_isZero {P : Karoubi C} (h : IsZero P) : (toKaroubi C).essImage P := by
  have := hasZeroObject_of_hasFiniteBiproducts C
  open scoped ZeroObject in
  exact ⟨0, ⟨((toKaroubi C).map_isZero (isZero_zero C)).iso h⟩⟩

/-- An object that is a finite sum of objects from the category comes from the category. -/
theorem mem_essImage_of_finite_sum {P : Karoubi C} {J : Type} [Fintype J] (f : J → Karoubi C)
    (hf : ∀ j, (toKaroubi C).essImage (f j)) (i : ∀ j, f j ⟶ P) (p : ∀ j, P ⟶ f j)
    (hip : ∀ j, i j ≫ p j = 𝟙 (f j)) (hne : ∀ j j', j ≠ j' → i j ≫ p j' = 0)
    (hsum : ∑ j, p j ≫ i j = 𝟙 P) : (toKaroubi C).essImage P := by
  classical
  have h : ∀ j, ∃ W, Nonempty ((toKaroubi C).obj W ≅ f j) := hf
  choose W hW using h
  let e := fun j => (hW j).some
  refine ⟨⨁ W, ⟨
    { hom := ∑ j, (toKaroubi C).map (biproduct.π W j) ≫ (e j).hom ≫ i j
      inv := ∑ j, p j ≫ (e j).inv ≫ (toKaroubi C).map (biproduct.ι W j)
      hom_inv_id := ?_
      inv_hom_id := ?_ }⟩⟩
  · simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    rw [← (toKaroubi C).map_id, ← biproduct.total, Functor.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [reassoc_of% hip j, Iso.hom_inv_id_assoc, Functor.map_comp]
    · intro j' _ hj'
      simp only [reassoc_of% hne j' j hj', zero_comp, comp_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  · simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [← Functor.map_comp_assoc, biproduct.ι_π_self, CategoryTheory.Functor.map_id,
          Category.id_comp,
        Iso.inv_hom_id_assoc]
    · intro j' _ hj'
      rw [← Functor.map_comp_assoc, biproduct.ι_π_ne W hj', Functor.map_zero, zero_comp,
        comp_zero, comp_zero]
    · exact fun h => absurd (Finset.mem_univ j) h

end Category

variable {B : Type u} [Bicategory.{w, v} B]

/-- A composite of 1-morphisms that come from the bicategory comes from it. -/
theorem mem_essImage_comp {a b c : LocalIdempotentCompletion B} {P : a ⟶ b} {Q : b ⟶ c}
    (hP : (toKaroubi (a.as ⟶ b.as)).essImage P) (hQ : (toKaroubi (b.as ⟶ c.as)).essImage Q) :
    (toKaroubi (a.as ⟶ c.as)).essImage (P ≫ Q) := by
  obtain ⟨W, ⟨e⟩⟩ := hP
  obtain ⟨V, ⟨f⟩⟩ := hQ
  let e' : ((toKaroubi (a.as ⟶ b.as)).obj W : a ⟶ b) ≅ P := e
  let f' : ((toKaroubi (b.as ⟶ c.as)).obj V : b ⟶ c) ≅ Q := f
  have h : (toKaroubi (a.as ⟶ c.as)).obj (W ≫ V) =
      karoubiHComp ((toKaroubi (a.as ⟶ b.as)).obj W) ((toKaroubi (b.as ⟶ c.as)).obj V) :=
    Karoubi.ext rfl ((Category.comp_id _).trans
      ((show 𝟙 (W ≫ V) = hcomp₂ (𝟙 W) (𝟙 V) by simp [hcomp₂]).trans (Category.id_comp _).symm))
  exact ⟨W ≫ V, ⟨(eqToIso h).trans (whiskerRightIso e' _ ≪≫ whiskerLeftIso P f' :)⟩⟩

variable [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, HasFiniteBiproducts (a ⟶ b)]
  [LocallyPreadditive B]

/-- The terms of a horizontal composite come from the bicategory if those of the factors do. -/
theorem mem_essImage_hcompComplex {a b c : LocalIdempotentCompletion B}
    {K : BoundedHomComplex a b} {L : BoundedHomComplex b c}
    (hK : ∀ i, (toKaroubi (a.as ⟶ b.as)).essImage (K.1.X i))
    (hL : ∀ j, (toKaroubi (b.as ⟶ c.as)).essImage (L.1.X j)) (m : ℤ) :
    (toKaroubi (a.as ⟶ c.as)).essImage ((hcompComplex K L).1.X m) := by
  classical
  have := precomposing_additive a b c
  have : ∀ f : a ⟶ b, ((precomposing a b c).obj f).Additive := precomposing_obj_additive a b c
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  let S : Finset ℤ := K.2.toFinset
  let f : S → (a ⟶ c) := fun i => ((precomposing a b c).obj (K.1.X i)).obj (L.1.X (m - i))
  let ι := fun i : S => ιMapBifunctor K.1 L.1 (precomposing a b c) (ComplexShape.up ℤ) (i : ℤ)
    (m - i) m (show (i : ℤ) + (m - i) = m by omega)
  let π : ∀ i : S, (mapBifunctor K.1 L.1 (precomposing a b c) (ComplexShape.up ℤ)).X m ⟶ f i :=
    fun i => mapBifunctorDesc fun p q hpq => if hp : p = (i : ℤ) then
      eqToHom (by
        have hq : p + q = m := hpq
        obtain rfl : q = m - i := by omega
        subst hp
        rfl) else 0
  show (toKaroubi (a.as ⟶ c.as)).essImage
    ((mapBifunctor K.1 L.1 (precomposing a b c) (ComplexShape.up ℤ)).X m)
  refine mem_essImage_of_finite_sum f (fun i => mem_essImage_comp (hK i) (hL (m - i))) ι π
    (fun i => ?_) (fun i i' hi => ?_) ?_
  · exact (ι_mapBifunctorDesc _ _ _ _).trans ((dif_pos rfl).trans rfl)
  · exact (ι_mapBifunctorDesc _ _ _ _).trans (dif_neg fun h => hi (Subtype.ext h))
  · refine mapBifunctor.hom_ext fun p q hpq => ?_
    have hq : p + q = m := hpq
    refine (Preadditive.comp_sum _ _ fun j => π j ≫ ι j).trans ?_
    by_cases hp : p ∈ S
    · rw [Finset.sum_eq_single (⟨p, hp⟩ : S)]
      · obtain rfl : q = m - p := by omega
        simp only [π, ι, ι_mapBifunctorDesc_assoc, dite_true, eqToHom_refl]
        exact (Category.id_comp _).trans (Category.comp_id _).symm
      · intro i _ hi
        simp only [π, ι_mapBifunctorDesc_assoc]
        rw [dif_neg fun h => hi (Subtype.ext h.symm), zero_comp]
      · simp
    · refine (isZero_obj_obj (precomposing a b c) (Or.inl ?_)).eq_of_src _ _
      by_contra h
      exact hp ((Set.Finite.mem_toFinset _).2 h)

/-- The terms of the complex of a sequence of layers come from the bicategory if those of the
layers do. -/
theorem mem_essImage_pathComplex {n : ℕ} (o : List (Strand n) → LocalIdempotentCompletion B)
    (piece : ∀ l : LinkLayer n, BoundedHomComplex (o (l.dom Strand.reverse PEmpty.elim))
      (o (l.cod Strand.reverse PEmpty.elim)))
    (hpiece : ∀ l j, (toKaroubi ((o (l.dom Strand.reverse PEmpty.elim)).as ⟶
      (o (l.cod Strand.reverse PEmpty.elim)).as)).essImage ((piece l).1.X j)) :
    ∀ (ls : List (LinkLayer n)) (u v : List (Strand n)) (h : IsTanglePath u ls v) (m : ℤ),
      (toKaroubi ((o u).as ⟶ (o v).as)).essImage ((pathComplex o piece ls u v h).1.X m)
  | [], u, v, h, m => by
    obtain rfl : u = v := h
    have : HasZeroObject (o u ⟶ o u) := hasZeroObject_of_hasFiniteBiproducts _
    by_cases hm : m = 0
    · subst hm
      exact ⟨𝟙 (o u).as, ⟨(singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙 (o u))).symm⟩⟩
    · exact mem_essImage_of_isZero
        (isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙 (o u)) m hm)
  | l :: ls, u, v, h, m => by
    obtain ⟨rfl, h₂⟩ := h
    exact mem_essImage_hcompComplex (fun i => hpiece l i)
      (fun j => mem_essImage_pathComplex o piece hpiece ls _ v h₂ j) m

end FoamCat

end
