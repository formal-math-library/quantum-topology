/-
An additive functor carries composites of bounded complexes to composites.
-/
import Canon.Lemmas.FoamCategories.Complexes.Composite
import Canon.Lemmas.FoamCategories.Invariance.Exchange

/-!
# Images of composites of complexes

An additive functor applied to the composite of two bounded complexes along a bifunctor gives
the composite along the bifunctor followed by the functor.

## Main results

* `FoamCat.nonempty_mapBifunctorPostIso`.
-/

open CategoryTheory Limits HomologicalComplex

noncomputable section

namespace FoamCat

variable {C₁ C₂ D E : Type*} [Category C₁] [Category C₂] [Category D] [Category E]
  [Preadditive C₁] [Preadditive C₂] [Preadditive D] [Preadditive E]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive] (G : D ⥤ E) [G.Additive]

/-- The bifunctor `F` followed by the functor `G`. -/
abbrev postBifunctor : C₁ ⥤ C₂ ⥤ E := F ⋙ (Functor.whiskeringRight C₂ D E).obj G

instance postBifunctor_additive : (postBifunctor F G).Additive where
  map_add {X Y f g} := by ext Z; simp

instance postBifunctor_obj_additive (X : C₁) : ((postBifunctor F G).obj X).Additive :=
  inferInstanceAs (F.obj X ⋙ G).Additive

variable (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ)
  [HasMapBifunctor K L F (ComplexShape.up ℤ)]
  [HasMapBifunctor K L (postBifunctor F G) (ComplexShape.up ℤ)]

/-- The comparison of the composite along the longer bifunctor with the image, in one degree. -/
def mapBifunctorPostDesc (j : ℤ) :
    (mapBifunctor K L (postBifunctor F G) (ComplexShape.up ℤ)).X j ⟶
      G.obj ((mapBifunctor K L F (ComplexShape.up ℤ)).X j) :=
  mapBifunctorDesc fun p q h => G.map (ιMapBifunctor K L F (ComplexShape.up ℤ) p q j h)

/-- The comparison on one summand. -/
theorem ι_mapBifunctorPostDesc (p q j : ℤ) (h : p + q = j) :
    ιMapBifunctor K L (postBifunctor F G) (ComplexShape.up ℤ) p q j h ≫
        mapBifunctorPostDesc F G K L j =
      G.map (ιMapBifunctor K L F (ComplexShape.up ℤ) p q j h) :=
  ι_mapBifunctorDesc _ _ _ _

/-- The comparison of the composite along the longer bifunctor with the image. -/
def mapBifunctorPostHom :
    mapBifunctor K L (postBifunctor F G) (ComplexShape.up ℤ) ⟶
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (mapBifunctor K L F (ComplexShape.up ℤ)) where
  f := mapBifunctorPostDesc F G K L
  comm' j j' hj := by
    refine mapBifunctor.hom_ext fun p q h => ?_
    have hp : p + q = j := h
    have hj₀ : j + 1 = j' := hj
    have h₁ : (p + 1) + q = j' := by omega
    have h₂ : p + (q + 1) = j' := by omega
    change ιMapBifunctor _ _ _ _ p q j h ≫ mapBifunctorPostDesc F G K L j ≫
        G.map (mapBifunctor.D₁ K L F (ComplexShape.up ℤ) j j' +
          mapBifunctor.D₂ K L F (ComplexShape.up ℤ) j j') =
      ιMapBifunctor _ _ _ _ p q j h ≫ (mapBifunctor.D₁ K L _ (ComplexShape.up ℤ) j j' +
        mapBifunctor.D₂ K L _ (ComplexShape.up ℤ) j j') ≫ mapBifunctorPostDesc F G K L j'
    rw [← Category.assoc, ι_mapBifunctorPostDesc F G K L p q j hp, ← G.map_comp,
      ← Category.assoc, Preadditive.comp_add, Preadditive.comp_add, mapBifunctor.ι_D₁,
      mapBifunctor.ι_D₂, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
      mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl) q j' h₁,
      mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl) q j' h₁,
      mapBifunctor.d₂_eq _ _ _ _ p (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) j' h₂,
      mapBifunctor.d₂_eq _ _ _ _ p (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) j' h₂,
      G.map_add, Functor.map_units_smul, Functor.map_units_smul, G.map_comp, G.map_comp,
      Preadditive.add_comp, Linear.units_smul_comp, Linear.units_smul_comp, Category.assoc,
      Category.assoc, ι_mapBifunctorPostDesc F G K L _ _ _ h₁,
      ι_mapBifunctorPostDesc F G K L _ _ _ h₂]
    rfl

variable {K L} (hK : K.IsBounded)

include hK in
/-- The comparison is bijective in every degree for a bounded first factor. -/
theorem isIso_mapBifunctorPostDesc (j : ℤ) : IsIso (mapBifunctorPostDesc F G K L j) := by
  classical
  let π : ∀ p : ℤ, (mapBifunctor K L F (ComplexShape.up ℤ)).X j ⟶
      (F.obj (K.X p)).obj (L.X (j - p)) := fun p =>
    mapBifunctorDesc fun p' q' h => if hp : p' = p then
      eqToHom (by
        have hq : p' + q' = j := h
        obtain rfl : q' = j - p' := by omega
        subst hp
        rfl) else 0
  have hπ : ∀ (p p' q' : ℤ) (h : p' + q' = j),
      ιMapBifunctor K L F (ComplexShape.up ℤ) p' q' j h ≫ π p = if hp : p' = p then
        eqToHom (by obtain rfl : q' = j - p' := by omega
                    subst hp
                    rfl) else 0 := fun p p' q' h => ι_mapBifunctorDesc _ _ _ h
  have htot : ∑ p ∈ hK.toFinset, π p ≫
      ιMapBifunctor K L F (ComplexShape.up ℤ) p (j - p) j (add_sub_cancel p j) = 𝟙 _ := by
    refine mapBifunctor.hom_ext fun p q h => ?_
    have hq : p + q = j := h
    rw [Preadditive.comp_sum, Category.comp_id]
    by_cases hp : p ∈ hK.toFinset
    · rw [Finset.sum_eq_single p]
      · obtain rfl : q = j - p := by omega
        rw [← Category.assoc, hπ p p _ h, dif_pos rfl, eqToHom_refl, Category.id_comp]
      · intro p' _ hp'
        rw [← Category.assoc, hπ p' p q h, dif_neg (Ne.symm hp'), zero_comp]
      · exact fun hn => absurd hp hn
    · refine (isZero_obj_obj F (Or.inl ?_)).eq_of_src _ _
      by_contra hz
      exact hp ((Set.Finite.mem_toFinset _).2 hz)
  refine ⟨∑ p ∈ hK.toFinset, G.map (π p) ≫
    ιMapBifunctor K L (postBifunctor F G) (ComplexShape.up ℤ) p (j - p) j
      (add_sub_cancel p j), ?_, ?_⟩
  · refine mapBifunctor.hom_ext fun p q h => ?_
    have hq : p + q = j := h
    rw [Category.comp_id]
    rw [← Category.assoc, ι_mapBifunctorPostDesc F G K L p q j hq, Preadditive.comp_sum]
    by_cases hp : p ∈ hK.toFinset
    · rw [Finset.sum_eq_single p]
      · obtain rfl : q = j - p := by omega
        rw [← Category.assoc, ← G.map_comp, hπ p p _ h, dif_pos rfl, eqToHom_refl, G.map_id]
        exact Category.id_comp _
      · intro p' _ hp'
        rw [← Category.assoc, ← G.map_comp, hπ p' p q h, dif_neg (Ne.symm hp'), G.map_zero,
          zero_comp]
      · exact fun hn => absurd hp hn
    · refine (isZero_obj_obj (postBifunctor F G) (Or.inl ?_)).eq_of_src _ _
      by_contra hz
      exact hp ((Set.Finite.mem_toFinset _).2 hz)
  · rw [Preadditive.sum_comp, ← G.map_id, ← htot, G.map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Category.assoc, ι_mapBifunctorPostDesc, G.map_comp]

include hK in
/-- **The image of a composite is the composite along the bifunctor followed by the functor.** -/
theorem nonempty_mapBifunctorPostIso :
    Nonempty (mapBifunctor K L (postBifunctor F G) (ComplexShape.up ℤ) ≅
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (mapBifunctor K L F (ComplexShape.up ℤ))) := by
  have h := isIso_mapBifunctorPostDesc F G hK (L := L)
  exact ⟨HomologicalComplex.Hom.isoOfComponents (fun j => @asIso _ _ _ _ _ (h j))
    fun i j _ => (mapBifunctorPostHom F G K L).comm i j⟩

end FoamCat

end
