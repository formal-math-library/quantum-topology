/-
Composing a complex with a complex in two degrees gives a cone.
-/
import Canon.Lemmas.FoamCategories.Complexes.Composite
import Canon.Lemmas.FoamCategories.Complexes.TwoTerm
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# A bifunctor on a complex and a complex in two degrees

For an additive bifunctor `F`, a complex `K` and a morphism `φ : X ⟶ Y`, the total complex of `F`
on `K` and on the complex `X ⟶ Y` in the degrees `-1`, `0` is the cone of the map
`F(K, X) ⟶ F(K, Y)` (`FoamCat.mapBifunctorDoubleIso`), and in the degrees `0`, `1` it is this cone
shifted by `-1` (`FoamCat.nonempty_mapBifunctor_double_iso_shift`).

## Main definitions

* `FoamCat.rowMap`, `FoamCat.mapBifunctorDoubleIso`.
-/

open CategoryTheory Limits HomologicalComplex CochainComplex

noncomputable section

namespace FoamCat

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] [HasZeroObject C₂]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]

omit [Preadditive C₂] [HasZeroObject C₂] [∀ X, (F.obj X).Additive] in
/-- An additive bifunctor is additive in the first variable at each object of the second. -/
theorem flip_obj_additive (X : C₂) : (F.flip.obj X).Additive :=
  ⟨fun {_ _ f g} => congrArg (fun η : NatTrans _ _ => η.app X) (F.map_add (f := f) (g := g))⟩

variable (K : CochainComplex C₁ ℤ) {X Y : C₂} (φ : X ⟶ Y)

/-- The image of a complex at an object of the second variable. -/
abbrev rowComplex (X : C₂) : CochainComplex D ℤ :=
  haveI := flip_obj_additive F X
  ((F.flip.obj X).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

/-- The map between the images of a complex induced by a morphism of the second variable. -/
def rowMap : rowComplex F K X ⟶ rowComplex F K Y :=
  haveI := flip_obj_additive F X
  haveI := flip_obj_additive F Y
  (NatTrans.mapHomologicalComplex (F.flip.map φ) (ComplexShape.up ℤ)).app K

section Cone

variable [HasBinaryBiproducts D] {h : (ComplexShape.up ℤ).Rel (-1) (0 : ℤ)}
  [CochainComplex.HasMapBifunctor K (double φ h) F]

/-- The second complex at its first degree. -/
def toColumn₀ (p n : ℤ) (hn : p + -1 = n) :
    (F.obj (K.X p)).obj X ⟶ (CochainComplex.mapBifunctor K (double φ h) F).X n :=
  p.negOnePow • ((F.obj (K.X p)).map (doubleXIso₀ φ h).inv ≫
    CochainComplex.ιMapBifunctor K (double φ h) F p (-1) n hn)

/-- The second complex at its last degree. -/
def toColumn₁ (p n : ℤ) (hn : p + 0 = n) :
    (F.obj (K.X p)).obj Y ⟶ (CochainComplex.mapBifunctor K (double φ h) F).X n :=
  (F.obj (K.X p)).map (doubleXIso₁ φ h (by omega)).inv ≫
    CochainComplex.ιMapBifunctor K (double φ h) F p 0 n hn

omit [HasBinaryBiproducts D] in
/-- The differential on the first column. -/
theorem toColumn₀_d (p n n' : ℤ) (hn : p + -1 = n) (hn' : n + 1 = n') :
    toColumn₀ F K φ (h := h) p n hn ≫ (CochainComplex.mapBifunctor K (double φ h) F).d n n' =
      -((F.map (K.d p (p + 1))).app X ≫ toColumn₀ F K φ (h := h) (p + 1) n' (by omega)) +
        (F.obj (K.X p)).map φ ≫ toColumn₁ F K φ (h := h) p n' (by omega) := by
  subst hn'
  change _ ≫ (mapBifunctor.D₁ _ _ F _ n (n + 1) + mapBifunctor.D₂ _ _ F _ n (n + 1)) = _
  have hd : (F.obj (K.X p)).map (doubleXIso₀ φ h).inv ≫
      (F.obj (K.X p)).map ((double φ h).d (-1) 0) =
      (F.obj (K.X p)).map φ ≫ (F.obj (K.X p)).map (doubleXIso₁ φ h (by omega)).inv := by
    rw [← Functor.map_comp, ← Functor.map_comp, double_d φ h (by omega), Iso.inv_hom_id_assoc]
  rw [toColumn₀, toColumn₀, toColumn₁, Linear.units_smul_comp, Category.assoc, Preadditive.comp_add,
    mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl) (-1) (n + 1)
      (by simp; omega),
    mapBifunctor.d₂_eq _ _ _ _ p h (n + 1) (by simp; omega)]
  have e₁ : ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (p, (-1 : ℤ)) = 1 := rfl
  have e₂ : ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (p, (-1 : ℤ)) = p.negOnePow := rfl
  rw [e₁, e₂, one_smul, Preadditive.comp_add, Linear.comp_units_smul, reassoc_of% hd, smul_add,
    smul_smul, Int.units_mul_self, one_smul]
  congr 1
  rw [Linear.comp_units_smul, Int.negOnePow_succ, Units.neg_smul, neg_neg]
  refine congrArg (p.negOnePow • ·) ?_
  rw [NatTrans.naturality_assoc]

omit [HasBinaryBiproducts D] in
/-- The differential on the last column. -/
theorem toColumn₁_d (p p' : ℤ) (hp : p + 1 = p') :
    toColumn₁ F K φ (h := h) p p (add_zero p) ≫
        (CochainComplex.mapBifunctor K (double φ h) F).d p p' =
      (F.map (K.d p p')).app Y ≫ toColumn₁ F K φ (h := h) p' p' (add_zero p') := by
  subst hp
  change _ ≫ (mapBifunctor.D₁ _ _ F _ p (p + 1) + mapBifunctor.D₂ _ _ F _ p (p + 1)) = _
  have hz : (double φ h).d 0 1 = 0 :=
    double_d_eq_zero₀ φ h 0 1 (by omega)
  rw [toColumn₁, toColumn₁, Category.assoc, Preadditive.comp_add, mapBifunctor.ι_D₁,
    mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl) 0 (p + 1)
      (by simp),
    mapBifunctor.d₂_eq _ _ _ _ p (show (ComplexShape.up ℤ).Rel 0 1 by simp) (p + 1) (by simp),
    hz, Functor.map_zero, zero_comp, smul_zero, add_zero]
  have e₁ : ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (p, (0 : ℤ)) = 1 := rfl
  rw [e₁, one_smul]
  rw [NatTrans.naturality_assoc]

/-- The cone of the row map maps to the total complex. -/
def coneToMapBifunctor :
    mappingCone (rowMap F K φ) ⟶ CochainComplex.mapBifunctor K (double φ h) F :=
  mappingCone.desc (rowMap F K φ)
    (HomComplex.Cochain.mk fun p q hpq => toColumn₀ F K φ p q hpq)
    { f := fun p => toColumn₁ F K φ p p (add_zero p)
      comm' := fun p p' hp => toColumn₁_d F K φ p p' hp }
    (by
      ext p
      rw [HomComplex.δ_v (-1) 0 (neg_add_cancel 1) _ p p (add_zero p) (p - 1) (p + 1) rfl rfl,
        HomComplex.Cochain.ofHom_v, Int.negOnePow_zero, one_smul]
      change toColumn₀ F K φ (h := h) p (p - 1) _ ≫ _ +
        (F.map (K.d p (p + 1))).app X ≫ toColumn₀ F K φ (h := h) (p + 1) p _ =
          (F.obj (K.X p)).map φ ≫ toColumn₁ F K φ (h := h) p p _
      rw [toColumn₀_d F K φ p (p - 1) p (by omega) (by omega)]
      exact neg_add_cancel_comm _ _)

/-- The first summand of the cone, from the bifunctor at `X`. -/
def coneFirst (i n : ℤ) (hi : i + -1 = n) :
    (F.obj (K.X i)).obj X ⟶ (mappingCone (rowMap F K φ)).X n :=
  (mappingCone.inl (rowMap F K φ)).v i n hi

/-- The last summand of the cone, from the bifunctor at `Y`. -/
def coneLast (i n : ℤ) (hi : i + 0 = n) :
    (F.obj (K.X i)).obj Y ⟶ (mappingCone (rowMap F K φ)).X n :=
  (HomComplex.Cochain.ofHom (mappingCone.inr (rowMap F K φ))).v i n hi

/-- The first summand goes to the first column. -/
theorem coneFirst_coneToMapBifunctor (i n : ℤ) (hi : i + -1 = n) :
    coneFirst F K φ i n hi ≫ (coneToMapBifunctor F K φ (h := h)).f n =
      toColumn₀ F K φ i n hi :=
  (mappingCone.inl_v_desc_f _ _ _ _ i n hi).trans (HomComplex.Cochain.mk_v _ i n hi)

/-- The last summand goes to the last column. -/
theorem coneLast_coneToMapBifunctor (i n : ℤ) (hi : i + 0 = n) :
    coneLast F K φ i n hi ≫ (coneToMapBifunctor F K φ (h := h)).f n =
      toColumn₁ F K φ i n hi := by
  obtain rfl : i = n := (add_zero i).symm.trans hi
  rw [coneLast, HomComplex.Cochain.ofHom_v]
  exact mappingCone.inr_f_desc_f _ _ _ _ i

/-- The total complex maps back to the cone, degree by degree. -/
def mapBifunctorToConeX (n : ℤ) :
    (CochainComplex.mapBifunctor K (double φ h) F).X n ⟶ (mappingCone (rowMap F K φ)).X n :=
  mapBifunctorDesc fun i j hij =>
    if hj : j = -1 then i.negOnePow • ((F.obj (K.X i)).map (eqToHom (congrArg _ hj) ≫
      (doubleXIso₀ φ h).hom) ≫ coneFirst F K φ i n (by
          have h₀ : i + j = n := hij
          omega))
    else if hj' : j = 0 then (F.obj (K.X i)).map (eqToHom (congrArg _ hj') ≫
      (doubleXIso₁ φ h (by omega)).hom) ≫ coneLast F K φ i n (by
          have h₀ : i + j = n := hij
          omega)
    else 0

/-- The first column goes back to the first summand. -/
theorem toColumn₀_mapBifunctorToConeX (i n : ℤ) (hi : i + -1 = n) :
    toColumn₀ F K φ (h := h) i n hi ≫ mapBifunctorToConeX F K φ n = coneFirst F K φ i n hi := by
  rw [toColumn₀, Linear.units_smul_comp, Category.assoc, mapBifunctorToConeX, ι_mapBifunctorDesc,
    dif_pos rfl, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul,
    eqToHom_refl, Category.id_comp, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The last column goes back to the last summand. -/
theorem toColumn₁_mapBifunctorToConeX (i n : ℤ) (hi : i + 0 = n) :
    toColumn₁ F K φ (h := h) i n hi ≫ mapBifunctorToConeX F K φ n = coneLast F K φ i n hi := by
  rw [toColumn₁, Category.assoc, mapBifunctorToConeX, ι_mapBifunctorDesc, dif_neg (by omega),
    dif_pos rfl, eqToHom_refl, Category.id_comp, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- **The total complex over `X ⟶ Y` in the degrees `-1`, `0` is the cone of the row map.** -/
def mapBifunctorDoubleIso :
    mappingCone (rowMap F K φ) ≅ CochainComplex.mapBifunctor K (double φ h) F :=
  haveI : ∀ n, IsIso ((coneToMapBifunctor F K φ (h := h)).f n) := fun n => by
    refine ⟨mapBifunctorToConeX F K φ n, ?_, ?_⟩
    · rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
      constructor
      · refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.comp_id _).symm)
        exact (congrArg (· ≫ _) (coneFirst_coneToMapBifunctor F K φ (n + 1) n (by omega))).trans
          (toColumn₀_mapBifunctorToConeX F K φ (n + 1) n (by omega))
      · refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.comp_id _).symm)
        have e : coneLast F K φ n n (add_zero n) = (mappingCone.inr (rowMap F K φ)).f n :=
          HomComplex.Cochain.ofHom_v _ _
        exact (congrArg (fun z => (z ≫ _) ≫ _) e.symm).trans ((congrArg (· ≫ _)
          (coneLast_coneToMapBifunctor F K φ n n (add_zero n))).trans
            ((toColumn₁_mapBifunctorToConeX F K φ n n (add_zero n)).trans e))
    · refine mapBifunctor.hom_ext fun i j hij => ?_
      have h₀ : i + j = n := hij
      rw [mapBifunctorToConeX, ι_mapBifunctorDesc_assoc, Category.comp_id]
      by_cases hj : j = -1
      · subst hj
        rw [dif_pos rfl, Linear.units_smul_comp, Category.assoc, coneFirst_coneToMapBifunctor,
          toColumn₀, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul, eqToHom_refl,
          Category.id_comp, ← Functor.map_comp_assoc, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id, Category.id_comp]
      · rw [dif_neg hj]
        by_cases hj' : j = 0
        · subst hj'
          rw [dif_pos rfl, Category.assoc, coneLast_coneToMapBifunctor, toColumn₁, eqToHom_refl,
            Category.id_comp, ← Functor.map_comp_assoc, Iso.hom_inv_id,
            CategoryTheory.Functor.map_id, Category.id_comp]
        · rw [dif_neg hj', zero_comp]
          exact ((F.obj (K.X i)).map_isZero (isZero_double_X φ h j hj hj')).eq_of_src _ _
  haveI := HomologicalComplex.Hom.isIso_of_components (coneToMapBifunctor F K φ (h := h))
  asIso (coneToMapBifunctor F K φ (h := h))

/-- The complex `X ⟶ Y` in the degrees `0`, `1` is the one in the degrees `-1`, `0` shifted by
`-1`. -/
theorem nonempty_double_iso_shift (h : (ComplexShape.up ℤ).Rel (-1) (0 : ℤ))
    (h' : (ComplexShape.up ℤ).Rel (0 : ℤ) 1) :
    Nonempty ((double φ h)⟦(-1 : ℤ)⟧ ≅ double φ h') := by
  let neg : X ≅ X := { hom := -𝟙 X, inv := -𝟙 X }
  let e₀ : ((double φ h)⟦(-1 : ℤ)⟧).X 0 ≅ X := doubleXIso₀ φ h ≪≫ neg
  let e₁ : ((double φ h)⟦(-1 : ℤ)⟧).X 1 ≅ Y := doubleXIso₁ φ h (by omega)
  refine nonempty_iso_double_of_isZero _ h' φ e₀ e₁ ?_ fun j h₀ h₁ =>
    isZero_double_X φ h (j + -1) (by omega) (by omega)
  change ((-𝟙 X) ≫ (doubleXIso₀ φ h).inv) ≫ ((-1 : ℤ).negOnePow • (double φ h).d (-1) 0) =
    φ ≫ (doubleXIso₁ φ h (by omega)).inv
  rw [double_d φ h (by omega), Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul,
    Preadditive.neg_comp, Category.id_comp, Preadditive.comp_neg, Preadditive.neg_comp, neg_neg,
    Iso.inv_hom_id_assoc]

/-- **The total complex over `X ⟶ Y` in the degrees `0`, `1`** is the cone of the row map shifted
by `-1`. -/
theorem nonempty_mapBifunctor_double_iso_shift (h : (ComplexShape.up ℤ).Rel (-1) (0 : ℤ))
    [CochainComplex.HasMapBifunctor K (double φ h) F] {h' : (ComplexShape.up ℤ).Rel (0 : ℤ) 1}
    [CochainComplex.HasMapBifunctor K (double φ h') F] :
    Nonempty (CochainComplex.mapBifunctor K (double φ h') F ≅
      (mappingCone (rowMap F K φ))⟦(-1 : ℤ)⟧) := by
  obtain ⟨e⟩ := nonempty_double_iso_shift φ h h'
  exact ⟨HomologicalComplex₂.total.mapIso
      (((F.mapBifunctorHomologicalComplex _ _).obj K).mapIso e.symm) _ ≪≫
    CochainComplex.mapBifunctorShift₂Iso K (double φ h) F (-1) ≪≫
      (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso (mapBifunctorDoubleIso F K φ).symm⟩

end Cone

end FoamCat

end
