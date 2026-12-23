import Canon.Lemmas.ClassicalLanglands.Koszul.Iterated
import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.Algebra.Homology.TotalComplexShift

/-!
# A bifunctor on a cone

For an additive bifunctor `F` and a complex `L`, the total complex of `F` on the cone of `φ` and
on `L` is the cone of `F(φ, L)`, naturally in `φ`. Hence it commutes with iterated cones. So the
Koszul complex of endomorphisms that act on one tensor factor is the tensor product with the
Koszul complex of that factor.

* `CochainComplex.leftObj`, `CochainComplex.leftMap`: `K ↦ F(K, L)`, which is functorial.
* `CochainComplex.mapBifunctorConeIso`, `CochainComplex.mapBifunctorConeIso_naturality`.
* `CochainComplex.mapBifunctorIteratedConeIso`: the iterated form.
-/

open CategoryTheory Limits HomologicalComplex CochainComplex.HomComplex

noncomputable section

namespace CochainComplex

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  (L : CochainComplex C₂ ℤ)
  [∀ K : CochainComplex C₁ ℤ, HomologicalComplex.HasMapBifunctor K L F (ComplexShape.up ℤ)]

/-- The total complex of the bifunctor on `K` and the fixed complex `L`. -/
abbrev leftObj (K : CochainComplex C₁ ℤ) : CochainComplex D ℤ :=
  HomologicalComplex.mapBifunctor K L F (ComplexShape.up ℤ)

/-- The map of total complexes induced by a map of the first complexes. -/
abbrev leftMap {K K' : CochainComplex C₁ ℤ} (a : K ⟶ K') : leftObj F L K ⟶ leftObj F L K' :=
  mapBifunctorMap a (𝟙 L) F _

/-- The induced maps of total complexes compose. -/
theorem leftMap_comp {K K' K'' : CochainComplex C₁ ℤ} (a : K ⟶ K') (b : K' ⟶ K'') :
    leftMap F L (a ≫ b) = leftMap F L a ≫ leftMap F L b :=
  HomologicalComplex.hom_ext _ _ fun n => mapBifunctor.hom_ext fun p q h => by simp

variable [HasBinaryBiproducts C₁] [HasBinaryBiproducts D]
  {K K' : CochainComplex C₁ ℤ} (φ : K ⟶ K')

/-- The part of the comparison on the shifted summand. -/
def coneShiftPart : Cochain (leftObj F L K)
    (leftObj F L (mappingCone φ)) (-1) :=
  Cochain.mk fun n m _ => mapBifunctorDesc fun p q h =>
    (F.map ((mappingCone.inl φ).v p (p - 1) (by omega))).app (L.X q) ≫
      ιMapBifunctor (mappingCone φ) L F (ComplexShape.up ℤ) (p - 1) q m
        (by change p - 1 + q = m; change p + q = n at h; omega)

omit [HasBinaryBiproducts D] in
/-- The shifted part of the comparison on one summand. -/
theorem ι_coneShiftPart (p p' q n m : ℤ) (hnm : n + -1 = m) (h : p + q = n) (hp : p' + 1 = p) :
    ιMapBifunctor K L F (ComplexShape.up ℤ) p q n h ≫ (coneShiftPart F L φ).v n m hnm =
      (F.map ((mappingCone.inl φ).v p p' (by omega))).app (L.X q) ≫
        ιMapBifunctor (mappingCone φ) L F (ComplexShape.up ℤ) p' q m
          (by change p' + q = m; omega) := by
  obtain rfl : p' = p - 1 := by omega
  simp only [coneShiftPart, Cochain.mk_v, ι_mapBifunctorDesc]

omit [HasBinaryBiproducts D] in
/-- The comparison on the shifted summand bounds the map induced by `φ`. -/
theorem δ_coneShiftPart : δ (-1) 0 (coneShiftPart F L φ) = Cochain.ofHom
    (leftMap F L φ ≫ leftMap F L (mappingCone.inr φ)) := by
  refine Cochain.ext _ _ fun n m hnm => ?_
  obtain rfl : n = m := by omega
  rw [δ_v (-1) 0 rfl _ n n hnm (n - 1) (n + 1) (by omega) (by omega), Cochain.ofHom_v,
    Int.negOnePow_zero, one_smul, HomologicalComplex.comp_f]
  refine mapBifunctor.hom_ext fun p q h => ?_
  change p + q = n at h
  simp only [mapBifunctor.d_eq, Preadditive.comp_add, Preadditive.add_comp,
    mapBifunctor.ι_D₁_assoc, mapBifunctor.ι_D₂_assoc, ι_mapBifunctorMap_assoc]
  rw [reassoc_of% ι_coneShiftPart F L φ p (p - 1) q n (n - 1) (by omega) h (by omega),
    reassoc_of% ι_coneShiftPart F L φ p (p - 1) q n (n - 1) (by omega) h (by omega),
    mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq (mappingCone φ) L F _
      (show (ComplexShape.up ℤ).Rel (p - 1) p from by change p - 1 + 1 = p; omega) q n
      (by change p + q = n; omega),
    mapBifunctor.d₂_eq (mappingCone φ) L F _ (p - 1)
      (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) n
      (by change p - 1 + (q + 1) = n; omega),
    mapBifunctor.d₁_eq K L F _
      (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl) q (n + 1)
      (by change p + 1 + q = n + 1; omega),
    mapBifunctor.d₂_eq K L F _ p
      (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) (n + 1)
      (by change p + (q + 1) = n + 1; omega),
    show ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (p - 1, q) = 1 from rfl,
    show ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (p, q) = 1 from rfl,
    show ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (p - 1, q) = (p - 1).negOnePow from rfl,
    show ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (p, q) = p.negOnePow from rfl]
  simp only [one_smul, Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc]
  rw [ι_coneShiftPart F L φ (p + 1) p q (n + 1) n (by omega) (by omega) rfl,
    ι_coneShiftPart F L φ p (p - 1) (q + 1) (n + 1) n (by omega) (by omega) (by omega)]
  simp only [ι_mapBifunctorMap, HomologicalComplex.id_f,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rw [show (p - 1).negOnePow = -p.negOnePow by rw [Int.negOnePow_sub, Int.negOnePow_one]; simp,
    Units.neg_smul, NatTrans.naturality_assoc]
  have e := mappingCone.inl_v_d φ p (p - 1) (p + 1) (by omega) (by omega)
  rw [← NatTrans.comp_app_assoc, ← F.map_comp, e, F.map_sub, NatTrans.app_sub,
    Preadditive.sub_comp, F.map_comp, F.map_comp, NatTrans.comp_app, NatTrans.comp_app,
    Category.assoc, Category.assoc]
  abel

/-- The comparison from the cone of the images to the image of the cone. -/
def coneComparison : mappingCone (leftMap F L φ) ⟶
    leftObj F L (mappingCone φ) :=
  mappingCone.desc _ (coneShiftPart F L φ) (leftMap F L (mappingCone.inr φ))
    (δ_coneShiftPart F L φ)

/-- The components of the inverse of the comparison. -/
def coneComparisonInv (n : ℤ) : (leftObj F L (mappingCone φ)).X n ⟶
    (mappingCone (leftMap F L φ)).X n :=
  mapBifunctorDesc fun p q h =>
    (F.map ((mappingCone.fst φ).1.v p (p + 1) rfl)).app (L.X q) ≫
      ιMapBifunctor K L F (ComplexShape.up ℤ) (p + 1) q (n + 1)
        (by change p + 1 + q = n + 1; change p + q = n at h; omega) ≫
      (mappingCone.inl (leftMap F L φ)).v (n + 1) n (by omega) +
    (F.map ((mappingCone.snd φ).v p p (add_zero p))).app (L.X q) ≫
      ιMapBifunctor K' L F (ComplexShape.up ℤ) p q n h ≫
      (mappingCone.inr (leftMap F L φ)).f n

/-- The image of a cone under an additive bifunctor is the cone of the images. -/
def mapBifunctorConeIso : mappingCone (leftMap F L φ) ≅
    leftObj F L (mappingCone φ) :=
  HomologicalComplex.Hom.isoOfComponents (fun n =>
    { hom := (coneComparison F L φ).f n
      inv := coneComparisonInv F L φ n
      hom_inv_id := by
        refine mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
        · rw [coneComparison, mappingCone.inl_v_desc_f_assoc, Category.comp_id]
          refine mapBifunctor.hom_ext fun p q h => ?_
          change p + q = n + 1 at h
          obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
          rw [reassoc_of% ι_coneShiftPart F L φ (p' + 1) p' q (n + 1) n (by omega) h rfl]
          simp only [coneComparisonInv, ι_mapBifunctorDesc, Preadditive.comp_add]
          rw [← NatTrans.comp_app_assoc, ← F.map_comp, ← NatTrans.comp_app_assoc, ← F.map_comp]
          simp
        · rw [coneComparison, mappingCone.inr_f_desc_f_assoc, Category.comp_id]
          refine mapBifunctor.hom_ext fun p q h => ?_
          simp only [ι_mapBifunctorMap_assoc, coneComparisonInv,
            ι_mapBifunctorDesc, Preadditive.comp_add, HomologicalComplex.id_f,
            CategoryTheory.Functor.map_id, Category.id_comp]
          rw [← NatTrans.comp_app_assoc, ← F.map_comp, ← NatTrans.comp_app_assoc, ← F.map_comp]
          simp
      inv_hom_id := by
        refine mapBifunctor.hom_ext fun p q h => ?_
        simp only [coneComparisonInv, ι_mapBifunctorDesc_assoc, Preadditive.add_comp,
          Category.assoc, coneComparison, mappingCone.inl_v_desc_f, mappingCone.inr_f_desc_f,
          ι_mapBifunctorMap, HomologicalComplex.id_f, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
        rw [ι_coneShiftPart F L φ (p + 1) p q (n + 1) n (by omega)
          (by change p + q = n at h; omega) rfl]
        have e := mappingCone.id_X φ p (p + 1) rfl
        rw [← NatTrans.comp_app_assoc, ← F.map_comp, ← NatTrans.comp_app_assoc, ← F.map_comp,
          ← Preadditive.add_comp, ← NatTrans.app_add, ← F.map_add, e]
        simp })
    fun i j _ => (coneComparison F L φ).comm i j

/-- The comparison of cones is natural. -/
theorem mapBifunctorConeIso_naturality {M M' : CochainComplex C₁ ℤ} (ψ : M ⟶ M') (a : K ⟶ M)
    (b : K' ⟶ M') (comm : φ ≫ b = a ≫ ψ) :
    mappingCone.map _ _ (leftMap F L a) (leftMap F L b)
        (by simp only [← leftMap_comp, comm]) ≫ (mapBifunctorConeIso F L ψ).hom =
      (mapBifunctorConeIso F L φ).hom ≫
        leftMap F L (mappingCone.map φ ψ a b comm) := by
  refine HomologicalComplex.hom_ext _ _ fun n => mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
  · refine mapBifunctor.hom_ext fun p q h => ?_
    simp only [mapBifunctorConeIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
      HomologicalComplex.comp_f, coneComparison, mappingCone.map, mappingCone.inl_v_desc_f_assoc,
      Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Category.assoc, mappingCone.inl_v_desc_f,
      coneShiftPart, Cochain.mk_v, ι_mapBifunctorMap_assoc,
      ι_mapBifunctorDesc, ι_mapBifunctorDesc_assoc, ι_mapBifunctorMap, HomologicalComplex.id_f,
      CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← NatTrans.comp_app_assoc, ← F.map_comp, ← NatTrans.comp_app_assoc, ← F.map_comp]
    simp
  · refine mapBifunctor.hom_ext fun p q h => ?_
    simp only [mapBifunctorConeIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
      HomologicalComplex.comp_f, coneComparison, mappingCone.map, mappingCone.inr_f_desc_f_assoc,
      Category.assoc, mappingCone.inr_f_desc_f,
      ι_mapBifunctorMap_assoc, ι_mapBifunctorMap,
      HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← NatTrans.comp_app_assoc, ← F.map_comp, ← NatTrans.comp_app_assoc, ← F.map_comp]
    simp

/-- The image of an iterated cone under an additive bifunctor is the iterated cone of the images. -/
def mapBifunctorIteratedConeIso : ∀ (n : ℕ) {K : CochainComplex C₁ ℤ} (f : Fin n → (K ⟶ K))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i),
    leftObj F L (iteratedCone n K f h) ≅
      iteratedCone n (leftObj F L K) (fun i => leftMap F L (f i))
        (fun i j => by simp only [← leftMap_comp, h])
  | 0, _, _, _ => Iso.refl _
  | n + 1, _, f, _ => mapBifunctorIteratedConeIso n _ _ ≪≫
      iteratedConeIso n _ _ _ _ (mapBifunctorConeIso F L (f 0)).symm fun _ => by
        rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact (mapBifunctorConeIso_naturality F L _ _ _ _ _).symm

section Naturality

omit [∀ K : CochainComplex C₁ ℤ, HomologicalComplex.HasMapBifunctor K L F (ComplexShape.up ℤ)]
  [HasBinaryBiproducts C₁] [HasBinaryBiproducts D]

variable {F} {L L' : CochainComplex C₂ ℤ}
  [∀ K : CochainComplex C₁ ℤ, HomologicalComplex.HasMapBifunctor K L F (ComplexShape.up ℤ)]
  [∀ K : CochainComplex C₁ ℤ, HomologicalComplex.HasMapBifunctor K L' F (ComplexShape.up ℤ)]

variable (F) in
/-- A map of the fixed complex commutes with the induced maps. -/
theorem mapBifunctorMap_comm {K K' : CochainComplex C₁ ℤ} (a : K ⟶ K') (b : L ⟶ L') :
    leftMap F L a ≫ mapBifunctorMap (𝟙 K') b F (ComplexShape.up ℤ) =
      mapBifunctorMap (𝟙 K) b F (ComplexShape.up ℤ) ≫ leftMap F L' a :=
  HomologicalComplex.hom_ext _ _ fun n => mapBifunctor.hom_ext fun p q h => by
    simp [NatTrans.naturality_assoc]

variable [HasBinaryBiproducts C₁] [HasBinaryBiproducts D]

variable (F) in
/-- The comparison of cones is natural in the fixed complex. -/
theorem mapBifunctorConeIso_naturality_right {K K' : CochainComplex C₁ ℤ} (φ : K ⟶ K')
    (b : L ⟶ L') :
    mappingCone.map _ _ (mapBifunctorMap (𝟙 K) b F _) (mapBifunctorMap (𝟙 K') b F _)
        (mapBifunctorMap_comm F φ b) ≫ (mapBifunctorConeIso F L' φ).hom =
      (mapBifunctorConeIso F L φ).hom ≫
        mapBifunctorMap (𝟙 (mappingCone φ)) b F (ComplexShape.up ℤ) := by
  refine HomologicalComplex.hom_ext _ _ fun n => mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
  · refine mapBifunctor.hom_ext fun p q h => ?_
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    simp only [mapBifunctorConeIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
      HomologicalComplex.comp_f, coneComparison, mappingCone.map, mappingCone.inl_v_desc_f_assoc,
      Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Category.assoc, mappingCone.inl_v_desc_f,
      ι_mapBifunctorMap_assoc, HomologicalComplex.id_f,
      CategoryTheory.Functor.map_id]
    rw [ι_coneShiftPart F L' φ (p' + 1) p' q (n + 1) n (by omega) h rfl,
      reassoc_of% ι_coneShiftPart F L φ (p' + 1) p' q (n + 1) n (by omega) h rfl]
    simp [NatTrans.naturality_assoc]
  · refine mapBifunctor.hom_ext fun p q h => ?_
    simp only [mapBifunctorConeIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
      HomologicalComplex.comp_f, coneComparison, mappingCone.map, mappingCone.inr_f_desc_f_assoc,
      Category.assoc, mappingCone.inr_f_desc_f,
      ι_mapBifunctorMap_assoc, ι_mapBifunctorMap,
      HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp]
    simp [NatTrans.naturality_assoc]

variable (F) in
/-- The comparison of iterated cones is natural in the fixed complex. -/
theorem mapBifunctorIteratedConeIso_inv_naturality (b : L ⟶ L') : ∀ (n : ℕ)
    {K : CochainComplex C₁ ℤ} (f : Fin n → (K ⟶ K)) (h : ∀ i j, f i ≫ f j = f j ≫ f i),
    iteratedConeMap n _ _ (fun i j => by simp only [← leftMap_comp, h])
        (fun i j => by simp only [← leftMap_comp, h]) (mapBifunctorMap (𝟙 K) b F _)
        (fun i => mapBifunctorMap_comm F (f i) b) ≫ (mapBifunctorIteratedConeIso F L' n f h).inv =
      (mapBifunctorIteratedConeIso F L n f h).inv ≫
        mapBifunctorMap (𝟙 (iteratedCone n K f h)) b F (ComplexShape.up ℤ)
  | 0, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | n + 1, _, f, h => by
    have hs : ∀ i j : Fin n, coneEndo (f 0) (f i.succ) (h 0 i.succ) ≫
        coneEndo (f 0) (f j.succ) (h 0 j.succ) = coneEndo (f 0) (f j.succ) (h 0 j.succ) ≫
        coneEndo (f 0) (f i.succ) (h 0 i.succ) :=
      fun i j => coneEndo_comm _ _ _ _ _ (h _ _)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (mapBifunctorIteratedConeIso_inv_naturality b n _ hs))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ _) ?_
    refine (iteratedConeMap_comp n _ _ _ _ _ _ _ _ _ _).symm.trans
      (Eq.trans ?_ (iteratedConeMap_comp n _ _ _ _ _ _ _ _ _ _))
    congr 1
    exact mapBifunctorConeIso_naturality_right F (f 0) b

end Naturality

end CochainComplex

end
