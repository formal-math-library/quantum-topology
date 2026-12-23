import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Cones of natural transformations to the identity

For an additive endofunctor `P` with a natural transformation `ε : P ⟶ 𝟭 C`, the functor sending a
cochain complex `K` to the cone of `ε : P K ⟶ K` commutes with shifts, and the cone of its image
of a map is its image of the cone of that map.

## Main definitions

* `CochainComplex.evaluationCone`: the functor `K ↦ mappingCone (P K ⟶ K)`.
* `CochainComplex.evaluationCone.triangleIso`: its compatibility with standard triangles.
-/

open CategoryTheory Category Limits CochainComplex.HomComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  (P : C ⥤ C) [P.Additive] (ε : P ⟶ 𝟭 C)

noncomputable section

namespace CochainComplex

/-- A natural transformation to the identity, on cochain complexes. -/
def evaluationHom :
    P.mapHomologicalComplex (ComplexShape.up ℤ) ⟶ 𝟭 (CochainComplex C ℤ) :=
  NatTrans.mapHomologicalComplex ε _ ≫ (Functor.mapHomologicalComplexIdIso C _).hom

omit [HasBinaryBiproducts C] in
set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem evaluationHom_app_f (K : CochainComplex C ℤ) (n : ℤ) :
    ((evaluationHom P ε).app K).f n = ε.app (K.X n) := by
  simp [evaluationHom, Functor.mapHomologicalComplexIdIso]

/-- The functor `K ↦ mappingCone (P K ⟶ K)`. -/
def evaluationCone : CochainComplex C ℤ ⥤ CochainComplex C ℤ where
  obj K := mappingCone ((evaluationHom P ε).app K)
  map {K L} f := mappingCone.map _ _ ((P.mapHomologicalComplex (ComplexShape.up ℤ)).map f) f
    ((evaluationHom P ε).naturality f).symm
  map_id K := by
    simp only [CategoryTheory.Functor.map_id]
    exact mappingCone.map_id _
  map_comp {K L N} f g := by
    simp only [Functor.map_comp]
    exact mappingCone.map_comp _ _ _ _ _ _ _ _ _

namespace evaluationCone

open mappingCone

variable {P ε}

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem inl_map {K L : CochainComplex C ℤ} (f : K ⟶ L) (p q : ℤ) (h : p + -1 = q) :
    (inl ((evaluationHom P ε).app K)).v p q h ≫ ((evaluationCone P ε).map f).f q =
      P.map (f.f p) ≫ (inl ((evaluationHom P ε).app L)).v p q h := by
  simp [evaluationCone, mappingCone.map]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem inr_map {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) :
    (inr ((evaluationHom P ε).app K)).f n ≫ ((evaluationCone P ε).map f).f n =
      f.f n ≫ (inr ((evaluationHom P ε).app L)).f n := by
  simp [evaluationCone, mappingCone.map]

variable (P ε)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The shift isomorphism of `evaluationCone`. -/
def shiftNatIso (a : ℤ) :
    CategoryTheory.shiftFunctor (CochainComplex C ℤ) a ⋙ evaluationCone P ε ≅
      evaluationCone P ε ⋙ CategoryTheory.shiftFunctor (CochainComplex C ℤ) a :=
  NatIso.ofComponents (fun K =>
    { hom := map _ _ (((P.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso a).hom.app K)
          (𝟙 _) (by ext n; simp) ≫ (shiftIso _ a).inv
      inv := (shiftIso _ a).hom ≫
        map _ _ (((P.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso a).inv.app K)
          (𝟙 _) (by ext n; simp)
      hom_inv_id := by
        ext n
        simp [ext_from_iff _ (n + 1) n rfl, map, evaluationCone]
      inv_hom_id := by
        ext n
        simp [lift_f _ _ _ _ n (n + 1) rfl, Cochain.shift_v', map, evaluationCone, shiftIso,
          smul_smul, ext_from_iff _ (n + 1 + a) (n + a) (by lia)] })
    (fun f => by
      ext n
      simp [ext_from_iff _ (n + 1) n rfl, Cochain.shift_v', map, evaluationCone, shiftIso])

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem inl_shiftNatIso_hom (a : ℤ) (K : CochainComplex C ℤ) (p q : ℤ) (h : p + -1 = q) :
    (inl ((evaluationHom P ε).app (K⟦a⟧))).v p q h ≫ ((shiftNatIso P ε a).hom.app K).f q =
      a.negOnePow • (inl ((evaluationHom P ε).app K)).v (p + a) (q + a) (by lia) := by
  simp [shiftNatIso, mappingCone.map, shiftIso, Cochain.shift_v']

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem inr_shiftNatIso_hom (a : ℤ) (K : CochainComplex C ℤ) (n : ℤ) :
    (inr ((evaluationHom P ε).app (K⟦a⟧))).f n ≫ ((shiftNatIso P ε a).hom.app K).f n =
      (inr ((evaluationHom P ε).app K)).f (n + a) := by
  simp [shiftNatIso, mappingCone.map, shiftIso]

set_option backward.isDefEq.respectTransparency false in
theorem map_inl_XIsoOfEq (K : CochainComplex C ℤ) {p q p' q' : ℤ} (hp : p = p') (hq : q' = q)
    (h : p + -1 = q) (h' : p' + -1 = q') :
    P.map (K.XIsoOfEq hp).hom ≫ (inl ((evaluationHom P ε).app K)).v p' q' h' ≫
      (((evaluationCone P ε).obj K).XIsoOfEq hq).hom =
        (inl ((evaluationHom P ε).app K)).v p q h := by
  subst hp hq
  simp [evaluationCone]

set_option backward.isDefEq.respectTransparency false in
theorem inr_XIsoOfEq (K : CochainComplex C ℤ) {p p' : ℤ} (hp : p = p') :
    (K.XIsoOfEq hp).hom ≫ (inr ((evaluationHom P ε).app K)).f p' ≫
      (((evaluationCone P ε).obj K).XIsoOfEq hp.symm).hom =
        (inr ((evaluationHom P ε).app K)).f p := by
  subst hp
  simp [evaluationCone]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
instance : (evaluationCone P ε).CommShift ℤ where
  commShiftIso := shiftNatIso P ε
  commShiftIso_zero := by
    ext K n
    simp [ext_from_iff _ (n + 1) n rfl, Functor.CommShift.isoZero_hom_app,
      CochainComplex.shiftFunctorZero_hom_app_f, CochainComplex.shiftFunctorZero_inv_app_f,
      inl_shiftNatIso_hom, inr_shiftNatIso_hom, inl_map_assoc, inr_map_assoc,
      map_inl_XIsoOfEq P ε K, inr_XIsoOfEq P ε K]
  commShiftIso_add a b := by
    ext K n
    simp [ext_from_iff _ (n + 1) n rfl, Functor.CommShift.isoAdd_hom_app,
      CochainComplex.shiftFunctorAdd_hom_app_f, CochainComplex.shiftFunctorAdd_inv_app_f,
      inl_shiftNatIso_hom, inl_shiftNatIso_hom_assoc, inr_shiftNatIso_hom,
      inr_shiftNatIso_hom_assoc, inl_map_assoc, inr_map_assoc, smul_smul,
      ← Int.negOnePow_add, add_comm b, inr_XIsoOfEq P ε K]
    exact (map_inl_XIsoOfEq P ε K _ _ _ _).symm

section triangle

variable {K L : CochainComplex C ℤ} (φ : K ⟶ L)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The interchange of the two cone directions. -/
def interchange :
    (evaluationCone P ε).obj (mappingCone φ) ⟶ mappingCone ((evaluationCone P ε).map φ) :=
  desc _
    (-((fst φ).1.map P).comp ((inl ((evaluationHom P ε).app K)).comp
        (inl ((evaluationCone P ε).map φ)) (show -1 + -1 = -2 by rfl)) (show 1 + -2 = -1 by rfl) +
      ((snd φ).map P).comp ((inl ((evaluationHom P ε).app L)).comp
        (Cochain.ofHom (inr ((evaluationCone P ε).map φ))) (add_zero _)) (zero_add _))
    (mappingCone.map φ _ (inr ((evaluationHom P ε).app K)) (inr ((evaluationHom P ε).app L))
      (by ext n; simp [inr_map]))
    (by
      ext p
      simp [δ_comp_zero_cochain _ _ _ (neg_add_cancel 1),
        δ_zero_cochain_comp _ _ _ (neg_add_cancel 1),
        δ_comp ((fst φ).1.map P) ((inl ((evaluationHom P ε).app K)).comp
          (inl ((evaluationCone P ε).map φ)) (show -1 + -1 = -2 by rfl))
          (show 1 + -2 = -1 by rfl) 2 (-1) 0 rfl rfl rfl,
        δ_comp (inl ((evaluationHom P ε).app K)) (inl ((evaluationCone P ε).map φ))
          (show -1 + -1 = -2 by rfl) 0 0 (-1) rfl rfl rfl]
      simp [Cochain.comp_v _ _ (show (1 : ℤ) + -1 = 0 by rfl) p (p + 1) p rfl (by lia),
        mappingCone.map, desc_f _ _ _ _ p (p + 1) rfl, inl_map_assoc]
      abel)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse of `interchange`. -/
def interchangeInv :
    mappingCone ((evaluationCone P ε).map φ) ⟶ (evaluationCone P ε).obj (mappingCone φ) :=
  desc _
    (descCochain _
      (-((inl φ).map P).comp (inl ((evaluationHom P ε).app (mappingCone φ)))
        (show -1 + -1 = -2 by rfl))
      ((inl φ).comp (Cochain.ofHom (inr ((evaluationHom P ε).app (mappingCone φ)))) (add_zero _))
      (show -2 + 1 = -1 by rfl))
    ((evaluationCone P ε).map (inr φ))
    (by
      ext p
      simp [δ_descCochain _ _ _ _ 0 (neg_add_cancel 1),
        δ_comp_zero_cochain _ _ _ (neg_add_cancel 1),
        δ_comp ((inl φ).map P) (inl ((evaluationHom P ε).app (mappingCone φ)))
          (show -1 + -1 = -2 by rfl) 0 0 (-1) rfl rfl rfl,
        Cochain.comp_v _ _ (show (1 : ℤ) + -1 = 0 by rfl) p (p + 1) p rfl (by lia),
        ext_from_iff _ (p + 1) p rfl, inl_map, inl_map_assoc, inr_map, inr_map_assoc])

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The image of a cone is the cone of the image. -/
@[simps]
def interchangeIso :
    (evaluationCone P ε).obj (mappingCone φ) ≅ mappingCone ((evaluationCone P ε).map φ) where
  hom := interchange P ε φ
  inv := interchangeInv P ε φ
  hom_inv_id := by
    ext n
    simp [evaluationCone, mappingCone.map, interchange, interchangeInv,
      ext_from_iff _ (n + 1) n rfl,
      Cochain.comp_v _ _ (show (1 : ℤ) + -2 = -1 by rfl) (n + 1) (n + 1 + 1) n rfl (by lia),
      Cochain.comp_v _ _ (show -1 + -1 = -2 by rfl) (n + 1 + 1) (n + 1) n (by lia) (by lia)]
    simp only [← P.map_comp_assoc, ← Preadditive.add_comp, ← P.map_add, id_X, P.map_id, id_comp]
  inv_hom_id := by
    ext n
    simp [evaluationCone, mappingCone.map, interchange, interchangeInv,
      ext_from_iff _ (n + 1) n rfl, ext_from_iff _ (n + 1 + 1) (n + 1) (by lia),
      Cochain.comp_v _ _ (show (1 : ℤ) + -2 = -1 by rfl) (n + 1) (n + 1 + 1) n rfl (by lia),
      Cochain.comp_v _ _ (show -1 + -1 = -2 by rfl) (n + 1 + 1) (n + 1) n (by lia) (by lia),
      ← P.map_comp_assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem map_inr_interchange :
    (evaluationCone P ε).map (inr φ) ≫ interchange P ε φ = inr _ := by
  ext n
  simp [evaluationCone, mappingCone.map, interchange, ext_from_iff _ (n + 1) n rfl,
    Cochain.comp_v _ _ (show (1 : ℤ) + -2 = -1 by rfl) (n + 1) (n + 1 + 1) n rfl (by lia),
    ← P.map_comp_assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem interchange_mor₃ :
    (evaluationCone P ε).map (triangle φ).mor₃ ≫
        ((evaluationCone P ε).commShiftIso (1 : ℤ)).hom.app K =
      interchange P ε φ ≫ (triangle ((evaluationCone P ε).map φ)).mor₃ := by
  ext n
  change _ ≫ ((shiftNatIso P ε 1).hom.app K).f n = _
  simp [evaluationCone, mappingCone.map, interchange, shiftNatIso, shiftIso, triangle,
    ext_from_iff _ (n + 1) n rfl, Cochain.shift_v',
    Cochain.comp_v _ _ (show (1 : ℤ) + -2 = -1 by rfl) (n + 1) (n + 1 + 1) n rfl (by lia),
    Cochain.comp_v _ _ (show -1 + -1 = -2 by rfl) (n + 1 + 1) (n + 1) n (by lia) (by lia),
    Cochain.rightShift_v _ 1 0 (zero_add 1) n n (add_zero n) (n + 1) rfl,
    Cochain.rightShift_v _ 1 0 (zero_add 1) (n + 1) (n + 1) (add_zero _) (n + 1 + 1) rfl]

/-- `evaluationCone` carries standard triangles to standard triangles. -/
def triangleIso :
    (evaluationCone P ε).mapTriangle.obj (triangle φ) ≅
      triangle ((evaluationCone P ε).map φ) :=
  Pretriangulated.Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (interchangeIso P ε φ)
    (show _ ≫ 𝟙 _ = 𝟙 _ ≫ _ from (comp_id _).trans (id_comp _).symm)
    (show (evaluationCone P ε).map (inr φ) ≫ interchange P ε φ = 𝟙 _ ≫ _ from
      (map_inr_interchange P ε φ).trans (id_comp _).symm)
    (show (_ ≫ _) ≫ (𝟙 _)⟦(1 : ℤ)⟧' = interchange P ε φ ≫ _ by
      rw [CategoryTheory.Functor.map_id, comp_id]
      exact interchange_mor₃ P ε φ)

end triangle

end evaluationCone

section derived

universe w v u

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  (P : A ⥤ A) [P.Additive] (ε : P ⟶ 𝟭 A)

set_option backward.isDefEq.respectTransparency false in
/-- A functor on the derived category induced by `evaluationCone` can be made triangulated. -/
theorem evaluationCone.exists_isTriangulated_of_factors
    (F : DerivedCategory A ⥤ DerivedCategory A)
    (e : DerivedCategory.Q ⋙ F ≅ evaluationCone P ε ⋙ DerivedCategory.Q) :
    ∃ _ : F.CommShift ℤ, F.IsTriangulated := by
  let : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      (evaluationCone P ε ⋙ DerivedCategory.Q) F := ⟨e⟩
  let : F.CommShift ℤ := Functor.commShiftOfLocalization DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) ℤ
    (evaluationCone P ε ⋙ DerivedCategory.Q) F
  have : NatTrans.CommShift e.hom ℤ :=
    NatTrans.commShift_iso_hom_of_localization DerivedCategory.Q
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) ℤ
      (evaluationCone P ε ⋙ DerivedCategory.Q) F
  refine ⟨inferInstance, ⟨fun T hT => ?_⟩⟩
  obtain ⟨K, L, φ, ⟨i⟩⟩ := (DerivedCategory.mem_distTriang_iff T).1 hT
  exact Pretriangulated.isomorphic_distinguished _
    (DerivedCategory.mappingCone_triangle_distinguished ((evaluationCone P ε).map φ)) _
    (F.mapTriangle.mapIso i ≪≫ (Functor.mapTriangleCompIso _ _).symm.app _ ≪≫
      (Functor.mapTriangleIso e).app _ ≪≫ (Functor.mapTriangleCompIso _ _).app _ ≪≫
      DerivedCategory.Q.mapTriangle.mapIso (evaluationCone.triangleIso P ε φ))

end derived

end CochainComplex
