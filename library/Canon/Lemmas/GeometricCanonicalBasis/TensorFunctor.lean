import Canon.Lemmas.Algebra.Homology.Map2Square
import Canon.Lemmas.GeometricCanonicalBasis.KFlat
import Canon.Lemmas.GeometricCanonicalBasis.TensorTriangle

/-!
# Tensor products with K-flat complexes as functors

In a braided abelian category the tensor product with a K-flat complex induces a triangulated
functor on the derived category, which is natural in this complex. An exact monoidal functor
commutes with it if it takes the K-flat complex to a K-flat one, and this comparison is natural too.

## Main definitions and results

* `derivedTensor hQ`: the tensor product with a K-flat complex on the derived category.
* `derivedTensorMap`: the map of such functors induced by a map of K-flat complexes.
* `tensorObjExchange`: a monoidal functor commutes with tensor products of complexes.
* `derivedTensorExchange`, `derivedTensorExchange_naturality`: the same on derived categories.
-/

universe w v u w' v' u'

open CategoryTheory Limits MonoidalCategory HomologicalComplex ComplexShape

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

section Summands

variable {C₁ C₂ D D' : Type*} [Category* C₁] [Category* C₂] [Category* D] [Category* D']
  [Preadditive C₁] [Preadditive C₂] [Preadditive D] [Preadditive D']
  [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ D' (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  {F F' : C₁ ⥤ C₂ ⥤ D} [F.Additive] [∀ X, (F.obj X).Additive]
  [F'.Additive] [∀ X, (F'.obj X).Additive]
  (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ) (p q n : ℤ) (h : p + q = n)

set_option backward.isDefEq.respectTransparency false in
/-- The map of total complexes of a natural transformation of bifunctors, on a summand. -/
theorem ι_map₂CochainComplexMap (τ : F ⟶ F') :
    ιMapBifunctor K L F (up ℤ) p q n h ≫
        (((Functor.map₂CochainComplexMap τ).app K).app L).f n =
      (τ.app (K.X p)).app (L.X q) ≫ ιMapBifunctor K L F' (up ℤ) p q n h := by
  simp [Functor.map₂CochainComplexMap, Functor.mapBifunctorBicomplexMap, ιMapBifunctor]

variable (F) (G : D ⥤ D') [G.Additive] [∀ J : Type, PreservesColimitsOfShape (Discrete J) G]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of a functor with total complexes, on a summand. -/
theorem ι_map₂CochainComplexCompIso :
    ιMapBifunctor K L (F ⋙ (Functor.whiskeringRight _ _ _).obj G) (up ℤ) p q n h ≫
        (((Functor.map₂CochainComplexCompIso F G).hom.app K).app L).f n =
      G.map (ιMapBifunctor K L F (up ℤ) p q n h) :=
  HomologicalComplex₂.ι_totalMapComparison_f G
    (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj L) p q n h

end Summands

/-- Two commutative squares side by side, followed by a morphism. -/
theorem comp_comp_comp_comp {C : Type*} [Category* C] {X₁ X₂ X₃ Y₁ Y₂ Y₃ Z : C} {a : X₁ ⟶ X₂}
    {b : X₂ ⟶ X₃} {u : X₁ ⟶ Y₁} {v : X₂ ⟶ Y₂} {w : X₃ ⟶ Y₃} {c : Y₁ ⟶ Y₂} {d : Y₂ ⟶ Y₃}
    (h₁ : a ≫ v = u ≫ c) (h₂ : b ≫ w = v ≫ d) (t : Y₃ ⟶ Z) :
    a ≫ b ≫ w ≫ t = u ≫ c ≫ d ≫ t := by
  rw [reassoc_of% h₂, reassoc_of% h₁]

/-- A diagram chase for the naturality of the comparison with derived tensor products. -/
theorem map_comp_exchange {A B : Type*} [Category* A] [Category* B] {G : A ⥤ B} {A₀ A₁ A₂ A₃ : A}
    {B₂ B₃ B₄ B₅ B₂' B₃' B₄' B₅' : B} {a : A₀ ⟶ A₁} {b : A₁ ⟶ A₂} {c : A₂ ⟶ A₃} {d : A₃ ⟶ A₂}
    {e : G.obj A₂ ⟶ B₂} {f : B₂ ⟶ B₃} {g : B₃ ⟶ B₄} {h : B₄ ⟶ B₅} {e' : G.obj A₁ ⟶ B₂'}
    {f' : B₂' ⟶ B₃'} {g' : B₃' ⟶ B₄'} {g'' : B₄' ⟶ B₃'} {h' : B₄' ⟶ B₅'} {t : B₅' ⟶ B₅}
    {s : B₂' ⟶ B₂} {s' : B₃' ⟶ B₃} (hcd : c ≫ d = 𝟙 _) (hg : g' ≫ g'' = 𝟙 _)
    (h₁ : G.map b ≫ e = e' ≫ s) (h₂ : s ≫ f = f' ≫ s') (h₃ : h' ≫ t = (g'' ≫ s' ≫ g) ≫ h) :
    G.map (a ≫ b ≫ c) ≫ G.map d ≫ e ≫ f ≫ g ≫ h = (G.map a ≫ e' ≫ f' ≫ g' ≫ h') ≫ t := by
  rw [← G.map_comp_assoc, Category.assoc, Category.assoc, hcd, Category.comp_id, G.map_comp]
  simp only [Category.assoc, h₃, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% hg]

section Exchange

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  {C' : Type u'} [Category.{v'} C'] [Abelian C'] [MonoidalCategory C'] [MonoidalPreadditive C']
  [HasCountableCoproducts C] [HasCountableCoproducts C'] (G : C ⥤ C') [G.Additive] [G.Monoidal]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) G]

/-- A monoidal functor commutes with the tensor product, as a bifunctor. -/
def tensorExchange : G ⋙ curriedTensor C' ⋙ (Functor.whiskeringLeft _ _ _).obj G ≅
    curriedTensor C ⋙ (Functor.whiskeringRight _ _ _).obj G :=
  NatIso.ofComponents (fun X ↦ NatIso.ofComponents (fun Y ↦ Functor.Monoidal.μIso G X Y)
    (fun f ↦ Functor.LaxMonoidal.μ_natural_right G _ f))
    (fun f ↦ NatTrans.ext (funext fun Y ↦ Functor.LaxMonoidal.μ_natural_left G f Y))

instance : (G ⋙ curriedTensor C' ⋙ (Functor.whiskeringLeft _ _ _).obj G).Additive :=
  Functor.additive_of_iso (tensorExchange G).symm

/-- A monoidal functor commutes with tensor products of complexes. -/
def tensorObjExchange (K L : CochainComplex C ℤ) :
    tensorObj ((G.mapHomologicalComplex (up ℤ)).obj K) ((G.mapHomologicalComplex (up ℤ)).obj L) ≅
      (G.mapHomologicalComplex (up ℤ)).obj (tensorObj K L) :=
  ((Functor.map₂CochainComplexMapIso (tensorExchange G)).app K).app L ≪≫
    ((Functor.map₂CochainComplexCompIso (curriedTensor C) G).app K).app L

/-- The comparison of a monoidal functor with tensor products of complexes, on a summand. -/
theorem ι_tensorObjExchange_hom_f (K L : CochainComplex C ℤ) (p q n : ℤ) (h : p + q = n) :
    ιMapBifunctor ((G.mapHomologicalComplex (up ℤ)).obj K) ((G.mapHomologicalComplex (up ℤ)).obj L)
        (curriedTensor C') (up ℤ) p q n h ≫ (tensorObjExchange G K L).hom.f n =
      Functor.LaxMonoidal.μ G (K.X p) (L.X q) ≫
        G.map (ιMapBifunctor K L (curriedTensor C) (up ℤ) p q n h) := by
  have h₁ := ι_map₂CochainComplexMap K L p q n h (tensorExchange G).hom
  have h₂ := ι_map₂CochainComplexCompIso (curriedTensor C) K L p q n h G
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂)

variable {K K' L L' : CochainComplex C ℤ}

/-- The comparison of a monoidal functor with tensor products of complexes is natural. -/
theorem tensorObjExchange_naturality (f : K ⟶ K') (g : L ⟶ L') :
    tensorHom ((G.mapHomologicalComplex (up ℤ)).map f) ((G.mapHomologicalComplex (up ℤ)).map g) ≫
        (tensorObjExchange G K' L').hom =
      (tensorObjExchange G K L).hom ≫ (G.mapHomologicalComplex (up ℤ)).map (tensorHom f g) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ mapBifunctor.hom_ext fun p q h ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ι_mapBifunctorMap_assoc,
    ι_tensorObjExchange_hom_f G K' L' p q n h, reassoc_of% ι_tensorObjExchange_hom_f G K L p q n h]
  have h₁ := Functor.LaxMonoidal.μ_natural_left G (f.f p) (L.X q)
  have h₂ := Functor.LaxMonoidal.μ_natural_right G (K'.X p) (g.f q)
  have h₃ : G.map (ιMapBifunctor K L (curriedTensor C) (up ℤ) p q n h) ≫
      G.map ((tensorHom f g).f n) = G.map (f.f p ▷ L.X q) ≫ G.map (K'.X p ◁ g.f q) ≫
        G.map (ιMapBifunctor K' L' (curriedTensor C) (up ℤ) p q n h) := by
    rw [← G.map_comp, ← G.map_comp, ← G.map_comp]
    exact congrArg G.map (ι_mapBifunctorMap f g (curriedTensor C) (up ℤ) p q n h)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (Functor.LaxMonoidal.μ G (K.X p) (L.X q) ≫ ·) h₃)).symm
  exact comp_comp_comp_comp h₁ h₂ _

end Exchange

section Derived

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCountableCoproducts C]

/-- The tensor product with a fixed complex, as a functor on complexes. -/
abbrev tensorComplex (Q : CochainComplex C ℤ) : CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  (curriedTensor C).map₂CochainComplex.flip.obj Q

/-- The map of tensor products with complexes induced by a map of these complexes. -/
abbrev tensorComplexMap {P Q : CochainComplex C ℤ} (φ : P ⟶ Q) :
    tensorComplex P ⟶ tensorComplex Q :=
  (curriedTensor C).map₂CochainComplex.flip.map φ

variable [BraidedCategory C] {P Q R : CochainComplex C ℤ} (hP : P.IsKFlat) (hQ : Q.IsKFlat)

include hQ in
/-- The tensor product with a K-flat complex preserves quasi-isomorphisms. -/
theorem mapsQuasiIsos_tensorComplex : CochainComplex.MapsQuasiIsos (tensorComplex Q) :=
  ⟨fun f _ ↦ quasiIso_tensorHom_id hQ f⟩

variable [HasDerivedCategory.{w} C]

/-- The tensor product with a K-flat complex, as a functor on the derived category. -/
def derivedTensor : DerivedCategory C ⥤ DerivedCategory C :=
  have := mapsQuasiIsos_tensorComplex hQ
  CochainComplex.descend (tensorComplex Q)

instance : (derivedTensor hQ).CommShift ℤ :=
  have := mapsQuasiIsos_tensorComplex hQ
  inferInstanceAs ((CochainComplex.descend (tensorComplex Q)).CommShift ℤ)

instance : (derivedTensor hQ).IsTriangulated :=
  have := mapsQuasiIsos_tensorComplex hQ
  inferInstanceAs (CochainComplex.descend (tensorComplex Q)).IsTriangulated

/-- The derived tensor product with a K-flat complex is the tensor product of complexes. -/
def derivedTensorFactors :
    DerivedCategory.Q ⋙ derivedTensor hQ ≅ tensorComplex Q ⋙ DerivedCategory.Q :=
  have := mapsQuasiIsos_tensorComplex hQ
  CochainComplex.descendFactors (tensorComplex Q)

variable {hP hQ} in
/-- The derived tensor product with a K-flat complex is natural in this complex. -/
def derivedTensorMap (φ : P ⟶ Q) : derivedTensor hP ⟶ derivedTensor hQ :=
  have := mapsQuasiIsos_tensorComplex hP
  have := mapsQuasiIsos_tensorComplex hQ
  CochainComplex.descendNatTrans (tensorComplexMap φ)

variable {hP hQ} in
/-- The map of derived tensor products induced by a map of K-flat complexes, on a complex. -/
theorem derivedTensorMap_app (φ : P ⟶ Q) (K : CochainComplex C ℤ) :
    (derivedTensorMap φ : derivedTensor hP ⟶ derivedTensor hQ).app (DerivedCategory.Q.obj K) =
      (derivedTensorFactors hP).hom.app K ≫ DerivedCategory.Q.map ((tensorComplexMap φ).app K) ≫
        (derivedTensorFactors hQ).inv.app K :=
  have := mapsQuasiIsos_tensorComplex hP
  have := mapsQuasiIsos_tensorComplex hQ
  CochainComplex.descendNatTrans_app _ K

variable {hP} in
/-- The map of derived tensor products induced by an identity. -/
theorem derivedTensorMap_id : (derivedTensorMap (𝟙 P) : derivedTensor hP ⟶ _) = 𝟙 _ := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C (up ℤ)) fun K ↦ ?_
  have h : (tensorComplexMap (𝟙 P)).app K = 𝟙 _ :=
    congr_app ((curriedTensor C).map₂CochainComplex.flip.map_id P) K
  rw [derivedTensorMap_app, h, CategoryTheory.Functor.map_id]
  simp

variable {hP hQ} {hR : R.IsKFlat} in
/-- The map of derived tensor products induced by a composition. -/
theorem derivedTensorMap_comp (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    (derivedTensorMap (φ ≫ ψ) : derivedTensor hP ⟶ derivedTensor hR) =
      (derivedTensorMap φ : _ ⟶ derivedTensor hQ) ≫ derivedTensorMap ψ := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C (up ℤ)) fun K ↦ ?_
  have h : (tensorComplexMap (φ ≫ ψ)).app K = (tensorComplexMap φ).app K ≫
      (tensorComplexMap ψ).app K :=
    congr_app ((curriedTensor C).map₂CochainComplex.flip.map_comp φ ψ) K
  rw [NatTrans.comp_app, derivedTensorMap_app, derivedTensorMap_app, derivedTensorMap_app, h,
    Functor.map_comp]
  simp

variable {hP hQ} in
/-- The map of derived tensor products induced by a sum. -/
theorem derivedTensorMap_add (φ ψ : P ⟶ Q) :
    (derivedTensorMap (φ + ψ) : derivedTensor hP ⟶ derivedTensor hQ) =
      derivedTensorMap φ + derivedTensorMap ψ := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C (up ℤ)) fun K ↦ ?_
  have h' : tensorHom (𝟙 K) (φ + ψ) = tensorHom (𝟙 K) φ + tensorHom (𝟙 K) ψ := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ mapBifunctor.hom_ext fun p q h ↦ ?_
    rw [HomologicalComplex.add_f_apply, Preadditive.comp_add]
    simp
  have h : (tensorComplexMap (φ + ψ)).app K =
      (tensorComplexMap φ).app K + (tensorComplexMap ψ).app K := h'
  rw [NatTrans.app_add, derivedTensorMap_app, derivedTensorMap_app, derivedTensorMap_app, h,
    Functor.map_add]
  simp

variable {C' : Type u'} [Category.{v'} C'] [Abelian C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [HasCountableCoproducts C'] [BraidedCategory C']
  [HasDerivedCategory.{w'} C'] (G : C ⥤ C') [G.Additive] [G.Monoidal]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) G]

/-- A monoidal functor commutes with the tensor product with a fixed complex. -/
def tensorComplexExchange (Q : CochainComplex C ℤ) :
    tensorComplex Q ⋙ G.mapHomologicalComplex (up ℤ) ≅
      G.mapHomologicalComplex (up ℤ) ⋙ tensorComplex ((G.mapHomologicalComplex (up ℤ)).obj Q) :=
  NatIso.ofComponents (fun K ↦ (tensorObjExchange G K Q).symm) fun {K K'} f ↦ by
    refine (Iso.comp_inv_eq _).2 (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (Iso.eq_inv_comp _).2 ?_
    have h := tensorObjExchange_naturality G f (𝟙 Q)
    rw [CategoryTheory.Functor.map_id] at h
    exact h.symm

variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (hQ' : CochainComplex.IsKFlat ((G.mapHomologicalComplex (up ℤ)).obj Q))

/-- An exact monoidal functor commutes with the derived tensor product with a K-flat complex that it
takes to a K-flat complex. -/
def derivedTensorExchange :
    derivedTensor hQ ⋙ G.mapDerivedCategory ≅ G.mapDerivedCategory ⋙ derivedTensor hQ' :=
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C (up ℤ))
    (DerivedCategory.Q ⋙ derivedTensor hQ ⋙ G.mapDerivedCategory)
    (DerivedCategory.Q ⋙ G.mapDerivedCategory ⋙ derivedTensor hQ') _ _
    (Functor.isoWhiskerRight (derivedTensorFactors hQ) G.mapDerivedCategory ≪≫
      Functor.isoWhiskerLeft (tensorComplex Q) G.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight (tensorComplexExchange G Q) DerivedCategory.Q ≪≫
      Functor.isoWhiskerLeft (G.mapHomologicalComplex (up ℤ)) (derivedTensorFactors hQ').symm ≪≫
      Functor.isoWhiskerRight G.mapDerivedCategoryFactors.symm (derivedTensor hQ'))

/-- The comparison of an exact monoidal functor with derived tensor products, on a complex. -/
theorem derivedTensorExchange_hom_app (K : CochainComplex C ℤ) :
    (derivedTensorExchange hQ G hQ').hom.app (DerivedCategory.Q.obj K) =
      G.mapDerivedCategory.map ((derivedTensorFactors hQ).hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app (tensorObj K Q) ≫
          DerivedCategory.Q.map (tensorObjExchange G K Q).inv ≫
            (derivedTensorFactors hQ').inv.app _ ≫
              (derivedTensor hQ').map (G.mapDerivedCategoryFactors.inv.app K) :=
  (Localization.liftNatTrans_app _ _ _ _ _ _ _ K).trans
    ((Category.id_comp _).trans (Category.comp_id _))

variable {G hP hQ hQ'} {hP' : CochainComplex.IsKFlat ((G.mapHomologicalComplex (up ℤ)).obj P)}

/-- The comparison of an exact monoidal functor with derived tensor products is natural in the
K-flat complex. -/
theorem derivedTensorExchange_naturality (φ : P ⟶ Q) (A : DerivedCategory C) :
    G.mapDerivedCategory.map ((derivedTensorMap φ : derivedTensor hP ⟶ derivedTensor hQ).app A) ≫
        (derivedTensorExchange hQ G hQ').hom.app A =
      (derivedTensorExchange hP G hP').hom.app A ≫
        (derivedTensorMap ((G.mapHomologicalComplex (up ℤ)).map φ)).app
          (G.mapDerivedCategory.obj A) := by
  suffices h : Functor.whiskerRight (derivedTensorMap φ) G.mapDerivedCategory ≫
      (derivedTensorExchange hQ G hQ').hom = (derivedTensorExchange hP G hP').hom ≫
        Functor.whiskerLeft G.mapDerivedCategory
          (derivedTensorMap ((G.mapHomologicalComplex (up ℤ)).map φ)) from congr($(h).app A)
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C (up ℤ)) fun K ↦ ?_
  have h := tensorObjExchange_naturality G (𝟙 K) φ
  rw [CategoryTheory.Functor.map_id] at h
  have h₁ := G.mapDerivedCategoryFactors.hom.naturality (tensorHom (𝟙 K) φ)
  have h₂ : (G.mapHomologicalComplex (up ℤ)).map (tensorHom (𝟙 K) φ) ≫
      (tensorObjExchange G K Q).inv = (tensorObjExchange G K P).inv ≫
        tensorHom (𝟙 _) ((G.mapHomologicalComplex (up ℤ)).map φ) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact h.symm
  have h₃ := (derivedTensorMap ((G.mapHomologicalComplex (up ℤ)).map φ) :
    derivedTensor hP' ⟶ derivedTensor hQ').naturality (G.mapDerivedCategoryFactors.inv.app K)
  refine (congrArg₂ (fun a b ↦ G.mapDerivedCategory.map a ≫ b) (derivedTensorMap_app φ K)
    (derivedTensorExchange_hom_app hQ G hQ' K)).trans (Eq.trans ?_
      (congrArg (· ≫ _) (derivedTensorExchange_hom_app hP G hP' K)).symm)
  exact map_comp_exchange ((derivedTensorFactors hQ).inv_hom_id_app K)
    ((derivedTensorFactors hP').inv_hom_id_app _) h₁
    (((DerivedCategory.Q.map_comp _ _).symm.trans (congrArg DerivedCategory.Q.map h₂)).trans
      (DerivedCategory.Q.map_comp _ _))
    (h₃.trans (congrArg (· ≫ _) (derivedTensorMap_app _ _)))

end Derived

end ComparisonTheorems.GeometricCanonicalBasis
