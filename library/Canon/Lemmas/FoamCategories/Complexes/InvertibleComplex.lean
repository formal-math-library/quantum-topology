/-
Invertible complexes of 1-morphisms.
-/
import Canon.Lemmas.FoamCategories.Complexes.HorizontalLaws
import Canon.Lemmas.Homology.MapBifunctorMap

/-!
# Invertible complexes of 1-morphisms

A chain map of the factors gives a map of horizontal composites (`FoamCat.hcompComplexMap`), and
the associator and the left unitor are natural for these maps.  So if a bounded complex `C` of
1-morphisms to `c` has an inverse up to homotopy and the identity 1-morphism of `c` has only the
idempotents `0` and `1`, then an idempotent of `C` up to homotopy is homotopic to `0` or to the
identity (`FoamCat.homotopic_zero_or_id_of_invertible`).  If moreover there are no morphisms back
from a term of `C` to the previous one, a differential of `C` vanishes only next to a zero term
(`FoamCat.isZero_or_isZero_of_d_eq_zero`).
-/

open CategoryTheory Bicategory Limits HomologicalComplex

noncomputable section

universe w v u

namespace FoamCat

section Naturality

variable {C₁ C₂ C₁₂ C₂₃ C₃ C₄ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category C₄]
  [Category C₁₂] [Category C₂₃] [HasZeroMorphisms C₁] [HasZeroMorphisms C₂]
  [HasZeroMorphisms C₃] [Preadditive C₁₂] [Preadditive C₂₃] [Preadditive C₄]
  {F₁₂ : C₁ ⥤ C₂ ⥤ C₁₂} {G : C₁₂ ⥤ C₃ ⥤ C₄} {F : C₁ ⥤ C₂₃ ⥤ C₄} {G₂₃ : C₂ ⥤ C₃ ⥤ C₂₃}
  [F₁₂.PreservesZeroMorphisms] [∀ X₁, (F₁₂.obj X₁).PreservesZeroMorphisms]
  [G.Additive] [∀ X₁₂, (G.obj X₁₂).PreservesZeroMorphisms]
  [G₂₃.PreservesZeroMorphisms] [∀ X₂, (G₂₃.obj X₂).PreservesZeroMorphisms]
  [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).Additive]
  (α : bifunctorComp₁₂ F₁₂ G ≅ bifunctorComp₂₃ F G₂₃)
  {K₁ L₁ : CochainComplex C₁ ℤ} {K₂ L₂ : CochainComplex C₂ ℤ} {K₃ L₃ : CochainComplex C₃ ℤ}
  (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂) (h : K₃ ⟶ L₃)
  [HasMapBifunctor K₁ K₂ F₁₂ (ComplexShape.up ℤ)] [HasMapBifunctor K₂ K₃ G₂₃ (ComplexShape.up ℤ)]
  [HasMapBifunctor L₁ L₂ F₁₂ (ComplexShape.up ℤ)] [HasMapBifunctor L₂ L₃ G₂₃ (ComplexShape.up ℤ)]
  [HasMapBifunctor (mapBifunctor K₁ K₂ F₁₂ (ComplexShape.up ℤ)) K₃ G (ComplexShape.up ℤ)]
  [HasMapBifunctor K₁ (mapBifunctor K₂ K₃ G₂₃ (ComplexShape.up ℤ)) F (ComplexShape.up ℤ)]
  [HasMapBifunctor (mapBifunctor L₁ L₂ F₁₂ (ComplexShape.up ℤ)) L₃ G (ComplexShape.up ℤ)]
  [HasMapBifunctor L₁ (mapBifunctor L₂ L₃ G₂₃ (ComplexShape.up ℤ)) F (ComplexShape.up ℤ)]
  [HasGoodTrifunctor₁₂Obj F₁₂ G K₁ K₂ K₃ (ComplexShape.up ℤ) (ComplexShape.up ℤ)]
  [HasGoodTrifunctor₂₃Obj F G₂₃ K₁ K₂ K₃ (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    (ComplexShape.up ℤ)]
  [HasGoodTrifunctor₁₂Obj F₁₂ G L₁ L₂ L₃ (ComplexShape.up ℤ) (ComplexShape.up ℤ)]
  [HasGoodTrifunctor₂₃Obj F G₂₃ L₁ L₂ L₃ (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    (ComplexShape.up ℤ)]

/-- The associator of composites of complexes is natural. -/
theorem mapBifunctorAssociator_naturality :
    mapBifunctorMap (mapBifunctorMap f g F₁₂ (ComplexShape.up ℤ)) h G (ComplexShape.up ℤ) ≫
        (mapBifunctorAssociator α L₁ L₂ L₃ (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)).hom =
      (mapBifunctorAssociator α K₁ K₂ K₃ (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)).hom ≫
        mapBifunctorMap f (mapBifunctorMap g h G₂₃ (ComplexShape.up ℤ)) F (ComplexShape.up ℤ) := by
  ext n : 1
  apply mapBifunctor₁₂.hom_ext
  intro i j l hh
  have hh' : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    (i + j, l) = n := hh
  have hh'' : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    (i, j + l) = n :=
    (add_assoc i j l).symm.trans hh
  simp only [HomologicalComplex.comp_f, mapBifunctorAssociator, Hom.isoOfComponents_hom_f,
    ι_mapBifunctorAssociatorX_hom_assoc]
  rw [mapBifunctor₁₂.ι_eq F₁₂ G K₁ K₂ K₃ (ComplexShape.up ℤ) (ComplexShape.up ℤ) i j l
      (i + j) n rfl hh',
    mapBifunctor₂₃.ι_eq F G₂₃ K₁ K₂ K₃ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      i j l (j + l) n rfl hh'']
  simp only [Category.assoc]
  erw [ι_mapBifunctorMap_assoc, Category.assoc, ι_mapBifunctorMap]
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, ι_mapBifunctorMap, ← NatTrans.naturality_assoc]
  erw [(F.map (f.f i)).naturality_assoc, ← (F.obj (L₁.X i)).map_comp_assoc, ι_mapBifunctorMap]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  have e := ι_mapBifunctorAssociatorX_hom α L₁ L₂ L₃ (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    (ComplexShape.up ℤ) i j l n hh
  rw [mapBifunctor₁₂.ι_eq F₁₂ G L₁ L₂ L₃ (ComplexShape.up ℤ) (ComplexShape.up ℤ) i j l
      (i + j) n rfl hh',
    mapBifunctor₂₃.ι_eq F G₂₃ L₁ L₂ L₃ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      i j l (j + l) n rfl hh''] at e
  simp only [Category.assoc] at e
  erw [e]
  have e₁ := NatTrans.naturality_app_app α.hom (f.f i) (K₂.X j) (K₃.X l)
  have e₂ := NatTrans.naturality_app (α.hom.app (L₁.X i)) (K₃.X l) (g.f j)
  have e₃ := ((α.hom.app (L₁.X i)).app (L₂.X j)).naturality (h.f l)
  simp only [bifunctorComp₁₂, bifunctorComp₁₂Obj, bifunctorComp₂₃, bifunctorComp₂₃Obj] at e₁ e₂ e₃
  erw [← reassoc_of% e₁, ← reassoc_of% e₂, ← reassoc_of% e₃]
  erw [(G.map ((F₁₂.map (f.f i)).app (K₂.X j))).naturality_assoc,
    (G.map ((F₁₂.obj (L₁.X i)).map (g.f j))).naturality_assoc]
  rfl

end Naturality

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B] {a b c d : B}

/-- The map of horizontal composites induced by maps of the factors. -/
def hcompComplexMap {K K' : BoundedHomComplex a b} {L L' : BoundedHomComplex b c}
    (f : K.1 ⟶ K'.1) (g : L.1 ⟶ L'.1) : (hcompComplex K L).1 ⟶ (hcompComplex K' L').1 :=
  haveI := precomposing_additive a b c
  haveI : ∀ x : a ⟶ b, ((precomposing a b c).obj x).Additive := precomposing_obj_additive a b c
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K'.2 L'.2
  mapBifunctorMap f g (precomposing a b c) (ComplexShape.up ℤ)

/-- The map of identities is the identity. -/
theorem hcompComplexMap_id (K : BoundedHomComplex a b) (L : BoundedHomComplex b c) :
    hcompComplexMap (𝟙 K.1) (𝟙 L.1) = 𝟙 (hcompComplex K L).1 :=
  haveI := precomposing_additive a b c
  haveI : ∀ x : a ⟶ b, ((precomposing a b c).obj x).Additive := precomposing_obj_additive a b c
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  mapBifunctorMap_id _ _ _ _

/-- The map of composites is the composite of the maps. -/
theorem hcompComplexMap_comp {K K' K'' : BoundedHomComplex a b} {L L' L'' : BoundedHomComplex b c}
    (f : K.1 ⟶ K'.1) (f' : K'.1 ⟶ K''.1) (g : L.1 ⟶ L'.1) (g' : L'.1 ⟶ L''.1) :
    hcompComplexMap (f ≫ f') (g ≫ g') = hcompComplexMap f g ≫ hcompComplexMap f' g' :=
  haveI := precomposing_additive a b c
  haveI : ∀ x : a ⟶ b, ((precomposing a b c).obj x).Additive := precomposing_obj_additive a b c
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K'.2 L'.2
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K''.2 L''.2
  mapBifunctorMap_comp _ _ f f' g g'

/-- The map with a zero second factor is zero. -/
theorem hcompComplexMap_zero {K K' : BoundedHomComplex a b} {L L' : BoundedHomComplex b c}
    (f : K.1 ⟶ K'.1) : hcompComplexMap f (0 : L.1 ⟶ L'.1) = 0 := by
  have := precomposing_additive a b c
  have : ∀ x : a ⟶ b, ((precomposing a b c).obj x).Additive := precomposing_obj_additive a b c
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K'.2 L'.2
  ext n : 1
  apply mapBifunctor.hom_ext
  intro i j h
  refine (ι_mapBifunctorMap f 0 (precomposing a b c) (ComplexShape.up ℤ) i j n h).trans ?_
  simp
  exact comp_zero.trans comp_zero.symm

/-- Homotopic maps of the factors give homotopic maps of the composites. -/
def hcompComplexMapHomotopy {K K' : BoundedHomComplex a b} {L L' : BoundedHomComplex b c}
    {f f' : K.1 ⟶ K'.1} {g g' : L.1 ⟶ L'.1} (h : Homotopy f f') (h' : Homotopy g g') :
    Homotopy (hcompComplexMap f g) (hcompComplexMap f' g') :=
  haveI := precomposing_additive a b c
  haveI : ∀ x : a ⟶ b, ((precomposing a b c).obj x).Additive := precomposing_obj_additive a b c
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K'.2 L'.2
  (mapBifunctorMapHomotopy₁ h g _ _).trans (mapBifunctorMapHomotopy₂ f' h' _ _)

/-- The associator is natural. -/
theorem hcompComplexAssociator_naturality {K K' : BoundedHomComplex a b}
    {L L' : BoundedHomComplex b c} {M M' : BoundedHomComplex c d}
    (f : K.1 ⟶ K'.1) (g : L.1 ⟶ L'.1) (h : M.1 ⟶ M'.1) :
    hcompComplexMap (hcompComplexMap f g) h ≫ (hcompComplexAssociator K' L' M').hom =
      (hcompComplexAssociator K L M).hom ≫ hcompComplexMap f (hcompComplexMap g h) := by
  have := precomposing_additive a b c
  have := precomposing_additive b c d
  have := precomposing_additive a b d
  have := precomposing_additive a c d
  have : ∀ x : a ⟶ b, ((precomposing a b c).obj x).Additive := precomposing_obj_additive a b c
  have : ∀ x : b ⟶ c, ((precomposing b c d).obj x).Additive := precomposing_obj_additive b c d
  have : ∀ x : a ⟶ b, ((precomposing a b d).obj x).Additive := precomposing_obj_additive a b d
  have : ∀ x : a ⟶ c, ((precomposing a c d).obj x).Additive := precomposing_obj_additive a c d
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K'.2 L'.2
  have := hasMapBifunctor_of_isBounded (precomposing b c d) L.2 M.2
  have := hasMapBifunctor_of_isBounded (precomposing b c d) L'.2 M'.2
  have : HasMapBifunctor (mapBifunctor K.1 L.1 (precomposing a b c) (ComplexShape.up ℤ)) M.1
      (precomposing a c d) (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded (precomposing a c d) (hcompComplex K L).2 M.2
  have : HasMapBifunctor (mapBifunctor K'.1 L'.1 (precomposing a b c) (ComplexShape.up ℤ)) M'.1
      (precomposing a c d) (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded (precomposing a c d) (hcompComplex K' L').2 M'.2
  have : HasMapBifunctor K.1 (mapBifunctor L.1 M.1 (precomposing b c d) (ComplexShape.up ℤ))
      (precomposing a b d) (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded (precomposing a b d) K.2 (hcompComplex L M).2
  have : HasMapBifunctor K'.1 (mapBifunctor L'.1 M'.1 (precomposing b c d) (ComplexShape.up ℤ))
      (precomposing a b d) (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded (precomposing a b d) K'.2 (hcompComplex L' M').2
  have := hasGoodTrifunctor₁₂Obj_of_isBounded (precomposing a b c) (precomposing a c d)
    K.1 L.1 M.1 K.2 L.2
  have := hasGoodTrifunctor₂₃Obj_of_isBounded (precomposing a b d) (precomposing b c d)
    K.1 L.1 M.1 L.2 M.2
  have := hasGoodTrifunctor₁₂Obj_of_isBounded (precomposing a b c) (precomposing a c d)
    K'.1 L'.1 M'.1 K'.2 L'.2
  have := hasGoodTrifunctor₂₃Obj_of_isBounded (precomposing a b d) (precomposing b c d)
    K'.1 L'.1 M'.1 L'.2 M'.2
  exact mapBifunctorAssociator_naturality _ f g h

/-- The left unitor is natural. -/
theorem hcompComplexLeftUnitor_naturality {L L' : BoundedHomComplex a b} (g : L.1 ⟶ L'.1) :
    hcompComplexMap (𝟙 (identityComplex a).1) g ≫ (hcompComplexLeftUnitor L').hom =
      (hcompComplexLeftUnitor L).hom ≫ g := by
  have := precomposing_additive a a b
  have : ∀ x : a ⟶ a, ((precomposing a a b).obj x).Additive := precomposing_obj_additive a a b
  have : HasZeroObject (a ⟶ a) := hasZeroObject_of_hasFiniteBiproducts _
  have : ∀ L : BoundedHomComplex a b,
      HasMapBifunctor ((single (a ⟶ a) (ComplexShape.up ℤ) 0).obj (𝟙 a)) L.1
        (precomposing a a b) (ComplexShape.up ℤ) := fun L =>
    hasMapBifunctor_of_isBounded (precomposing a a b) (identityComplex a).2 L.2
  rw [← cancel_epi (hcompComplexLeftUnitor L).inv, Iso.inv_hom_id_assoc]
  ext m : 1
  change ((λ_ (L.1.X m)).inv ≫
    (mapBifunctorSingleHom (precomposing a a b) (𝟙 a) L.1).f m) ≫
      (mapBifunctorMap (𝟙 _) g (precomposing a a b) (ComplexShape.up ℤ)).f m ≫
        (mapBifunctorSingleIso (precomposing a a b) (𝟙 a) L'.1).inv.f m ≫
          (λ_ (L'.1.X m)).hom = g.f m
  have e : (mapBifunctorSingleHom (precomposing a a b) (𝟙 a) L.1).f m ≫
      (mapBifunctorMap (𝟙 _) g (precomposing a a b) (ComplexShape.up ℤ)).f m =
      ((precomposing a a b).obj (𝟙 a)).map (g.f m) ≫
        (mapBifunctorSingleHom (precomposing a a b) (𝟙 a) L'.1).f m := by
    simp only [mapBifunctorSingleHom]
    erw [Category.assoc, ι_mapBifunctorMap, HomologicalComplex.id_f,
      CategoryTheory.Functor.map_id, NatTrans.id_app]
    refine (Category.id_comp _).trans ((Category.id_comp _).trans ?_)
    exact congrArg (((precomposing a a b).obj (𝟙 a)).map (g.f m) ≫ ·) (Category.id_comp _).symm
  erw [Category.assoc, reassoc_of% e]
  have hi : (mapBifunctorSingleHom (precomposing a a b) (𝟙 a) L'.1).f m ≫
      (mapBifunctorSingleIso (precomposing a a b) (𝟙 a) L'.1).inv.f m = 𝟙 _ :=
    congrArg (fun φ => φ.f m) (mapBifunctorSingleIso (precomposing a a b) (𝟙 a) L'.1).hom_inv_id
  erw [Category.assoc, reassoc_of% hi]
  change (λ_ (L.1.X m)).inv ≫ (𝟙 a ◁ g.f m) ≫ (λ_ (L'.1.X m)).hom = g.f m
  simp

/-- The endomorphisms of an object in degree `0` are homotopic only when they are equal. -/
theorem eq_of_homotopy_single {V : Type*} [Category V] [Preadditive V] [HasZeroObject V] {X Y : V}
    {f g : (single V (ComplexShape.up ℤ) 0).obj X ⟶ (single V (ComplexShape.up ℤ) 0).obj Y}
    (h : Homotopy f g) : f = g := by
  ext
  simpa [dNext, prevD] using h.comm 0

/-- Composition with an invertible complex is faithful up to homotopy. -/
theorem nonempty_homotopy_of_hcompComplexMap {d : B} {C C' : BoundedHomComplex b d}
    {K : BoundedHomComplex c b} {L : BoundedHomComplex b c}
    (eLK : HomotopyEquiv (hcompComplex L K).1 (identityComplex b).1) {σ ρ : C.1 ⟶ C'.1}
    (H : Homotopy (hcompComplexMap (𝟙 K.1) σ) (hcompComplexMap (𝟙 K.1) ρ)) :
    Nonempty (Homotopy σ ρ) := by
  have h₁ : Homotopy (hcompComplexMap (𝟙 (hcompComplex L K).1) σ)
      (hcompComplexMap (𝟙 (hcompComplex L K).1) ρ) := by
    have e : ∀ τ : C.1 ⟶ C'.1, hcompComplexMap (𝟙 (hcompComplex L K).1) τ =
        (hcompComplexAssociator L K C).hom ≫ hcompComplexMap (𝟙 L.1) (hcompComplexMap (𝟙 K.1) τ) ≫
          (hcompComplexAssociator L K C').inv := fun τ => by
      rw [← Category.assoc, ← hcompComplexAssociator_naturality, hcompComplexMap_id,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact (Homotopy.ofEq (e σ)).trans
      ((((hcompComplexMapHomotopy (Homotopy.refl (𝟙 L.1)) H).compRight _).compLeft _).trans
        (Homotopy.ofEq (e ρ).symm))
  have h₂ : ∀ τ : C.1 ⟶ C'.1, Homotopy
      (hcompComplexMap eLK.inv (𝟙 C.1) ≫ hcompComplexMap (𝟙 (hcompComplex L K).1) τ ≫
        hcompComplexMap eLK.hom (𝟙 C'.1))
      (hcompComplexMap (𝟙 (identityComplex b).1) τ) := fun τ =>
    (Homotopy.ofEq (by
      rw [← hcompComplexMap_comp, ← hcompComplexMap_comp, Category.id_comp, Category.id_comp,
        Category.comp_id])).trans
      (hcompComplexMapHomotopy eLK.homotopyInvHomId (Homotopy.refl τ))
  have h₃ : Homotopy (hcompComplexMap (𝟙 (identityComplex b).1) σ)
      (hcompComplexMap (𝟙 (identityComplex b).1) ρ) :=
    ((h₂ σ).symm.trans ((h₁.compRight _).compLeft _)).trans (h₂ ρ)
  have e : ∀ τ : C.1 ⟶ C'.1, τ = (hcompComplexLeftUnitor C).inv ≫
      hcompComplexMap (𝟙 (identityComplex b).1) τ ≫ (hcompComplexLeftUnitor C').hom := fun τ => by
    rw [hcompComplexLeftUnitor_naturality, Iso.inv_hom_id_assoc]
  exact ⟨(Homotopy.ofEq (e σ)).trans (((h₃.compRight _).compLeft _).trans
    (Homotopy.ofEq (e ρ).symm))⟩

/-- An idempotent of a complex homotopy equivalent to an object with only the idempotents `0` and
`1` is homotopic to `0` or to the identity. -/
theorem homotopic_zero_or_id_of_single {V : Type*} [Category V] [Preadditive V] [HasZeroObject V]
    {g : V} (hid : ∀ ψ : g ⟶ g, ψ ≫ ψ = ψ → ψ = 0 ∨ ψ = 𝟙 g) {A : CochainComplex V ℤ}
    (e : HomotopyEquiv A ((single V (ComplexShape.up ℤ) 0).obj g)) {P : A ⟶ A} (hP : P ≫ P = P) :
    Nonempty (Homotopy P 0) ∨ Nonempty (Homotopy P (𝟙 A)) := by
  let ψ := e.inv ≫ P ≫ e.hom
  have hψ : ψ ≫ ψ = ψ := eq_of_homotopy_single <|
    (Homotopy.ofEq (show ψ ≫ ψ = (e.inv ≫ P) ≫ (e.hom ≫ e.inv) ≫ P ≫ e.hom by
      simp [ψ, Category.assoc])).trans
      (((e.homotopyHomInvId.compRight (P ≫ e.hom)).compLeft (e.inv ≫ P)).trans
        (Homotopy.ofEq (show (e.inv ≫ P) ≫ 𝟙 _ ≫ P ≫ e.hom = ψ by
          simp [ψ, Category.assoc, reassoc_of% hP])))
  have hback : Homotopy P (e.hom ≫ ψ ≫ e.inv) :=
    (Homotopy.ofEq (show P = 𝟙 _ ≫ P ≫ 𝟙 _ by simp)).trans
      ((e.homotopyHomInvId.symm.compRight _).trans
        (((e.homotopyHomInvId.symm.compLeft P).compLeft (e.hom ≫ e.inv)).trans
          (Homotopy.ofEq (by simp [ψ, Category.assoc]))))
  obtain ⟨χ, hχ⟩ := (HomologicalComplex.single V (ComplexShape.up ℤ) 0).map_surjective ψ
  have hχ₂ : χ ≫ χ = χ := (HomologicalComplex.single V (ComplexShape.up ℤ) 0).map_injective
    (by rw [Functor.map_comp, hχ]; exact hψ)
  obtain rfl | rfl := hid χ hχ₂
  · refine .inl ⟨hback.trans (Homotopy.ofEq ?_)⟩
    simp [← hχ]
  · refine .inr ⟨hback.trans ((Homotopy.ofEq ?_).trans e.homotopyHomInvId)⟩
    simp [← hχ]

/-- If the identity 1-morphism of `c` has only the idempotents `0` and `1`, an idempotent of an
invertible complex to `c` is homotopic to `0` or to the identity. -/
theorem homotopic_zero_or_id_of_invertible {C : BoundedHomComplex b c} {K : BoundedHomComplex c b}
    (eKC : HomotopyEquiv (hcompComplex K C).1 (identityComplex c).1)
    (eCK : HomotopyEquiv (hcompComplex C K).1 (identityComplex b).1)
    (hid : ∀ ψ : 𝟙 c ⟶ 𝟙 c, ψ ≫ ψ = ψ → ψ = 0 ∨ ψ = 𝟙 _) {π : C.1 ⟶ C.1}
    (hπ : π ≫ π = π) : Nonempty (Homotopy π 0) ∨ Nonempty (Homotopy π (𝟙 C.1)) := by
  have : HasZeroObject (c ⟶ c) := hasZeroObject_of_hasFiniteBiproducts _
  have hP : hcompComplexMap (𝟙 K.1) π ≫ hcompComplexMap (𝟙 K.1) π = hcompComplexMap (𝟙 K.1) π := by
    simp only [← hcompComplexMap_comp, Category.id_comp, hπ]
  rcases homotopic_zero_or_id_of_single hid eKC hP with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
  · exact .inl (nonempty_homotopy_of_hcompComplexMap eCK
      (h.trans (Homotopy.ofEq (hcompComplexMap_zero _).symm)))
  · exact .inr (nonempty_homotopy_of_hcompComplexMap eCK
      (h.trans (Homotopy.ofEq (hcompComplexMap_id K C).symm)))

/-- If the identity 1-morphism of `c` has only the idempotents `0` and `1` and an invertible
complex to `c` has no morphisms back from a term to the previous one, then a vanishing
differential is next to a zero term. -/
theorem isZero_or_isZero_of_d_eq_zero {C : BoundedHomComplex b c} {K : BoundedHomComplex c b}
    (eKC : HomotopyEquiv (hcompComplex K C).1 (identityComplex c).1)
    (eCK : HomotopyEquiv (hcompComplex C K).1 (identityComplex b).1)
    (hid : ∀ ψ : 𝟙 c ⟶ 𝟙 c, ψ ≫ ψ = ψ → ψ = 0 ∨ ψ = 𝟙 _)
    (hback : ∀ q (f : C.1.X (q + 1) ⟶ C.1.X q), f = 0) {p : ℤ} (hd : C.1.d p (p + 1) = 0) :
    IsZero (C.1.X p) ∨ IsZero (C.1.X (p + 1)) := by
  let π : C.1 ⟶ C.1 :=
    { f := fun q => if q ≤ p then 𝟙 _ else 0
      comm' := fun q q' hq => by
        obtain rfl : q + 1 = q' := hq
        rcases lt_trichotomy q p with hqp | rfl | hqp
        · simp [hqp.le, show q + 1 ≤ p by omega]
        · simp [hd]
        · simp [show ¬ q ≤ p by omega, show ¬ q + 1 ≤ p by omega] }
  have heq : ∀ {f g : C.1 ⟶ C.1}, Homotopy f g → ∀ q, f.f q = g.f q := fun {f g} h q => by
    have hz : ∀ i j, h.hom i j = 0 := fun i j => by
      by_cases hji : (ComplexShape.up ℤ).Rel j i
      · obtain rfl : j + 1 = i := hji
        exact hback j _
      · exact h.zero i j hji
    rw [h.comm q, prevD, dNext]
    simp [hz]
  rcases homotopic_zero_or_id_of_invertible eKC eCK hid (π := π) (by
      ext q
      by_cases hq : q ≤ p <;> simp [π, hq]) with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
  · refine .inl ((IsZero.iff_id_eq_zero _).2 ?_)
    simpa [π] using heq h p
  · refine .inr ((IsZero.iff_id_eq_zero _).2 ?_)
    simpa [π, eq_comm] using heq h (p + 1)

end FoamCat

end
