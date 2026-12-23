import Canon.Lemmas.GeometricCanonicalBasis.MayerVietoris
import Canon.Lemmas.GeometricCanonicalBasis.Kummer.SplitTriangle

/-!
# Gluing cohomology classes

Let `X` be the union of two open subschemes with the intersection `W`. The boundary of the
Mayer-Vietoris triangle makes a class of degree two on `X` from a class of degree one on `W`. This
is compatible with inverse images.

## Main definitions and results

* `AdicComplex.gluedClass`: the class on `X`.
* `AdicComplex.constantUnit_comp_map_gluedClass`: its action on direct images.
* `AdicComplex.pullbackClass_gluedClass`: its inverse image.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

namespace AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {X U V W X' U' V' W' : Scheme.{u}} {a : W ⟶ U} {b : W ⟶ V}
  {i : U ⟶ X} {j : V ⟶ X} {k : W ⟶ X} {a' : W' ⟶ U'} {b' : W' ⟶ V'}
  {i' : U' ⟶ X'} {j' : V' ⟶ X'} {k' : W' ⟶ X'}

/-- There are no morphisms from the shifted constant sheaf to the direct image of a constant
sheaf. -/
theorem eq_zero_of_shift_constant_direct (f : W ⟶ X) (g : (constant ℓ X)⟦(1 : ℤ)⟧ ⟶ direct ℓ f) :
    g = 0 := by
  have : (constant ℓ W).IsGE 0 :=
    inferInstanceAs (((Plus.singleFunctor (AdicSheaf ℓ W) 0).obj _).IsGE 0)
  have : (direct ℓ f).IsGE 0 :=
    inferInstanceAs (((AdicSheaf.pushforward ℓ f).rightDerivedFunctorPlus.obj _).IsGE 0)
  have : ((constant ℓ X)⟦(1 : ℤ)⟧).IsLE (-1) :=
    Plus.TStructure.t.isLE_shift ((Plus.singleFunctor (AdicSheaf ℓ X) 0).obj _) 0 1 (-1)
  exact Plus.TStructure.t.zero g (-1) 0

/-- The boundaries of two Mayer-Vietoris triangles are compatible with a morphism between the
coverings. -/
theorem comp_shift_constantUnit {ha : a ≫ i = k} {hb : b ≫ j = k}
    {δ : ShiftedHom (direct ℓ k) (constant ℓ X) (1 : ℤ)}
    (hδ : Triangle.mk (biprod.lift (constantUnit ℓ i) (constantUnit ℓ j))
      (biprod.desc (directMap a ha) (-directMap b hb)) δ ∈ distTriang (AdicComplex ℓ X))
    {ha' : a' ≫ i' = k'} {hb' : b' ≫ j' = k'}
    {δ' : ShiftedHom (direct ℓ k') (constant ℓ X') (1 : ℤ)}
    (hδ' : Triangle.mk (biprod.lift (constantUnit ℓ i') (constantUnit ℓ j'))
      (biprod.desc (directMap a' ha') (-directMap b' hb')) δ' ∈ distTriang (AdicComplex ℓ X'))
    (g : X' ⟶ X) {gU : U' ⟶ U} {gV : V' ⟶ V} {gW : W' ⟶ W} (hU : i' ≫ g = gU ≫ i)
    (hV : j' ≫ g = gV ≫ j) (hW : k' ≫ g = gW ≫ k) (haW : gW ≫ a = a' ≫ gU)
    (hbW : gW ≫ b = b' ≫ gV) :
    δ ≫ (constantUnit ℓ g)⟦(1 : ℤ)⟧' = directMap gW rfl ≫ (pushforwardComp' hW).inv.app _ ≫
      δ'.map (pushforward ℓ g) := by
  have h₁ : a' ≫ gU ≫ i = gW ≫ k := by rw [← reassoc_of% haW, ha]
  have h₂ : b' ≫ gV ≫ j = gW ≫ k := by rw [← reassoc_of% hbW, hb]
  refine mor₃_comp_eq hδ (triangle_directMap hδ' hU hV hW h₁ h₂)
    (b := biprod.map (directMap gU rfl) (directMap gV rfl)) ?_ ?_
    (eq_zero_of_shift_constant_direct (gW ≫ k))
  · change biprod.lift _ _ ≫ biprod.map _ _ = constantUnit ℓ g ≫ biprod.lift _ _
    refine biprod.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, biprod.map_fst, biprod.lift_fst_assoc, biprod.lift_fst,
        constantUnit_directMap]
    · simp only [Category.assoc, biprod.map_snd, biprod.lift_snd_assoc, biprod.lift_snd,
        constantUnit_directMap]
  · change biprod.desc _ _ ≫ directMap gW rfl = biprod.map _ _ ≫ biprod.desc _ _
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [biprod.inl_desc_assoc, biprod.inl_map_assoc, biprod.inl_desc,
        directMap_comp _ _ _ _ haW h₁, directMap_comp _ _ _ _ rfl h₁]
    · rw [biprod.inr_desc_assoc, biprod.inr_map_assoc, biprod.inr_desc, Preadditive.neg_comp,
        Preadditive.comp_neg, directMap_comp _ _ _ _ hbW h₂, directMap_comp _ _ _ _ rfl h₂]

/-- The class of degree two that the boundary `δ` of a covering makes from a class of degree one on
the intersection. -/
noncomputable def gluedClass (δ : ShiftedHom (direct ℓ k) (constant ℓ X) (1 : ℤ))
    (c : ShiftedHom (constant ℓ W) (constant ℓ W) (1 : ℤ)) :
    ShiftedHom (constant ℓ X) (constant ℓ X) (2 : ℤ) :=
  constantUnit ℓ k ≫ (c.map (pushforward ℓ k)).comp δ rfl

/-- The action of a glued class on the unit of a direct image. -/
theorem constantUnit_comp_map_gluedClass (δ : ShiftedHom (direct ℓ k) (constant ℓ X) (1 : ℤ))
    (c : ShiftedHom (constant ℓ W) (constant ℓ W) (1 : ℤ)) {S : Scheme.{u}} {f : X ⟶ S} {t : W ⟶ S}
    (w : k ≫ f = t) : constantUnit ℓ f ≫ (gluedClass δ c).map (pushforward ℓ f) =
      constantUnit ℓ t ≫ (c.map (pushforward ℓ t)).comp
        ((pushforwardComp' w).inv.app _ ≫ δ.map (pushforward ℓ f)) rfl := by
  have h₁ : constantUnit ℓ f ≫ (pushforward ℓ f).map (constantUnit ℓ k) =
      constantUnit ℓ t ≫ (pushforwardComp' w).inv.app _ := by
    rw [← constantUnit_comp' w]
    simp
  have h₂ : (pushforwardComp' w).inv.app _ ≫ (c.map (pushforward ℓ k)).map (pushforward ℓ f) =
      c.map (pushforward ℓ t) ≫ ((pushforwardComp' w).inv.app _)⟦(1 : ℤ)⟧' := by
    have := c.map_naturality (pushforwardComp' w).inv
    rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map] at this
    exact this.symm
  have h₃ : (gluedClass δ c).map (pushforward ℓ f) = (pushforward ℓ f).map (constantUnit ℓ k) ≫
      ((c.map (pushforward ℓ k)).map (pushforward ℓ f)).comp (δ.map (pushforward ℓ f)) rfl := by
    rw [← ShiftedHom.map_comp, gluedClass, ShiftedHom.map, ShiftedHom.map, Functor.map_comp,
      Category.assoc]
    rfl
  rw [h₃, reassoc_of% h₁]
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₂]

/-- The inverse image of a glued class is the glued class of the inverse image. -/
theorem pullbackClass_gluedClass {δ : ShiftedHom (direct ℓ k) (constant ℓ X) (1 : ℤ)}
    {δ' : ShiftedHom (direct ℓ k') (constant ℓ X') (1 : ℤ)} {g : X' ⟶ X} {gW : W' ⟶ W}
    (hW : k' ≫ g = gW ≫ k) (h : δ ≫ (constantUnit ℓ g)⟦(1 : ℤ)⟧' =
      directMap gW rfl ≫ (pushforwardComp' hW).inv.app _ ≫ δ'.map (pushforward ℓ g))
    (c : ShiftedHom (constant ℓ W) (constant ℓ W) (1 : ℤ)) :
    pullbackClass g (gluedClass δ c) = gluedClass δ' (pullbackClass gW c) := by
  apply eq_of_constantUnit_comp_map_eq g
  have h₁ : (c.map (pushforward ℓ k)).comp δ rfl ≫ (constantUnit ℓ g)⟦(2 : ℤ)⟧' =
      (c.map (pushforward ℓ k)).comp (δ ≫ (constantUnit ℓ g)⟦(1 : ℤ)⟧' ) rfl := by
    have := (shiftFunctorAdd' (AdicComplex ℓ X) (1 : ℤ) 1 2 rfl).inv.naturality (constantUnit ℓ g)
    simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]
    exact congrArg (_ ≫ _ ≫ ·) this.symm
  rw [constantUnit_comp_map_pullbackClass, constantUnit_comp_map_gluedClass δ' _ hW, gluedClass,
    Category.assoc, h₁, h]
  have h₂ := map_directMap gW (rfl : gW ≫ k = _) c
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]
  rw [← constantUnit_directMap gW (rfl : gW ≫ k = _), Category.assoc, reassoc_of% h₂]

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
