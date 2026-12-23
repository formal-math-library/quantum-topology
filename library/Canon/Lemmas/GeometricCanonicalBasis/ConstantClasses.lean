import Canon.Lemmas.GeometricCanonicalBasis.BaseChangeShift
import Canon.Lemmas.GeometricCanonicalBasis.ConstantBaseChange
import Canon.Lemmas.GeometricCanonicalBasis.LineClass
import Canon.Lemmas.GeometricCanonicalBasis.Linear
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Complex

/-!
# Cohomology classes and direct images of constant sheaves

A morphism `f` of schemes over `S` gives a map of the direct images of the constant sheaves, the
restriction along `f`, and cohomology classes act on these direct images.

## Main definitions

* `AdicComplex.direct`: the direct image of the constant sheaf.
* `AdicComplex.directMap`: the restriction along a morphism.

## Main results

* `AdicComplex.map_directMap`: restrictions are compatible with classes.
* `AdicComplex.exists_directMap_comp_eq`: a class that vanishes outside a closed subscheme acts
  through the restriction to this subscheme.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

section Adj

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] {G : C ⥤ D}
  {F : D ⥤ C} [G.CommShift ℤ] [F.CommShift ℤ] (adj : G ⊣ F) {A : C} {B : D} {m : ℤ}

omit [G.CommShift ℤ] in
/-- The adjoint of a composition with a shifted morphism. -/
theorem homEquiv_comp_map (φ : G.obj A ⟶ B) (d : ShiftedHom B B m) :
    adj.homEquiv _ _ φ ≫ d.map F = adj.homEquiv _ _ (φ ≫ d) ≫ (F.commShiftIso m).hom.app B := by
  rw [ShiftedHom.map, Adjunction.homEquiv_naturality_right, Category.assoc]

omit [G.CommShift ℤ] in
/-- An endomorphism is determined by its composition with an adjoint morphism. -/
theorem eq_of_homEquiv_comp_map_eq (φ : G.obj A ≅ B) {d d' : ShiftedHom B B m}
    (h : adj.homEquiv _ _ φ.hom ≫ d.map F = adj.homEquiv _ _ φ.hom ≫ d'.map F) : d = d' := by
  rw [homEquiv_comp_map, homEquiv_comp_map, cancel_mono] at h
  exact (cancel_epi φ.hom).1 ((adj.homEquiv _ _).injective h)

/-- A shifted endomorphism and its image under the left adjoint correspond to each other along an
adjoint morphism. -/
theorem homEquiv_comp_map_conj [adj.CommShift ℤ] (φ : G.obj A ≅ B) (c : ShiftedHom A A m) :
    adj.homEquiv _ _ φ.hom ≫ ShiftedHom.map (X := B) (Y := B) (φ.inv ≫ c.map G ≫ φ.hom⟦m⟧' ) F =
      c ≫ (adj.homEquiv _ _ φ.hom)⟦m⟧' := by
  have h := F.commShiftIso_hom_naturality φ.hom m
  rw [homEquiv_comp_map, Iso.hom_inv_id_assoc, ShiftedHom.map, Adjunction.homEquiv_unit,
    Adjunction.homEquiv_unit, Functor.map_comp (shiftFunctor C m), adj.shift_unit_app]
  simp only [Functor.map_comp, Category.assoc]
  rw [h, ← adj.unit_naturality_assoc]

end Adj

section Functors

variable {C₁ C₂ C₃ D : Type*} [Category* C₁] [Category* C₂] [Category* C₃] [Category* D]
  {P₁ : C₁ ⥤ D} {P₂ : C₂ ⥤ D} {P₃ : C₃ ⥤ D} {F : C₂ ⥤ C₁} {G : C₃ ⥤ C₂} {H : C₃ ⥤ C₁}

/-- The composition of two morphisms that are given by morphisms between functors. -/
theorem map_comp_app_comp_map_comp_app {α : F ⋙ P₁ ⟶ P₂} {β : G ⋙ P₂ ⟶ P₃} {γ : G ⋙ F ⟶ H}
    {δ : H ⋙ P₁ ⟶ P₃} {A₁ : C₁} {A₂ : C₂} {A₃ : C₃} {a : A₁ ⟶ F.obj A₂} {b : A₂ ⟶ G.obj A₃}
    {c : A₁ ⟶ H.obj A₃} (h : a ≫ F.map b ≫ γ.app A₃ = c)
    (h' : P₁.map (γ.app A₃) ≫ δ.app A₃ = α.app (G.obj A₃) ≫ β.app A₃) :
    (P₁.map a ≫ α.app A₂) ≫ P₂.map b ≫ β.app A₃ = P₁.map c ≫ δ.app A₃ := by
  have := α.naturality b
  simp only [Functor.comp_obj, Functor.comp_map] at this
  rw [Category.assoc, ← reassoc_of% this, ← h', ← h]
  simp

/-- Morphisms that are given by a morphism between functors are compatible with shifted
endomorphisms. -/
theorem map_comp_shift_comp_app [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift D ℤ] [P₁.CommShift ℤ]
    [P₂.CommShift ℤ] [F.CommShift ℤ] {α : F ⋙ P₁ ⟶ P₂} [NatTrans.CommShift α ℤ] {A : C₁} {B : C₂}
    {m : ℤ} {u : A ⟶ F.obj B} {c : ShiftedHom A A m} {d : ShiftedHom B B m}
    (h : u ≫ d.map F = c ≫ u⟦m⟧' ) :
    c.map P₁ ≫ (P₁.map u ≫ α.app B)⟦m⟧' = (P₁.map u ≫ α.app B) ≫ d.map P₂ := by
  have h₁ := NatTrans.shift_app_comm α m B
  have h₂ := P₁.commShiftIso_hom_naturality u m
  have h₃ := congrArg P₁.map h
  have h₄ := α.naturality d
  rw [Functor.commShiftIso_comp_hom_app] at h₁
  simp only [ShiftedHom.map, Functor.map_comp, Functor.comp_obj, Functor.comp_map,
    Category.assoc] at *
  rw [← reassoc_of% h₂, ← reassoc_of% h₃, h₁, reassoc_of% h₄]

end Functors

namespace AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {W X Y Z S : Scheme.{u}} {m : ℤ}

/-- The inverse image of a class is the class with the same action on the constant sheaf of the
base. -/
theorem constantUnit_comp_map_pullbackClass (f : Y ⟶ X)
    (c : ShiftedHom (constant ℓ X) (constant ℓ X) m) :
    constantUnit ℓ f ≫ (pullbackClass f c).map (pushforward ℓ f) = c ≫ (constantUnit ℓ f)⟦m⟧' :=
  homEquiv_comp_map_conj (pullbackPushforwardAdjunction ℓ f) (pullbackConstantIso ℓ f) c

/-- A class is determined by its action on the direct image of the constant sheaf. -/
theorem eq_of_constantUnit_comp_map_eq (f : Y ⟶ X)
    {c c' : ShiftedHom (constant ℓ Y) (constant ℓ Y) m}
    (h : constantUnit ℓ f ≫ c.map (pushforward ℓ f) = constantUnit ℓ f ≫ c'.map (pushforward ℓ f)) :
    c = c' :=
  eq_of_homEquiv_comp_map_eq (pullbackPushforwardAdjunction ℓ f) (pullbackConstantIso ℓ f) h

/-- The direct image of the constant sheaf. -/
noncomputable abbrev direct (ℓ : ℕ) [Fact ℓ.Prime] (p : X ⟶ S) : AdicComplex ℓ S :=
  (pushforward ℓ p).obj (constant ℓ X)

/-- The map of direct images that belongs to a morphism over `S`. -/
noncomputable def directMap {p : X ⟶ S} {q : Y ⟶ S} (f : Y ⟶ X) (w : f ≫ p = q) :
    direct ℓ p ⟶ direct ℓ q :=
  (pushforward ℓ p).map (constantUnit ℓ f) ≫ (pushforwardComp' w).hom.app _

/-- The map of direct images that belongs to a morphism over `S` respects the maps from the
constants. -/
theorem constantUnit_directMap {p : X ⟶ S} {q : Y ⟶ S} (f : Y ⟶ X) (w : f ≫ p = q) :
    constantUnit ℓ p ≫ directMap f w = constantUnit ℓ q :=
  constantUnit_comp' w

/-- A composition of morphisms over `S` gives the composition of the maps of direct images. -/
theorem directMap_comp {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S} (f : Y ⟶ X) (w : f ≫ p = q) (g : Z ⟶ Y)
    (w' : g ≫ q = r) {h : Z ⟶ X} (e : g ≫ f = h) (w'' : h ≫ p = r) :
    directMap (ℓ := ℓ) f w ≫ directMap g w' = directMap h w'' := by
  subst e
  exact map_comp_app_comp_map_comp_app (constantUnit_comp' rfl)
    (pushforwardComp'_assoc (rfl : g ≫ f = _) w w'' w' (constant ℓ Z))

/-- The identity gives the identity of the direct image. -/
theorem directMap_id {p : X ⟶ S} (w : 𝟙 X ≫ p = p) : directMap (ℓ := ℓ) (𝟙 X) w = 𝟙 _ := by
  have h : IsIso (constantUnit ℓ (𝟙 X)) :=
    have : IsIso (constantUnit ℓ (𝟙 X) ≫ (pushforwardId ℓ).hom.app (constant ℓ X)) := by
      rw [constantUnit_id]
      infer_instance
    IsIso.of_isIso_comp_right _ ((pushforwardId ℓ).hom.app (constant ℓ X))
  have : IsIso (directMap (ℓ := ℓ) (𝟙 X) w) := by
    rw [directMap]
    infer_instance
  rw [← cancel_epi (directMap (ℓ := ℓ) (𝟙 X) w), directMap_comp _ w _ w (Category.comp_id _) w,
    Category.comp_id]

/-- Classes act on direct images. -/
theorem map_directMap {p : X ⟶ S} {q : Y ⟶ S} (f : Y ⟶ X) (w : f ≫ p = q)
    (c : ShiftedHom (constant ℓ X) (constant ℓ X) m) :
    c.map (pushforward ℓ p) ≫ (directMap f w)⟦m⟧' =
      directMap f w ≫ (pullbackClass f c).map (pushforward ℓ q) :=
  map_comp_shift_comp_app (constantUnit_comp_map_pullbackClass f c)

/-- The inverse image of cohomology classes is compatible with composition. -/
theorem pullbackClass_comp (g : Z ⟶ Y) (f : Y ⟶ X)
    (c : ShiftedHom (constant ℓ X) (constant ℓ X) m) :
    pullbackClass g (pullbackClass f c) = pullbackClass (g ≫ f) c := by
  apply eq_of_constantUnit_comp_map_eq (g ≫ f)
  rw [constantUnit_comp_map_pullbackClass, ← constantUnit_directMap (p := f) g rfl, Category.assoc,
    ← map_directMap, ← Category.assoc, constantUnit_comp_map_pullbackClass, Category.assoc,
    Functor.map_comp]

/-- The inverse image of cohomology classes respects differences. -/
theorem pullbackClass_sub (f : Y ⟶ X) (c c' : ShiftedHom (constant ℓ X) (constant ℓ X) m) :
    pullbackClass f (c - c') = pullbackClass f c - pullbackClass f c' := by
  simp [pullbackClass, ShiftedHom.map, Functor.map_sub]

section Gysin

variable {i : Z ⟶ X} {j : W ⟶ X} [IsClosedImmersion i] [IsOpenImmersion j] [QuasiCompact j]

/-- A morphism of complexes that vanishes on an open subscheme factors through the closed
complement. -/
theorem exists_unit_comp_eq (h : IsCompl (Set.range i) (Set.range j)) {K M : AdicComplex ℓ X}
    {c : K ⟶ M} (hc : (pullback ℓ j).map c = 0) :
    ∃ γ : (pushforward ℓ i).obj ((pullback ℓ i).obj K) ⟶ M,
      (pullbackPushforwardAdjunction ℓ i).unit.app K ≫ γ = c := by
  obtain ⟨δ, hδ⟩ := exists_triangle_extendByZero h K
  obtain ⟨γ, hγ⟩ := Triangle.yoneda_exact₂ _ hδ c (by
    refine ((extendByZeroAdjunction ℓ j).counit.naturality c).symm.trans ?_
    rw [Functor.comp_map, hc, Functor.map_zero, zero_comp]
    rfl)
  exact ⟨γ, hγ.symm⟩

/-- A class that vanishes on an open subscheme comes from the closed complement. -/
theorem exists_constantUnit_comp_eq (h : IsCompl (Set.range i) (Set.range j))
    {c : ShiftedHom (constant ℓ X) (constant ℓ X) m} (hc : pullbackClass j c = 0) :
    ∃ γ : (pushforward ℓ i).obj (constant ℓ Z) ⟶ (constant ℓ X)⟦m⟧, constantUnit ℓ i ≫ γ = c := by
  obtain ⟨γ, hγ⟩ := exists_unit_comp_eq (ℓ := ℓ) h (c := c) (by
    rw [pullbackClass, ← cancel_epi (pullbackConstantIso ℓ j).hom, Iso.hom_inv_id_assoc] at hc
    rw [← cancel_mono (((pullback ℓ j).commShiftIso m).hom.app _ ≫
      (pullbackConstantIso ℓ j).hom⟦m⟧' )]
    simpa [ShiftedHom.map] using hc)
  refine ⟨(pushforward ℓ i).map (pullbackConstantIso ℓ i).inv ≫ γ, ?_⟩
  rw [constantUnit, Adjunction.homEquiv_unit, Category.assoc, ← Functor.map_comp_assoc,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, hγ]

/-- The Gysin map: a class that vanishes on the complement of a closed subscheme acts through the
restriction to this subscheme. -/
theorem exists_directMap_comp_eq (h : IsCompl (Set.range i) (Set.range j)) {p : X ⟶ S} {q : Z ⟶ S}
    (w : i ≫ p = q) {c : ShiftedHom (constant ℓ X) (constant ℓ X) m} (hc : pullbackClass j c = 0) :
    ∃ γ : ShiftedHom (direct ℓ q) (direct ℓ p) m, directMap i w ≫ γ = c.map (pushforward ℓ p) := by
  obtain ⟨γ, rfl⟩ := exists_constantUnit_comp_eq h hc
  refine ⟨(pushforwardComp' w).inv.app _ ≫ (pushforward ℓ p).map γ ≫
    ((pushforward ℓ p).commShiftIso m).hom.app _, ?_⟩
  rw [directMap, Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc]
  rfl

end Gysin

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
