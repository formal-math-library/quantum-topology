import Canon.Lemmas.GeometricCanonicalBasis.ClassBasis
import Canon.Lemmas.GeometricCanonicalBasis.ConstantClasses
import Canon.Lemmas.GeometricCanonicalBasis.OpenBaseChange
import Canon.Lemmas.GeometricCanonicalBasis.OpenLocal

/-!
# The Leray-Hirsch theorem

Let `q : X ⟶ S` be a morphism of schemes and `x` a cohomology class of `X` such that `1` and `x` are
a basis of the cohomology of `X` over `S`. This is a local property of `S`. Every cohomology class
of `X` is the sum of a class of `S` and of the product of `x` and another class of `S`.

## Main results

* `AdicComplex.IsClassBasis.comp`: morphisms `X ⟶ P` that do not change the cohomology.
* `AdicComplex.isClassBasis_of_forall_exists`: the property is local on the base.
* `AdicComplex.IsClassBasis.bijective`: the cohomology of `X`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

section ShiftedHom

variable {C C' D E : Type*} [Category* C] [Category* C'] [Category* D] [Category* E] [HasShift C ℤ]
  [HasShift C' ℤ] [HasShift D ℤ] [HasShift E ℤ] {A B B' : C} {n : ℤ}

/-- A functor applied to a morphism followed by a shifted one. -/
theorem map_comp_shiftedHom (F : C ⥤ D) [F.CommShift ℤ] (f : B' ⟶ A) (x : ShiftedHom A B n) :
    ShiftedHom.map (X := B') (f ≫ x) F = F.map f ≫ x.map F := by
  rw [ShiftedHom.map, ShiftedHom.map, F.map_comp, Category.assoc]

/-- A functor applied to a shifted morphism followed by a morphism. -/
theorem map_shiftedHom_comp (F : C ⥤ D) [F.CommShift ℤ] (x : ShiftedHom A B n) (f : B ⟶ B') :
    ShiftedHom.map (Y := B') (x ≫ f⟦n⟧' ) F = x.map F ≫ (F.map f)⟦n⟧' := by
  rw [ShiftedHom.map, ShiftedHom.map, F.map_comp, Category.assoc, Category.assoc,
    F.commShiftIso_hom_naturality]

/-- The action of a class along a natural transformation. -/
theorem map_map_comp_conj {F : C ⥤ D} {G : D ⥤ E} {F' : C ⥤ C'} {G' : C' ⥤ E} [F.CommShift ℤ]
    [G.CommShift ℤ] [F'.CommShift ℤ] [G'.CommShift ℤ] (α : F ⋙ G ⟶ F' ⋙ G') [NatTrans.CommShift α ℤ]
    (x : ShiftedHom A A n) {A' : C'} (φ : F'.obj A ≅ A') :
    (x.map F).map G ≫ (α.app A ≫ G'.map φ.hom)⟦n⟧' = (α.app A ≫ G'.map φ.hom) ≫
      ShiftedHom.map (X := A') (Y := A') (φ.inv ≫ x.map F' ≫ φ.hom⟦n⟧' ) G' := by
  have h := x.map_naturality α
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map, ShiftedHom.comp_map] at h
  rw [map_comp_shiftedHom, map_shiftedHom_comp, Functor.map_comp, reassoc_of% h, Category.assoc,
    ← G'.map_comp_assoc, φ.hom_inv_id, G'.map_id, Category.id_comp]

end ShiftedHom

namespace AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {X X' Y S U P : Scheme.{u}} {m m' n p : ℤ}

/-! ### Inverse images of classes -/

section Pullback

variable (f : Y ⟶ X)

/-- The inverse image of the class zero. -/
theorem pullbackClass_zero :
    pullbackClass f (0 : ShiftedHom (constant ℓ X) (constant ℓ X) n) = 0 := by
  simp [pullbackClass]

/-- The inverse image of a sum of classes. -/
theorem pullbackClass_add (c c' : ShiftedHom (constant ℓ X) (constant ℓ X) n) :
    pullbackClass f (c + c') = pullbackClass f c + pullbackClass f c' := by
  simp [pullbackClass]

/-- The inverse image of a multiple of a class. -/
theorem pullbackClass_smul (a : PadicAlgCl ℓ) (c : ShiftedHom (constant ℓ X) (constant ℓ X) n) :
    pullbackClass f (a • c) = a • pullbackClass f c := by
  rw [pullbackClass, ShiftedHom.map_smul, Linear.smul_comp, Linear.comp_smul, pullbackClass]

/-- The inverse image of the class one. -/
theorem pullbackClass_one :
    pullbackClass f (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 (constant ℓ X))) =
      ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 _) := by
  have h := (shiftFunctorZero' (AdicComplex ℓ Y) (0 : ℤ) rfl).inv.naturality
    (pullbackConstantIso ℓ f).hom
  rw [pullbackClass, ShiftedHom.map_mk₀, CategoryTheory.Functor.map_id, ShiftedHom.mk₀,
    ShiftedHom.mk₀, Category.id_comp, Category.id_comp, ← h]
  simp

/-- Inverse images of products. -/
theorem pullbackClass_mul (c : ShiftedHom (constant ℓ X) (constant ℓ X) m)
    (d : ShiftedHom (constant ℓ X) (constant ℓ X) n) (h : n + m = p) :
    pullbackClass f (c.comp d h) = (pullbackClass f c).comp (pullbackClass f d) h := by
  have h₁ := (shiftFunctorAdd' (AdicComplex ℓ Y) n m p h).inv.naturality
    (pullbackConstantIso ℓ f).hom
  rw [pullbackClass, ShiftedHom.map_comp]
  simp only [pullbackClass, ShiftedHom.comp, Category.assoc]
  rw [← h₁]
  simp

end Pullback

/-! ### Bases -/

/-- The inverse image of a basis under a morphism that does not change the cohomology. -/
theorem IsClassBasis.comp {f : P ⟶ S} {y : ShiftedHom (constant ℓ P) (constant ℓ P) n}
    (h : IsClassBasis f y) (p : X ⟶ P) [IsIso (constantUnit ℓ p)] {q : X ⟶ S} (w : p ≫ f = q) :
    IsClassBasis q (pullbackClass p y) := by
  have : IsIso (directMap (ℓ := ℓ) p w) := by
    unfold directMap
    infer_instance
  refine (isShiftedBasis_iff_of_iso (Iso.refl _) (asIso (directMap p w)) ?_ ?_).1 h
  · rw [asIso_hom, constantUnit_directMap, Iso.refl_hom, Category.id_comp]
  · rw [asIso_hom, Category.assoc, map_directMap, ← Category.assoc, constantUnit_directMap,
      Iso.refl_hom, Category.id_comp]

/-- A nonzero multiple of the second member of a basis is as good as this member. -/
theorem IsClassBasis.smul {q : X ⟶ S} {x : ShiftedHom (constant ℓ X) (constant ℓ X) n}
    (h : IsClassBasis q x) {a : PadicAlgCl ℓ} (ha : a ≠ 0) : IsClassBasis q (a • x) := by
  rw [IsClassBasis, ShiftedHom.map_smul, Linear.comp_smul]
  exact IsShiftedBasis.smul h ha

/-- A basis over an open subscheme. -/
theorem isIso_map_desc_iff {g : X' ⟶ X} {q' : X' ⟶ U} {q : X ⟶ S} {j : U ⟶ S} [IsOpenImmersion j]
    [QuasiCompact j] (sq : IsPullback g q' q j) (x : ShiftedHom (constant ℓ X) (constant ℓ X) n) :
    IsIso ((pullback ℓ j).map (biprod.desc ((constantUnit ℓ q)⟦n⟧' )
      (constantUnit ℓ q ≫ x.map (pushforward ℓ q)))) ↔ IsClassBasis q' (pullbackClass g x) := by
  have := isIso_baseChange_of_isOpenImmersion sq (constant ℓ X)
  let b : (pullback ℓ j).obj (direct ℓ q) ≅ direct ℓ q' :=
    asIso ((baseChange sq.w).app (constant ℓ X)) ≪≫
      (pushforward ℓ q').mapIso (pullbackConstantIso ℓ g)
  have hu := map_constantUnit_comp_baseChange (ℓ := ℓ) sq.w
  have hx := map_map_comp_conj (baseChange (ℓ := ℓ) sq.w) x (pullbackConstantIso ℓ g)
  rw [← isShiftedBasis_map_iff]
  refine isShiftedBasis_iff_of_iso (pullbackConstantIso ℓ j) b hu ?_
  rw [map_comp_shiftedHom, Category.assoc]
  exact (congrArg (_ ≫ ·) hx).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hu).trans (Category.assoc _ _ _)))

/-- The condition that `1` and `x` are a basis over `S` is local on `S`. -/
theorem isClassBasis_of_forall_exists [IsLocallyNoetherian S] {q : X ⟶ S}
    {x : ShiftedHom (constant ℓ X) (constant ℓ X) n}
    (h : ∀ s : S, ∃ (U X' : Scheme.{u}) (j : U ⟶ S) (g : X' ⟶ X) (q' : X' ⟶ U), IsOpenImmersion j ∧
      s ∈ Set.range j ∧ IsPullback g q' q j ∧ IsClassBasis q' (pullbackClass g x)) :
    IsClassBasis q x :=
  isIso_of_forall_exists _ fun s ↦ by
    obtain ⟨U, X', j, g, q', hj, hs, sq, h⟩ := h s
    exact ⟨U, j, hj, hs, (isIso_map_desc_iff sq x).2 h⟩

/-- The class `q^* a + q^* b · x` as a morphism from the constant sheaf to the direct image along
`q`. -/
theorem constantUnit_comp_map_add_comp (q : X ⟶ S) (x : ShiftedHom (constant ℓ X) (constant ℓ X) n)
    (hm : n + m' = m) (a : ShiftedHom (constant ℓ S) (constant ℓ S) m)
    (b : ShiftedHom (constant ℓ S) (constant ℓ S) m') :
    constantUnit ℓ q ≫ (pullbackClass q a + (pullbackClass q b).comp x hm).map (pushforward ℓ q) =
      a ≫ (constantUnit ℓ q)⟦m⟧' + b.comp (constantUnit ℓ q ≫ x.map (pushforward ℓ q)) hm := by
  rw [ShiftedHom.map_add, Preadditive.comp_add, constantUnit_comp_map_pullbackClass,
    ShiftedHom.map_comp, ShiftedHom.comp, ShiftedHom.comp, ← Category.assoc (constantUnit ℓ q),
    constantUnit_comp_map_pullbackClass, Category.assoc, Functor.map_comp, Category.assoc]

/-- The Leray-Hirsch theorem: if `1` and `x` are a basis of the cohomology of `X` over `S`, then
every class of `X` is `q^*a + (q^*b) x` for a unique pair of classes `a` and `b` of `S`. -/
theorem IsClassBasis.bijective {q : X ⟶ S} {x : ShiftedHom (constant ℓ X) (constant ℓ X) n}
    (h : IsClassBasis q x) (hm : n + m' = m) :
    Function.Bijective fun y : ShiftedHom (constant ℓ S) (constant ℓ S) m ×
      ShiftedHom (constant ℓ S) (constant ℓ S) m' =>
        pullbackClass q y.1 + (pullbackClass q y.2).comp x hm := by
  have h₁ := IsShiftedBasis.bijective h (constant ℓ S) hm
  simp only [← constantUnit_comp_map_add_comp] at h₁
  refine ⟨fun y y' e ↦ h₁.1 (congrArg (constantUnit ℓ q ≫ ShiftedHom.map · (pushforward ℓ q)) e),
    fun z ↦ ?_⟩
  obtain ⟨y, hy⟩ := h₁.2 (constantUnit ℓ q ≫ z.map (pushforward ℓ q))
  exact ⟨y, eq_of_constantUnit_comp_map_eq q hy⟩

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
