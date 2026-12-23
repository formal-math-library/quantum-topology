import Canon.ClassicalLanglands.DModule.ExternalTensor

/-!
# The tensor product over the base is additive in each argument

## Main results

* `LanglandsSatake.externalTensor_map_f_add_left`, `LanglandsSatake.externalTensor_map_f_add_right`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {K K' L L' : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}

/-- The map induced in one degree is additive in the first argument. -/
theorem externalMapObj_add_left (φ φ' : K ⟶ K') (ψ : L ⟶ L') (n : ℤ) :
    externalMapObj (φ + φ') ψ n = externalMapObj φ ψ n + externalMapObj φ' ψ n := by
  ext U z
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
    (f := (externalMapSections (φ + φ') ψ U.unop).f n)
    (g := (externalMapSections φ ψ U.unop).f n + (externalMapSections φ' ψ U.unop).f n)
    fun p q h a b => (externalMapSections_tmul _ _ h a b).trans
      ((externalTmul_add h _ _ _).trans (congrArg₂ (· + ·)
        (externalMapSections_tmul φ ψ h a b).symm
        (externalMapSections_tmul φ' ψ h a b).symm)))) z

/-- The map induced in one degree is additive in the second argument. -/
theorem externalMapObj_add_right (φ : K ⟶ K') (ψ ψ' : L ⟶ L') (n : ℤ) :
    externalMapObj φ (ψ + ψ') n = externalMapObj φ ψ n + externalMapObj φ ψ' n := by
  ext U z
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
    (f := (externalMapSections φ (ψ + ψ') U.unop).f n)
    (g := (externalMapSections φ ψ U.unop).f n + (externalMapSections φ ψ' U.unop).f n)
    fun p q h a b => (externalMapSections_tmul _ _ h a b).trans
      ((externalTmul_add' h _ _ _).trans (congrArg₂ (· + ·)
        (externalMapSections_tmul φ ψ h a b).symm
        (externalMapSections_tmul φ ψ' h a b).symm)))) z

/-- If a functor to complexes followed in each degree by an additive functor is additive at two
maps in one degree, so is the composite. -/
theorem comp_mapHomologicalComplex_map_f_add {A : Type*} [Category A] {V W : Type*} [Category V]
    [Category W] [Preadditive V] [Preadditive W] {ι : Type*} {c : ComplexShape ι}
    (G : A ⥤ HomologicalComplex V c) (F : V ⥤ W) [F.Additive] {a b : A} {p q r : a ⟶ b} {n : ι}
    (h : (G.map p).f n = (G.map q).f n + (G.map r).f n) :
    ((G ⋙ F.mapHomologicalComplex c).map p).f n =
      ((G ⋙ F.mapHomologicalComplex c).map q).f n +
        ((G ⋙ F.mapHomologicalComplex c).map r).f n :=
  (congrArg F.map h).trans F.map_add

/-- Maps of pairs of complexes act on the tensor product by the induced maps. -/
theorem externalFunctor_map_f (φ : K ⟶ K') (ψ : L ⟶ L') (n : ℤ) :
    ((externalFunctor X).map ((φ, ψ) : (K, L) ⟶ (K', L'))).f n = externalMapObj φ ψ n :=
  rfl

/-- A map equal to a sum of maps, for other names of the objects and the maps. -/
theorem eq_add_of_heq {V : Type*} [Category V] [Preadditive V] {A B A' B' : V} {p q r : A ⟶ B}
    {p' q' r' : A' ⟶ B'} (hA : A = A') (hB : B = B') (hp : p ≍ p') (hq : q ≍ q') (hr : r ≍ r')
    (h : p' = q' + r') : p = q + r := by
  subst hA hB
  cases hp
  cases hq
  cases hr
  exact h

/-- The tensor product of presheaves is additive in the first argument, in each degree. -/
theorem externalFunctor_map_f_add_left (φ φ' : K ⟶ K') (ψ : L ⟶ L') (n : ℤ) :
    ((externalFunctor X).map ((φ + φ', ψ) : (K, L) ⟶ (K', L'))).f n =
      ((externalFunctor X).map ((φ, ψ) : (K, L) ⟶ (K', L'))).f n +
        ((externalFunctor X).map ((φ', ψ) : (K, L) ⟶ (K', L'))).f n :=
  eq_add_of_heq (A' := externalObj K L n) (B' := externalObj K' L' n) rfl rfl
    (heq_of_eq (externalFunctor_map_f _ ψ n)) (heq_of_eq (externalFunctor_map_f φ ψ n))
    (heq_of_eq (externalFunctor_map_f φ' ψ n)) (externalMapObj_add_left φ φ' ψ n)

/-- The tensor product of presheaves is additive in the second argument, in each degree. -/
theorem externalFunctor_map_f_add_right (φ : K ⟶ K') (ψ ψ' : L ⟶ L') (n : ℤ) :
    ((externalFunctor X).map ((φ, ψ + ψ') : (K, L) ⟶ (K', L'))).f n =
      ((externalFunctor X).map ((φ, ψ) : (K, L) ⟶ (K', L'))).f n +
        ((externalFunctor X).map ((φ, ψ') : (K, L) ⟶ (K', L'))).f n :=
  eq_add_of_heq (A' := externalObj K L n) (B' := externalObj K' L' n) rfl rfl
    (heq_of_eq (externalFunctor_map_f φ _ n)) (heq_of_eq (externalFunctor_map_f φ ψ n))
    (heq_of_eq (externalFunctor_map_f φ ψ' n)) (externalMapObj_add_right φ ψ ψ' n)

variable (X) in
/-- The tensor product of complexes is the sheafification of that of presheaves. -/
theorem externalTensor_eq :
    externalTensor X = externalFunctor X ⋙ (biModuleSheafify X).mapHomologicalComplex _ :=
  rfl

/-- The tensor product of complexes is additive in the first argument, in each degree. -/
theorem externalTensor_map_f_add_left (φ φ' : K ⟶ K') (ψ : L ⟶ L') (n : ℤ) :
    ((externalTensor X).map ((φ + φ', ψ) : (K, L) ⟶ (K', L'))).f n =
      ((externalTensor X).map ((φ, ψ) : (K, L) ⟶ (K', L'))).f n +
        ((externalTensor X).map ((φ', ψ) : (K, L) ⟶ (K', L'))).f n := by
  rw [externalTensor_eq]
  exact comp_mapHomologicalComplex_map_f_add (externalFunctor X) (biModuleSheafify X)
    (externalFunctor_map_f_add_left φ φ' ψ n)

/-- The tensor product of complexes is additive in the second argument, in each degree. -/
theorem externalTensor_map_f_add_right (φ : K ⟶ K') (ψ ψ' : L ⟶ L') (n : ℤ) :
    ((externalTensor X).map ((φ, ψ + ψ') : (K, L) ⟶ (K', L'))).f n =
      ((externalTensor X).map ((φ, ψ) : (K, L) ⟶ (K', L'))).f n +
        ((externalTensor X).map ((φ, ψ') : (K, L) ⟶ (K', L'))).f n := by
  rw [externalTensor_eq]
  exact comp_mapHomologicalComplex_map_f_add (externalFunctor X) (biModuleSheafify X)
    (externalFunctor_map_f_add_right φ ψ ψ' n)

end LanglandsSatake

end
