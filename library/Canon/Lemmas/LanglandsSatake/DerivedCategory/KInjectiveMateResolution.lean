import Canon.Lemmas.Algebra.Homology.DerivedCategory.AdaptedComplexes
import Canon.Lemmas.LanglandsSatake.DerivedCategory.KInjectiveMate
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus

/-!
# The derived mate on adapted resolutions

In the situation of `LanglandsSatake.derivedMate` let `P`, `P'` be classes adapted to `G`, `G'`,
kept by `b`, on which the mate of `θ` is invertible. Then the derived mate is invertible at every
bounded below complex of objects of `P`, and at the shifts of objects resolved by one.

## Main results

* `LanglandsSatake.isIso_homologyFunctor_map_homEquiv_derivedSquare_comp`
* `LanglandsSatake.isIso_derivedMate_app_of_adapted`
* `LanglandsSatake.isIso_derivedMate_app_of_resolution`
-/

noncomputable section

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Limits DerivedCategory

namespace LanglandsSatake

section Unit

variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  [EnoughInjectives B] [(Qh (C := B)).IsLeftAdjoint]
  {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {G : B ⥤ A} [G.Additive] [PreservesFiniteLimits G]

/-- A bounded below complex with terms in an adapted class computes the derived functor. -/
theorem isIso_derivedUnitApp {P : ObjectProperty B} (hP : G.IsAcyclicClass P)
    (J : CochainComplex B ℤ) (n : ℤ) [J.IsStrictlyGE n] (hJ : ∀ i, P (J.X i)) :
    IsIso (derivedUnitApp G ((HomotopyCategory.quotient B (ComplexShape.up ℤ)).obj J)) := by
  have h := hP.isIso_app_of_isStrictlyGE (toKInjectiveDerived G)
    (fun I _ => isIso_toKInjectiveDerived_app_of_isKInjective G I) J n hJ
  suffices IsIso ((((Adjunction.ofIsLeftAdjoint (Qh (C := B))).whiskerLeft _).unit.app
      (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh)).app
        ((HomotopyCategory.quotient B (ComplexShape.up ℤ)).obj J)) by
    rwa [Adjunction.whiskerLeft_unit_app_app] at this
  simpa [toKInjectiveDerived] using h

end Unit

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  {A' : Type u₃} [Category.{v₃} A'] [Abelian A'] [HasDerivedCategory.{w₃} A']
  {B' : Type u₄} [Category.{v₄} B'] [Abelian B'] [HasDerivedCategory.{w₄} B']
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]
  {F' : A' ⥤ B'} {G' : B' ⥤ A'} [F'.Additive] [G'.Additive]
  (adj : F ⊣ G) (adj' : F' ⊣ G')
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [(Qh (C := B)).IsLeftAdjoint] [(Qh (C := B')).IsLeftAdjoint]
  {a : A ⥤ A'} [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
  {b : B ⥤ B'} [b.Additive] [PreservesFiniteLimits b] [PreservesFiniteColimits b]
  (θ : a ⋙ F' ⟶ F ⋙ b)

omit [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B] [HasDerivedCategory.{w₃} A']
  [HasDerivedCategory.{w₄} B'] [(Qh (C := B)).IsLeftAdjoint] [(Qh (C := B')).IsLeftAdjoint]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits F']
  [PreservesFiniteColimits F'] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
  [PreservesFiniteLimits b] [PreservesFiniteColimits b] in
/-- The mate on the homotopy categories is invertible where the mate is invertible on the
terms. -/
theorem isIso_homotopyMate_app (J : CochainComplex B ℤ)
    (h : ∀ i, IsIso ((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ θ)).natTrans.app (J.X i))) :
    IsIso ((homotopyMate adj adj' θ).app
      ((HomotopyCategory.quotient B (ComplexShape.up ℤ)).obj J)) := by
  let μ := (mateEquiv adj adj' (TwoSquare.mk _ _ _ _ θ)).natTrans
  let m : (a.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj J) ⟶
      (G'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((b.mapHomologicalComplex (ComplexShape.up ℤ)).obj J) :=
    { f := fun i => μ.app (J.X i)
      comm' := fun i j _ => (μ.naturality (J.d i j)).symm }
  have : ∀ i, IsIso (m.f i) := h
  have := HomologicalComplex.Hom.isIso_of_components m
  have e : (homotopyMate adj adj' θ).app
      ((HomotopyCategory.quotient B (ComplexShape.up ℤ)).obj J) =
      (HomotopyCategory.quotient A' (ComplexShape.up ℤ)).map m := by
    simp [homotopyMate, homotopySquare, mateEquiv, Adjunction.mapHomotopyCategory,
      Functor.mapHomotopyCategoryCompIso]
    let K := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj J
    let G'c := G'.mapHomologicalComplex (ComplexShape.up ℤ)
    refine Eq.trans (b := (HomotopyCategory.quotient A' (ComplexShape.up ℤ)).map
      (adj'.untransposeComplexHom (𝟙 ((F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((a.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))) ≫
        G'c.map ((Functor.mapHomologicalComplexCompIso (Iso.refl (a ⋙ F'))
          (ComplexShape.up ℤ)).hom.app K) ≫
        G'c.map ((NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app K) ≫
        G'c.map ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ b))
          (ComplexShape.up ℤ)).inv.app K) ≫
        G'c.map ((b.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (adj.transposeComplexHom (𝟙 K))))) rfl (congrArg _ ?_)
    ext i
    simp [m, μ, G'c, K, Functor.mapHomologicalComplexCompIso, Adjunction.untransposeComplexHom,
      Adjunction.transposeComplexHom]
    erw [Adjunction.homEquiv_id, Adjunction.homEquiv_symm_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
    rfl
  rw [e]
  exact Functor.map_isIso _ m

/-- **Images of universal maps are universal**: if the adjunct of `x` is invertible on cohomology
in a degree and the derived mate is invertible at the target, the adjunct of `θ ≫ b x` is invertible
on cohomology in that degree. -/
theorem isIso_homologyFunctor_map_homEquiv_derivedSquare_comp {X : DerivedCategory A}
    {Y : DerivedCategory B} (x : F.mapDerivedCategory.obj X ⟶ Y)
    [IsIso ((derivedMate adj adj' θ).app Y)] (q : ℤ)
    [IsIso ((homologyFunctor A q).map (adj.mapDerivedCategory.homEquiv X Y x))] :
    IsIso ((homologyFunctor A' q).map (adj'.mapDerivedCategory.homEquiv _ _
      ((derivedSquare θ).app X ≫ b.mapDerivedCategory.map x))) := by
  rw [homEquiv_derivedSquare_comp adj adj' θ x, CategoryTheory.Functor.map_comp]
  have : IsIso ((homologyFunctor A' q).map
      (a.mapDerivedCategory.map (adj.mapDerivedCategory.homEquiv X Y x))) :=
    (NatIso.isIso_map_iff (a.mapDerivedHomologyIso q) _).2
      (inferInstanceAs (IsIso (a.map _)))
  infer_instance

variable [EnoughInjectives B] [EnoughInjectives B'] [PreservesFiniteLimits G]
  [PreservesFiniteLimits G']

/-- **The derived mate is invertible** at a bounded below complex of objects on which the mate
is invertible, adapted to `G` and going under `b` to objects adapted to `G'`. -/
theorem isIso_derivedMate_app_of_adapted {P : ObjectProperty B} (hP : G.IsAcyclicClass P)
    {P' : ObjectProperty B'} (hP' : G'.IsAcyclicClass P') (hb : ∀ M, P M → P' (b.obj M))
    (hθ : ∀ M, P M → IsIso ((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ θ)).natTrans.app M))
    {J : CochainComplex B ℤ} (n : ℤ) [J.IsStrictlyGE n] (hJ : ∀ i, P (J.X i))
    {Y : DerivedCategory B} (e : Q.obj J ≅ Y) :
    IsIso ((derivedMate adj adj' θ).app Y) := by
  refine (NatTrans.isIso_app_iff_of_iso _ ((quotientCompQhIso B).app J ≪≫ e)).1
    (isIso_derivedMate_app adj adj' θ _ (isIso_derivedUnitApp hP J n hJ) ?_ ?_)
  · exact isIso_derivedUnitApp hP' ((b.mapHomologicalComplex (ComplexShape.up ℤ)).obj J) n
      fun i => hb _ (hJ i)
  · have := isIso_homotopyMate_app adj adj' θ J fun i => hθ _ (hJ i)
    exact Functor.map_isIso _ _

/-- **The derived mate is invertible** at the shifts of an object with a bounded below resolution
by such objects. -/
theorem isIso_derivedMate_app_of_resolution {P : ObjectProperty B} (hP : G.IsAcyclicClass P)
    {P' : ObjectProperty B'} (hP' : G'.IsAcyclicClass P') (hb : ∀ M, P M → P' (b.obj M))
    (hθ : ∀ M, P M → IsIso ((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ θ)).natTrans.app M))
    {K : B} {J : CochainComplex B ℤ} (n : ℤ) [J.IsStrictlyGE n] (hJ : ∀ i, P (J.X i))
    (ε : (CochainComplex.singleFunctor B 0).obj K ⟶ J) [QuasiIso ε] (m : ℤ) :
    IsIso ((derivedMate adj adj' θ).app (((singleFunctor B 0).obj K)⟦m⟧)) := by
  have : (J⟦m⟧).IsStrictlyGE (n - m) := CochainComplex.isStrictlyGE_shift J n m (n - m) (by omega)
  exact isIso_derivedMate_app_of_adapted adj adj' θ hP hP' hb hθ (J := J⟦m⟧) (n - m)
    (fun i => hJ (i + m))
    ((Q.commShiftIso m).app J ≪≫ (shiftFunctor _ m).mapIso
      ((asIso (Q.map ε)).symm ≪≫ ((singleFunctorIsoCompQ B 0).app K).symm))

end LanglandsSatake

end
