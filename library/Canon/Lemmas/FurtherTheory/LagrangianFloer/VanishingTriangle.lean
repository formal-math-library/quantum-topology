/-
The distinguished triangle of vanishing cycles.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CycleResolution
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ZeroFunction

/-!
# The distinguished triangle of vanishing cycles

The vanishing cycles of a complex `C` complete the comparison of `C` with the nearby cycles to a
distinguished triangle, for every K-injective resolution on the cover by logarithms.  They respect
quasi-isomorphisms, so they give a functor of derived categories.

## Main results

* `FurtherTheory.LagrangianFloer.exists_vanishing_triangle`: the triangle.
* `FurtherTheory.LagrangianFloer.exists_vanishing_functor`: the functor of derived categories.
* `FurtherTheory.LagrangianFloer.nonempty_vanishingIso_of_eq_zero`: the vanishing cycles of the zero
  function.
-/

open CategoryTheory Limits TopologicalSpace Pretriangulated

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

/-- The third object of a distinguished triangle may be replaced by an isomorphic one. -/
theorem exists_triangle_of_iso {D : Type*} [Category D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {T : Triangle D}
    (hT : T ∈ distTriang D) {Z : D} (e : Z ≅ T.obj₃) :
    ∃ (a : T.obj₂ ⟶ Z) (b : Z ⟶ T.obj₁⟦(1 : ℤ)⟧), Triangle.mk T.mor₁ a b ∈ distTriang D :=
  ⟨T.mor₂ ≫ e.inv, e.hom ≫ T.mor₃, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ T (Iso.refl T.obj₁) (Iso.refl T.obj₂) e
      ((Category.comp_id T.mor₁).trans (Category.id_comp _).symm)
      ((Category.assoc _ _ _).trans ((congrArg _ e.inv_hom_id).trans
        ((Category.comp_id T.mor₂).trans (Category.id_comp _).symm)))
      ((congrArg _ (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)))⟩

variable {k : Type} [CommRing k] {U P : TopCat.{0}} (f : U → ℂ) (i : P ⟶ U)

/-- A K-injective resolution on the cover computes the vanishing cycles. -/
def injectiveResolution {C : SheafComplex k U} {I : SheafComplex k (expCover f)} [I.IsKInjective]
    (r : (inverseImageFunctor k (expProjection f)).obj C ⟶ I) [QuasiIso r] :
    CycleResolution k f C where
  S := C
  T := (directImageFunctor k (expProjection f)).obj I
  F := I
  ε := 𝟙 _
  β := (imageAdjunction k (expProjection f)).homEquiv _ _ r
  γ := 𝟙 _
  quasiIso_ε := inferInstance
  quasiIso_cover := by simpa
  quasiIso_γ := by
    obtain ⟨-, _, _, -⟩ := resolution_spec k I
    rw [Category.id_comp]
    exact quasiIso_directImage_map (expProjection f) _

/-- **The distinguished triangle of vanishing cycles.** -/
theorem exists_vanishing_triangle {C : SheafComplex k U} {I : SheafComplex k (expCover f)}
    [I.IsKInjective] (r : (inverseImageFunctor k (expProjection f)).obj C ⟶ I) [QuasiIso r] :
    ∃ (a : DerivedCategory.Q.obj ((inverseImageFunctor k i).obj
          ((directImageFunctor k (expProjection f)).obj I)) ⟶
        DerivedCategory.Q.obj ((vanishingCycleFunctor k f i).obj C))
      (b : DerivedCategory.Q.obj ((vanishingCycleFunctor k f i).obj C) ⟶
        (DerivedCategory.Q.obj ((inverseImageFunctor k i).obj C))⟦(1 : ℤ)⟧),
      Triangle.mk (DerivedCategory.Q.map ((inverseImageFunctor k i).map
        ((imageAdjunction k (expProjection f)).homEquiv _ _ r))) a b ∈ distTriang _ :=
  exists_triangle_of_iso (DerivedCategory.mappingCone_triangle_distinguished
    ((inverseImageFunctor k i).map (injectiveResolution f r).β)) ((injectiveResolution f r).iso i)

/-- **Vanishing cycles respect quasi-isomorphisms.** -/
theorem quasiIso_vanishingCycleFunctor_map {C C' : SheafComplex k U} (φ : C ⟶ C') [QuasiIso φ] :
    QuasiIso ((vanishingCycleFunctor k f i).map φ) := by
  let ψ := (inverseImageFunctor k (expProjection f)).map φ
  have hψ : QuasiIso ψ := inferInstance
  obtain ⟨-, _, _, -⟩ := resolution_spec k ((inverseImageFunctor k (expProjection f)).obj C)
  obtain ⟨-, _, _, -⟩ := resolution_spec k ((inverseImageFunctor k (expProjection f)).obj C')
  have : QuasiIso ((toResolution k _).app _ ≫ (resolution k _).map ψ) := by
    rw [← (toResolution k _).naturality ψ]
    exact quasiIso_comp (hφ := hψ) ..
  have : QuasiIso ((resolution k _).map ψ) := quasiIso_of_comp_left ((toResolution k _).app _) _
  have : QuasiIso ((directImageFunctor k (expProjection f)).map ((resolution k _).map ψ)) :=
    quasiIso_directImage_map _ _
  have : QuasiIso ((nearbyCycles k f i).map φ) := inferInstanceAs (QuasiIso
    ((inverseImageFunctor k i).map ((directImageFunctor k (expProjection f)).map _)))
  exact CochainComplex.mappingCone.quasiIso_map _ _ ((toNearbyCycles k f i).naturality φ).symm

/-- **Vanishing cycles give a functor of derived categories.** -/
theorem exists_vanishing_functor :
    ∃ Φ : DerivedCategory (U.Sheaf (ModuleCat.{0} k)) ⥤ DerivedCategory (P.Sheaf (ModuleCat.{0} k)),
      Nonempty (DerivedCategory.Q ⋙ Φ ≅ vanishingCycleFunctor k f i ⋙ DerivedCategory.Q) := by
  have h : (HomologicalComplex.quasiIso (U.Sheaf (ModuleCat.{0} k))
      (ComplexShape.up ℤ)).IsInvertedBy (vanishingCycleFunctor k f i ⋙ DerivedCategory.Q) := by
    intro C C' φ (hφ : QuasiIso φ)
    have := quasiIso_vanishingCycleFunctor_map f i φ
    exact inferInstanceAs (IsIso (DerivedCategory.Q.map ((vanishingCycleFunctor k f i).map φ)))
  exact ⟨Localization.lift _ h DerivedCategory.Q, ⟨Localization.fac _ h DerivedCategory.Q⟩⟩

/-- **The vanishing cycles of the zero function** are the shifted coefficients. -/
theorem nonempty_vanishingIso_of_eq_zero (hf : ∀ u, f u = 0) (C : SheafComplex k U) :
    Nonempty (DerivedCategory.Q.obj ((vanishingCycleFunctor k f i).obj C) ≅
      (DerivedCategory.Q.obj ((inverseImageFunctor k i).obj C))⟦(1 : ℤ)⟧) := by
  have : IsEmpty (expCover f) := ⟨fun p => Complex.exp_ne_zero _ (p.2.trans (hf _))⟩
  have h : IsZero (DerivedCategory.Q.obj ((nearbyCycles k f i).obj C)) :=
    DerivedCategory.Q.map_isZero ((inverseImageFunctor k i).map_isZero
      (isZero_directImage_expProjection _))
  have := (Triangle.isZero₂_iff_isIso₃ _ (DerivedCategory.mappingCone_triangle_distinguished
    ((toNearbyCycles k f i).app C))).1 h
  exact ⟨@asIso _ _ _ _ _ this⟩

end FurtherTheory.LagrangianFloer

end
