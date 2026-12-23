import Canon.InfinityCat.LeftModules
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.RelativelyInitial

/-!
# Linear functors carry left modules to left modules

Composition with a linear functor `F : M ⟶ N` of infinity-categories left tensored over `A`
carries a left module in `M` to one in `N` over the same algebra, and this depends functorially on
`F` (Lurie, *Higher algebra*, Remark 4.6.2.9).

## Main definitions and results

* `FurtherNotions.isLeftModule_comp`
* `FurtherNotions.applyToModules`: linear functors applied to left modules, in families.
* `FurtherNotions.applyToModules_toAlgebras`: the algebra stays.
* `FurtherNotions.applyToModules_underlying`: the underlying object goes to its value.
* `FurtherNotions.functorsOfModules`: the functor `LinFun_A(M, N) ⟶ Fun(LMod_a(M), LMod_a(N))`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat

noncomputable section

namespace FurtherNotions

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : N ⟶ A}

/-- A linear functor carries left modules to left modules. -/
theorem isLeftModule_comp {F : M ⟶ N} (hF : IsLinearFunctor p r r' F) {X : NDelta.{u} 1 ⟶ M}
    (hX : IsLeftModule p r X) : IsLeftModule p r' (X ≫ F) where
  isAlgebra := by
    rw [Category.assoc, hF.1]
    exact hX.isAlgebra
  isCoCartesianEdge e he := hF.2 _ (hX.isCoCartesianEdge e he)

variable (p r r')

/-- Linear functors applied to left modules, as a map of three variables. -/
def applyFamily :
    NDelta.{u} 1 ⊗ ((leftModules p r : SSet.{u}) ⊗ (linearFunctors p r r' : SSet.{u})) ⟶ N :=
  (α_ _ _ _).inv ≫ MonoidalClosed.uncurry (leftModules p r).ι ▷ _ ≫
    MonoidalClosed.uncurry (linearFunctors p r r').ι

variable {p r r'}

/-- The value at a module and a linear functor is their composite. -/
theorem homVertexEquiv_symm_applyFamily
    (y : ((leftModules p r : SSet.{u}) ⊗ (linearFunctors p r r' : SSet.{u}) : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv (NDelta.{u} 1) N).symm
        ((MonoidalClosed.curry (applyFamily p r r')).app _ y) =
      (homVertexEquiv (NDelta.{u} 1) M).symm y.1.1 ≫ (homVertexEquiv M N).symm y.2.1 := by
  have hx : (homVertexEquiv (NDelta.{u} 1) M).symm y.1.1 = _ :=
    homVertexEquiv_symm_app_eq_lift_comp_uncurry (leftModules p r).ι y.1
  have hF : (homVertexEquiv M N).symm y.2.1 = _ :=
    homVertexEquiv_symm_app_eq_lift_comp_uncurry (linearFunctors p r r').ι y.2
  rw [hx, hF, homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
  ext d t
  rfl

/-- Linear functors are the identity on `A`. -/
theorem applyFamily_comp : applyFamily p r r' ≫ r' =
    (NDelta.{u} 1 ◁ fst _ _) ≫ MonoidalClosed.uncurry (leftModules p r).ι ≫ r := by
  have h : MonoidalClosed.uncurry (linearFunctors p r r').ι ≫ r' = fst M _ ≫ r :=
    uncurry_sections_comp (Subcomplex.homOfLE inf_le_left)
  rw [applyFamily, Category.assoc, Category.assoc, h, whiskerRight_fst_assoc]
  ext d t
  rfl

/-- The composites are left modules. -/
theorem range_curry_applyFamily_le :
    Subcomplex.range (MonoidalClosed.curry (applyFamily p r r')) ≤ leftModules p r' := by
  have h : MonoidalClosed.uncurry (leftModules p r).ι ≫ r ≫ p = fst (NDelta.{u} 1) _ := by
    rw [← Category.comp_id (fst _ _)]
    exact uncurry_sections_comp (Subcomplex.homOfLE inf_le_left)
  obtain ⟨g, hg⟩ := exists_hom_sections (π := r' ≫ p) (u := 𝟙 _) (applyFamily p r r') (by
    rw [reassoc_of% applyFamily_comp (p := p) (r := r) (r' := r'), h, whiskerLeft_fst,
      Category.comp_id])
  refine le_inf ?_ (range_le_fullSubcomplex _ fun y => ?_)
  · rintro Δ _ ⟨y, rfl⟩
    rw [← hg, MonoidalClosed.curry_uncurry]
    exact (g.app Δ y).2
  · rw [Set.mem_ofPred_eq, homVertexEquiv_symm_applyFamily]
    exact isLeftModule_comp ((vertex_mem_fullSubcomplex_iff _).1 y.2.2.2)
      ((vertex_mem_fullSubcomplex_iff _).1 y.1.2.2)

variable (p r r')

/-- **Linear functors act on left modules**: a module and a linear functor go to the module of
the values. -/
def applyToModules :
    (leftModules p r : SSet.{u}) ⊗ (linearFunctors p r r' : SSet.{u}) ⟶ leftModules p r' :=
  Subcomplex.lift (MonoidalClosed.curry (applyFamily p r r')) range_curry_applyFamily_le

/-- The algebra that acts stays the same. -/
theorem applyToModules_toAlgebras :
    applyToModules p r r' ≫ leftModulesToAlgebras p r' =
      fst _ _ ≫ leftModulesToAlgebras p r := by
  rw [← cancel_mono (DeltaAlg (𝟙 _) p).ι]
  apply MonoidalClosed.uncurry_injective
  rw [Category.assoc, Category.assoc, leftModulesToAlgebras, leftModulesToAlgebras,
    Subcomplex.lift_ι, Subcomplex.lift_ι, applyToModules, Subcomplex.lift_ι_assoc,
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, applyFamily_comp,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right]

/-- The underlying object of the module of the values is the value of the functor at the
underlying object. -/
theorem applyToModules_underlying :
    applyToModules p r r' ≫ leftModulesUnderlyingMap p r' =
      (leftModulesUnderlyingMap p r ⊗ₘ FurtherTheory.linearFunctorsForget p r r') ≫
        (ihom.ev (tensoredUnderlying p r : SSet.{u})).app _ := by
  have e : leftModulesUnderlyingMap p r' ≫ (tensoredUnderlying p r').ι =
    (leftModules p r').ι ≫ evalVertex N (NDelta.pt fun _ => ⦋0⦌) := rfl
  have h₁ : lift (SSet.const (NDelta.pt fun _ => ⦋0⦌))
      (MonoidalClosed.curry (applyFamily p r r')) ≫ (ihom.ev (NDelta.{u} 1)).app N =
        lift (SSet.const (NDelta.pt fun _ => ⦋0⦌)) (𝟙 _) ≫ applyFamily p r r' := by
    conv_rhs => rw [← MonoidalClosed.whiskerLeft_curry_ihom_ev_app _ _ (applyFamily p r r')]
    rw [lift_whiskerLeft_assoc, Category.id_comp]
  rw [← cancel_mono (tensoredUnderlying p r').ι, Category.assoc, e, applyToModules,
    Subcomplex.lift_ι_assoc, evalVertex, comp_lift_assoc, comp_const, Category.comp_id, h₁,
    FurtherTheory.linearFunctorsForget, MonoidalCategory.tensorHom_def, Category.assoc,
    Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app_assoc, Subcomplex.lift_ι]
  ext d t
  rfl

variable (a : (algebraObjects p) _⦋0⦌)

/-- Linear functors applied to left modules over one algebra give left modules over it. -/
theorem range_applyToModules_le :
    Subcomplex.range ((fibre (leftModulesToAlgebras p r) a).ι ▷ (linearFunctors p r r' : SSet.{u}) ≫
      applyToModules p r r') ≤ fibre (leftModulesToAlgebras p r') a :=
  range_le_fibre _ _ _ (by
    rw [Category.assoc, applyToModules_toAlgebras, whiskerRight_fst_assoc,
      InfinityCat.fibre_ι_comp, comp_const])

/-- **Linear functors and left modules over one algebra** `a`: the functor
`LinFun_A(M, N) ⟶ Fun(LMod_a(M), LMod_a(N))`. -/
def functorsOfModules : (linearFunctors p r r' : SSet.{u}) ⟶
    (ihom (leftModulesOver p r a)).obj (leftModulesOver p r' a) :=
  MonoidalClosed.curry (Subcomplex.lift _ (range_applyToModules_le p r r' a))

/-- On underlying objects it is the forgetful functor from linear functors to functors. -/
theorem functorsOfModules_forget :
    functorsOfModules p r r' a ≫ (ihom _).map (leftModulesForget p r' a) =
      FurtherTheory.linearFunctorsForget p r r' ≫
        (MonoidalClosed.pre (leftModulesForget p r a)).app _ := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, functorsOfModules, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre, leftModulesForget,
    Subcomplex.lift_ι_assoc, Category.assoc, applyToModules_underlying, leftModulesForget,
    ← tensorHom_id, ← id_tensorHom, ← tensorHom_id]
  simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]

end FurtherNotions
