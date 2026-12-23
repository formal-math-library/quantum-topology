import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory.OverAlgebra
import Canon.Lemmas.InfinityCat.DisjointCopies
import Canon.Lemmas.SSet.ArrowVertex

/-!
# Bimodules from a family of sections

For `q : C^⊗ → BM^⊗`, a map `H : BM^⊗ × K → C^⊗` over `BM^⊗` that is `A` on the letters of `a₋`
gives a map `RM^⊗ × K → LMod_A(C_m)^⊗` over `RM^⊗` by `Pr`. When it is `B` on the letters of `a₊`
as well, and keeps inert edges at each vertex of `K`, it gives a map `K → RMod_B(LMod_A(C_m))`.
For `K = Δ[1]` these are morphisms of left modules and of bimodules.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace FoundationalLemmas.OverAlgebra

open SSet

variable {C K : SSet.{u}} {q : C ⟶ bmNerve.{u}} {H : bmNerve.{u} ⊗ K ⟶ C}

/-- Rebracketed and then projected to two factors, a triple is projected beside the first. -/
@[reassoc]
theorem associator_inv_fst_eq (P R : SSet.{u}) :
    (α_ P R K).inv ≫ fst _ _ = P ◁ fst R K := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

/-- The left modules of a family of sections, before the algebra is fixed. -/
def familyModules (hq : H ≫ q = fst _ _) : rmNerve.{u} ⊗ K ⟶ leftModuleFamily q :=
  pullback.lift (curry ((α_ _ _ _).inv ≫ prNerveMap ▷ K ≫ H)) (fst _ _) (by
    rw [← curry_natural_right, ← curry_natural_left]
    simp only [Category.assoc, hq, whiskerRight_fst, associator_inv_fst_eq_assoc])

variable (hq : H ≫ q = fst _ _)
  (hi : ∀ (t : K _⦋0⦌) (e : bmNerve.{u} _⦋1⦌), IsInertOver bmProj e →
    IsInertOver (q ≫ bmProj) ((lift (𝟙 _) (const t) ≫ H).app _ e))

include hi in
/-- At every vertex a family of sections gives left modules. -/
theorem range_familyModules :
    Subcomplex.range (familyModules hq) ≤ relativeLeftModuleOperad q :=
  SSet.OverAlgebra.range_le_largestWith_zero _ fun p e he => by
    rw [← NatTrans.comp_app_apply, familyModules, pullback.lift_fst,
      SSet.OverAlgebra.mapOfVertex_curry_app]
    obtain ⟨x, t⟩ := p
    obtain ⟨x⟩ := x
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    have h : lift (𝟙 lmNerve.{u}) (const ((rmVertex X, t) : (rmNerve.{u} ⊗ K : SSet.{u}) _⦋0⦌)) ≫
        (α_ _ _ _).inv ≫ prNerveMap ▷ K ≫ H =
          (lift (𝟙 _) (const (rmVertex X)) ≫ prNerveMap) ≫ lift (𝟙 _) (const t) ≫ H := by
      rfl
    rw [h, NatTrans.comp_app_apply]
    exact hi t _ (DisjointCopies.isInertOver_bmProj_pr X e he)

variable {A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌}
  (hA : bmAlgColour 0 ▷ K ≫ H =
    fst _ _ ≫ relativeFunctorSpace.toHom ((bmSideAlgebras q 0).ι.app _ A))

/-- The left `A`-modules of a family of sections that is `A` on the letters of `a₋`. -/
def familyOverAlgebra : rmNerve.{u} ⊗ K ⟶ leftModuleOperadOver q A :=
  pullback.lift (Subcomplex.lift _ (range_familyModules hq hi)) (fst _ _) (by
    refine (cancel_mono (minusAlgebraOperad q).ι).1 (pullback.hom_ext ?_ ?_)
    · simp only [relativeLeftModuleOperad.toMinusAlgebras, algebraRightModuleLift,
        Category.assoc, Subcomplex.lift_ι_assoc, pullback.lift_fst]
      rw [familyModules, pullback.lift_fst_assoc, curry_pre_app, ← curry_natural_left]
      refine congrArg curry ?_
      rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
        assToLM_whiskerRight_prNerveMap]
      simp only [comp_whiskerRight, Category.assoc, hA, whiskerRight_fst_assoc,
        associator_inv_fst_eq_assoc]
    · simp only [relativeLeftModuleOperad.toMinusAlgebras, algebraRightModuleLift,
        Category.assoc, Category.comp_id, Subcomplex.lift_ι_assoc, pullback.lift_snd,
        relativeLeftModuleOperad.proj, familyModules])

/-- The left modules of a family lie over the letter of `RM^⊗`. -/
theorem familyOverAlgebra_proj :
    familyOverAlgebra hq hi hA ≫ leftModuleOperadOver.proj q A = fst _ _ :=
  pullback.lift_snd _ _ _

/-- The modules underlying the left modules of a family are its values at `Pr(m, X)`. -/
theorem familyOverAlgebra_toModule :
    familyOverAlgebra hq hi hA ≫ leftModuleOperadOver.toModule q A = prModuleSlice ▷ K ≫ H := by
  rw [familyOverAlgebra, leftModuleOperadOver.toModule, leftModuleOperadOver.toLeftModule,
    pullback.lift_fst_assoc, relativeLeftModuleOperad.forget, pullback.lift_fst,
    Subcomplex.lift_ι_assoc, familyModules, pullback.lift_fst_assoc,
    ← Category.assoc (curry _), comp_lift, comp_const, Category.comp_id,
    ← Category.id_comp (curry _), ← lift_whiskerLeft, Category.assoc,
    whiskerLeft_curry_ihom_ev_app]
  rfl

variable (hk : ∀ (t : K _⦋0⦌) (e : rmNerve.{u} _⦋1⦌), IsInertOver rmProj e →
  IsInertOver (leftModuleOperadOver.proj q A ≫ rmProj)
    ((lift (𝟙 _) (const t) ≫ familyOverAlgebra hq hi hA).app _ e))

/-- A map to the terminal simplicial set followed by a point is constant. -/
theorem curry_fst_comp {P S : SSet.{u}} (f : P ⟶ S) :
    curry (fst P K ≫ f) = (const (yonedaEquiv (curry (fst P Δ[0] ≫ f))) : K ⟶ _) := by
  have h : (const (yonedaEquiv (curry (fst P Δ[0] ≫ f))) : K ⟶ _) =
      stdSimplex.isTerminalObj₀.from K ≫ curry (fst P Δ[0] ≫ f) := by
    conv_rhs => rw [← Equiv.symm_apply_apply yonedaEquiv (curry (fst P Δ[0] ≫ f)),
      yonedaEquiv_symm_zero, comp_const]
  rw [h, ← curry_natural_left, whiskerLeft_fst_assoc]

/-- The right modules of a family of sections, before inertness is recorded. -/
def familyFunctors :
    K ⟶ relativeFunctorSpace (𝟙 rmNerve.{u}) (leftModuleOperadOver.proj q A) :=
  pullback.lift (curry (familyOverAlgebra hq hi hA)) (stdSimplex.isTerminalObj₀.from K) (by
    rw [← curry_natural_right, familyOverAlgebra_proj, comp_const, ← curry_fst_comp,
      Category.comp_id])

include hk in
/-- A family of sections gives right modules among the left `A`-modules. -/
theorem range_familyFunctors :
    Subcomplex.range (familyFunctors hq hi hA) ≤
      rightModuleObjects (leftModuleOperadOver.proj q A) :=
  SSet.OverAlgebra.range_le_largestWith_zero _ fun t e he => by
    have h : relativeFunctorSpace.toHom ((familyFunctors hq hi hA).app _ t) =
        lift (𝟙 _) (const t) ≫ familyOverAlgebra hq hi hA := by
      change mapOfVertex ((pullback.fst _ _ :
        relativeFunctorSpace (𝟙 rmNerve.{u}) (leftModuleOperadOver.proj q A) ⟶ _).app _
        ((familyFunctors hq hi hA).app _ t)) = _
      rw [← NatTrans.comp_app_apply, familyFunctors, pullback.lift_fst,
        SSet.OverAlgebra.mapOfVertex_curry_app]
    rw [h]
    exact hk t e he

variable {B : (bmSideAlgebras q 1 : SSet.{u}) _⦋0⦌}
  (hB : bmAlgColour 1 ▷ K ≫ H =
    fst _ _ ≫ relativeFunctorSpace.toHom ((bmSideAlgebras q 1).ι.app _ B))

/-- The vertex of a map is the map of its point. -/
theorem yonedaEquiv_curry_mapOfVertex {P S : SSet.{u}} (v : ((ihom P).obj S) _⦋0⦌) :
    yonedaEquiv (curry (fst P Δ[0] ≫ mapOfVertex v)) = v := by
  have h : fst P (Δ[0] : SSet.{u}) ≫ mapOfVertex v = uncurry (yonedaEquiv.symm v) := by
    rw [mapOfVertex, ← Category.assoc,
      show fst P (Δ[0] : SSet.{u}) ≫ lift (𝟙 P) (stdSimplex.isTerminalObj₀.from P) = 𝟙 _ from
        CartesianMonoidalCategory.hom_ext _ _ (by simp)
          (stdSimplex.isTerminalObj₀.hom_ext _ _), Category.id_comp]
  rw [h, curry_uncurry, Equiv.apply_symm_apply]

/-- The bimodules of a family of sections that is `A` on `a₋` and `B` on `a₊`. -/
def familyBimodules : K ⟶ bimoduleObjectsOver q A B :=
  pullback.lift (Subcomplex.lift _ (range_familyFunctors hq hi hA hk))
    (stdSimplex.isTerminalObj₀.from K) (by
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, bimoduleAlgebraRestriction_fst, Subcomplex.lift_ι_assoc, familyFunctors,
        pullback.lift_fst_assoc, curry_pre_app_assoc, ← curry_natural_right]
      simp only [Category.assoc, comp_const, const_comp, familyOverAlgebra_toModule]
      rw [← comp_whiskerRight_assoc, assToRM_prModuleSlice, hB, curry_fst_comp]
      exact congrArg const (yonedaEquiv_curry_mapOfVertex _))

/-- The functor of the bimodules of a family is its left modules. -/
theorem familyBimodules_fst :
    familyBimodules hq hi hA hk hB ≫ (pullback.fst _ _ :
        bimoduleObjectsOver q A B ⟶ rightModuleObjects (leftModuleOperadOver.proj q A)) ≫
      (rightModuleObjects (leftModuleOperadOver.proj q A)).ι ≫ pullback.fst _ _ =
        curry (familyOverAlgebra hq hi hA) := by
  rw [familyBimodules, pullback.lift_fst_assoc, Subcomplex.lift_ι_assoc, familyFunctors,
    pullback.lift_fst]

end FoundationalLemmas.OverAlgebra

end
