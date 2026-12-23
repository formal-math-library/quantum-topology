import Canon.Lemmas.HigherCat.DiscreteWeightedLimit
import Mathlib.AlgebraicTopology.CechNerve

/-!
# Weighted limits of the simplicial object of powers

The simplicial object of the powers of an object `K` is determined by its level zero.  So a map of
weights `A ⟶ Δ[n]` that is bijective on vertices, such as the inclusion of a boundary for `1 ≤ n`
or of a horn for `2 ≤ n`, restricts it by an isomorphism.

## Main results

* `SSet.DiscreteBisimplicial.isIso_stdSimplexRestriction_power`
-/

open CategoryTheory Limits Opposite Simplicial

namespace SSet.DiscreteBisimplicial

@[reassoc]
theorem stdSimplexRestriction_π {ℳ : Type*} [Category* ℳ] (X : SimplicialObject ℳ) {n : ℕ}
    {A : SSet.{0}} (i : A ⟶ Δ[n]) [HasWeightedLimit A X] {j : SimplexCategoryᵒᵖ} (x : A.obj j) :
    stdSimplexRestriction X i ≫ A.weightedLimObjObjπ X x =
      X.map (stdSimplex.objEquiv (i.app j x)).op :=
  Functor.isLimitWeightedLimCone_fac _ _ _ _ x

variable {C : Type*} [Category* C] [HasFiniteProducts C] (K : C) {Z : C} {j k : SimplexCategoryᵒᵖ}

/-- A factor of a power. -/
noncomputable def powerπ (a : Fin (j.unop.len + 1)) : (cechNerveTerminalFrom K).obj j ⟶ K :=
  Pi.π _ a

variable {K} in
/-- The map to a power with given components. -/
noncomputable def powerLift (f : Fin (j.unop.len + 1) → (Z ⟶ K)) :
    Z ⟶ (cechNerveTerminalFrom K).obj j :=
  Pi.lift f

@[reassoc (attr := simp)]
theorem powerLift_π (f : Fin (j.unop.len + 1) → (Z ⟶ K)) (a : Fin (j.unop.len + 1)) :
    powerLift f ≫ powerπ K a = f a :=
  Pi.lift_π _ _

@[reassoc (attr := simp)]
theorem map_powerπ (f : j ⟶ k) (a : Fin (k.unop.len + 1)) :
    (cechNerveTerminalFrom K).map f ≫ powerπ K a = powerπ K (f.unop.toOrderHom a) :=
  Pi.lift_π _ _

variable {K} in
theorem power_hom_ext {f g : Z ⟶ (cechNerveTerminalFrom K).obj j}
    (h : ∀ a, f ≫ powerπ K a = g ≫ powerπ K a) : f = g :=
  Pi.hom_ext _ _ h

/-- The boundary of a simplex of positive dimension contains its vertices. -/
theorem bijective_boundary_ι_app_zero (n : ℕ) :
    Function.Bijective ((boundary.{0} (n + 1)).ι.app (op ⦋0⦌)) :=
  ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩, rfl⟩⟩

/-- A map of weights that is bijective on vertices restricts the powers of an object by an
isomorphism. -/
theorem isIso_stdSimplexRestriction_power {n : ℕ} {A : SSet.{0}} (i : A ⟶ Δ[n])
    (hi : Function.Bijective (i.app (op ⦋0⦌))) [HasWeightedLimit A (cechNerveTerminalFrom K)] :
    IsIso (stdSimplexRestriction (cechNerveTerminalFrom K) i) := by
  choose v hv using fun a : Fin (n + 1) ↦ hi.2 (stdSimplex.obj₀Equiv.symm a)
  refine ⟨powerLift fun a ↦ A.weightedLimObjObjπ _ (v a) ≫ powerπ K 0, power_hom_ext fun a ↦ ?_,
    Functor.weightedLimObjObj.hom_ext fun {k} x ↦ power_hom_ext fun a ↦ ?_⟩
  · rw [Category.assoc, powerLift_π, stdSimplexRestriction_π_assoc, map_powerπ, hv]
    exact (Category.id_comp _).symm
  · have h := congrArg (· ≫ powerπ K 0) (Functor.weightedLimObjObj_w A (cechNerveTerminalFrom K) x
      (SimplexCategory.const ⦋0⦌ k.unop a).op)
    simp only [Category.assoc, map_powerπ] at h
    rw [Category.assoc, Category.assoc, stdSimplexRestriction_π_assoc, map_powerπ, powerLift_π,
      Category.id_comp]
    refine Eq.trans ?_ h.symm
    congr 2
    refine hi.1 ((hv _).trans ?_)
    rw [NatTrans.naturality_apply]
    exact stdSimplex.ext _ _ fun b ↦ by fin_cases b; rfl

end SSet.DiscreteBisimplicial
