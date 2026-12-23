import Canon.Lemmas.FurtherNotions.KnorrerPush.Agreement
import Canon.Lemmas.FurtherNotions.KnorrerPush.Extension

/-!
# Lifts of maps to extensions

A map of extensions lifts a map of factorizations on the upper space if its part without generators
is this map there.

## Main results

* `FurtherNotions.KnorrerPush.pullbackMap_comp_eq_iff`: the condition for a lift on the coefficients.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory FurtherNotions.OblomkovRozansky
open FurtherTheory.EquivariantSplitting hiding valueC
open EquivariantFactorization (IsConstantMap)
open scoped TensorProduct

namespace FurtherNotions.KnorrerPush

section

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {V : SubMulAction (EquivGroup G n ℓ) S.Point} [Fact (S.IsClosedLocus V)] {F : S.Point → ℂ}
  {P P' : MixedFactorization S F}
  {M M' : MixedFactorization (S.restrictSpace V) fun z => F ((S.inclusion V).toFun z)}
  {q : P.carrier →ₗ[ℂ] M.carrier} {q' : P'.carrier →ₗ[ℂ] M'.carrier}

/-- On constants a map acts by its coefficients. -/
theorem cochainMap_constC {X Y : MixedFactorization S F} (k : X ⟶ Y) (v : X.carrier)
    (T : Finset (Root n ℓ)) (z : S.Point) : (cochainMap k (constC v)).1 T z = k.field T z v :=
  congrFun (congrFun (coe_actC_constC k.field k.homogeneous.regular v) T) z

/-- The square of a map and of its lift commutes when their coefficients correspond. -/
theorem pullbackMap_comp_eq_iff (h : IsConstantMap ((S.inclusion V).pullbackObj P) M q)
    (h' : IsConstantMap ((S.inclusion V).pullbackObj P') M' q') (φ : M ⟶ M') (f : P ⟶ P') :
    (S.inclusion V).pullbackMap f ≫ h'.hom = h.hom ≫ φ ↔
      ∀ T (z : (S.restrictSpace V).Point) v, q' (f.field T z.1 v) = φ.field T z (q v) := by
  have e₁ (v : P.carrier) (T z) :
      (cochainMap ((S.inclusion V).pullbackMap f ≫ h'.hom) (constC v)).1 T z =
        q' (f.field T z.1 v) := by
    have e := (cochainMap_comp ((S.inclusion V).pullbackMap f) h'.hom (constC v)).trans
      (congrArg (cochainMap h'.hom) ((congrArg (cochainMap ((S.inclusion V).pullbackMap f))
        (restrictC_constC V v).symm).trans (restrictObjC_cochainMap V f (constC v))))
    exact (congrFun (congrFun (congrArg Subtype.val e) T) z).trans
      ((congrFun (congrFun (h'.act_eq _) T) z).trans (congrArg q' (cochainMap_constC f v T z.1)))
  have e₂ (v : P.carrier) (T z) : (cochainMap (h.hom ≫ φ) (constC v)).1 T z =
      φ.field T z (q v) := by
    have e : cochainMap h.hom (constC v) = valueC q (constC v) := Subtype.ext (h.act_eq _)
    have e := (cochainMap_comp h.hom φ (constC v)).trans
      (congrArg (cochainMap φ) (e.trans (Equation.valueC_constC q v)))
    exact (congrFun (congrFun (congrArg Subtype.val e) T) z).trans (cochainMap_constC φ (q v) T z)
  refine ⟨fun e T z v => by rw [← e₁, e, e₂], fun e => EquivariantFactorization.Hom.ext
    (funext fun T => funext fun z => LinearMap.ext fun v => ?_)⟩
  rw [← cochainMap_constC, ← cochainMap_constC]
  exact (e₁ v T z).trans ((e T z v).trans (e₂ v T z).symm)

end

/-- The product with `π̄^* E` is the one with the pullback of `π_y^* E`. -/
theorem isKoszulProduct_upperPullbackObj {n : ℕ}
    {E : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z}
    {P : MixedFactorization (configurationSpace n 2) (potential n)}
    {gens : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E.carrier ≃ₗ[ℂ] P.carrier}
    (h : IsKoszulProduct gens) : IsKoszulProduct (E := upperPullbackObj E) gens where
  diff_gens z ω := fun w : E.carrier => (h.diff_gens z ω w).trans (congrArg (fun r =>
    gens (exteriorPair (knorrerColumns z) ω ⊗ₜ w + CliffordAlgebra.involute ω ⊗ₜ E.diff ∅ r w))
      (reducedPoint_upperPart z).symm)
  sign_gens := h.sign_gens
  rep_gens := h.rep_gens

end FurtherNotions.KnorrerPush

end
