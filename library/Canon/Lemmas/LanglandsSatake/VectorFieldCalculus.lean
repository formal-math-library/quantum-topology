/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageTensor.CoordinateFields

/-!
# Vector fields on sections of D-modules

The rules used on charts: a map over the base fixes constants, a vector field acts on a multiple
of a section by the Leibniz rule, an expression of a covariant derivative restricts, and
coordinates give one. They need neither tuples of D-modules nor the multilinear derivative built
on these rules.

## Main results

* `LanglandsSatake.operatorSMul_functionSMul`: the Leibniz rule.
* `LanglandsSatake.representsDerivative_coord`: the expression in coordinates.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- The pullback of functions along a map over the base fixes the constants. -/
theorem appLE_base_algebraMap (f : Y ⟶ X) {U : X.left.Opens} {W : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ U) (c : k) :
    f.left.appLE U W h (algebraMap k Γ(X.left, U) c) = algebraMap k Γ(Y.left, W) c := by
  have e := Scheme.Hom.appLE_comp_appLE f.left X.hom ⊤ U W (fun _ _ => trivial) h
  simp only [Over.w f] at e
  exact ConcreteCategory.congr_hom e ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)

/-- A vector field moves past a function by differentiating it. -/
theorem operatorSMul_functionSMul {W : X.left.Opens} {v : differentialOperatorsOn X W}
    (hv : IsVectorField v) (q : Γ(X.left, W)) (s : DSections M W) :
    operatorSMul M v (functionSMul M q s) =
      functionSMul M (v.1 ⟨W, le_rfl⟩ q) s + functionSMul M q (operatorSMul M v s) := by
  have e : v * mulOn X W q = mulOn X W (v.1 ⟨W, le_rfl⟩ q) + mulOn X W q * v := by
    refine Subtype.ext (funext fun V => LinearMap.ext fun r => ?_)
    change v.1 V (restrictSections X V.2 q * r) =
      restrictSections X V.2 (v.1 ⟨W, le_rfl⟩ q) * r + restrictSections X V.2 q * v.1 V r
    rw [v.2.1 ⟨W, le_rfl⟩ V V.2, hv]
    ring
  let α := (differentialOperatorSheaf X).obj.obj (op W)
  exact (mul_smul (α := α) v (mulOn X W q) s).symm.trans
    ((congrArg (fun Q => operatorSMul M Q s) e).trans
      ((add_smul (R := α) _ _ _).trans (congrArg _ (mul_smul (α := α) _ _ _))))

/-- An expression of a covariant derivative gives one on every smaller open. -/
theorem representsDerivative_restrict {U V : X.left.Opens} {m : DSections M U} {r : ℕ}
    {a : Fin r → Γ(X.left, U)} {n : Fin r → DSections M U}
    (hm : RepresentsDerivative M U m a n) (h : V ≤ U) :
    RepresentsDerivative M V (restrictDSection M h m) (fun i => restrictSections X h (a i))
      fun i => restrictDSection M h (n i) := by
  intro U' h' v hv
  simp only [restrictDSection_restrictDSection, restrictSections_restrictSections]
  exact hm U' (h'.trans h) v hv

/-- The coordinates and their derivations express the covariant derivative. -/
theorem representsDerivative_coord {T : X.left.Opens} (hT : IsAffineOpen T) {N : ℕ}
    (c : CoordinateSystem k Γ(X.left, T) (Fin N)) (s : DSections M T) :
    RepresentsDerivative M T s c.coord fun i => operatorSMul M (coordinateField hT c i) s := by
  intro U' h v hv
  let act := (smulAddHom ((differentialOperatorSheaf X).obj.obj (op U')) (DSections M U')).flip
    (restrictDSection M h s)
  refine ((congrArg act (hv.eq_sum hT c h)).trans (map_sum act _ _)).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [restrictDSection_operatorSMul]
  exact mul_smul (α := (differentialOperatorSheaf X).obj.obj (op U')) _ _
    (restrictDSection M h s)

end LanglandsSatake

end
