/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.ProductFamilyModule
import Canon.Lemmas.LanglandsSatake.Fibre.SwapLiftTranslated

/-!
# Lifts into the translate of the module of the opposite pair

For objects `A`, `A'` of levels `N`, `a` and `N + a = b` the modules of the families of pairs of
`A`, `A'` and of `A'`, `A` live on the windows of level `b` times the line.  Every map between the
cuts at a point `c ≠ 0` of the first and of the translate of the second is that of a map.

## Main results

* `LanglandsSatake.surjective_map_cutTarget_satake_translation`: the lift.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement HopfAlgebra ClassicalLanglands.ProperComparison DerivedCategory
  CategoryTheory.Abelian
open scoped Polynomial
open Polynomial (X C)

namespace LanglandsSatake

attribute [local instance] AlgebraicGeometry.zariskiTopologyPoints smooth_line smooth_coordinates
  smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver quasiCompact_graphAmbient_baseOver
  MatrixRealisation.smooth_latticeAmbient standardDModuleDerived smooth_smoothVariety smooth_prodObj
  quasiCompact_prodObj SheafOfModules.hasExt HasFiniteBiproducts.of_hasFiniteProducts
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback
  smooth_prod smooth_prodVariety quasiCompact_prodVariety smooth_familySources
  smooth_ambientPairParameter smooth_tripleObj quasiCompact_tripleObj smooth_ambientPair
  smooth_baseOver smooth_graphAmbient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (B : BorelTorus k H Λ)
  (ρ : MatrixRealisation k H) {N a b : ℕ} (hb : N + a = b)
  (I : HolonomicInputs (holonomicPreservation.{u + 1} (k := k)))

variable {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra k[X] R'] [IsScalarTower k k[X] R']
  [IsLocalization.Away (X : k[X]) R'] [Algebra.Smooth k R']
  (hs : IsUnit (IsScalarTower.toAlgHom k k[X] R' X))
  {r q : R'[X]} (hq : IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] R' X) r q)
  {A A' : ρ.SatakeCategory B} (hA : HasSatakeLevel ρ B A N) (hA' : HasSatakeLevel ρ B A' a)

variable {r' q' : R'[X]} (hq' : IsRootMultiplier a N (IsScalarTower.toAlgHom k k[X] R' X) r' q')
  (hb' : a + N = b)
  {L L' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k ⨯ baseOver k k[X]))}
  (hL : IsHolonomicDModule L) (hL' : IsHolonomicDModule L')
  (hLe : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf _)) (p : L ⟶ Q), Epi p →
    isQuasicoherentDModule _ Q →
      IsZero (Q.over (puncture (ambientVariety ρ b) (X : k[X]))) → IsZero Q)
  (hL'i : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf _)) (f : Q ⟶ L'), Mono f →
    isQuasicoherentDModule _ Q →
      IsZero (Q.over (puncture (ambientVariety ρ b) (X : k[X]))) → IsZero Q)
  [IsOpenImmersion (parameterChange (IsScalarTower.toAlgHom k k[X] R')
    (ρ.latticeAmbient b k)).left]
  (e : (restrictDModules (parameterChange (IsScalarTower.toAlgHom k k[X] R')
      (ρ.latticeAmbient b k))).obj L ≅
    (pushforwardDModule (familySumAmbient ρ
        (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
        fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1)).obj
      ((modulePullback (prod.fst : (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯
        baseOver k R' ⟶ _)).obj
        (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
          (StableSystem.obj A.obj N)).obj (StableSystem.obj A'.obj a))))
  (e' : (restrictDModules (parameterChange (IsScalarTower.toAlgHom k k[X] R')
      (ρ.latticeAmbient b k))).obj L' ≅
    (pushforwardDModule (familySumAmbient ρ
        (slotRootSplit ρ a N b (IsScalarTower.toAlgHom k k[X] R' X) r' q')
        fun j => (exists_inverse_slotRootSplit ρ hs hq' hb' j).imp fun _ e => e.1)).obj
      ((modulePullback (prod.fst : (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k) ⨯
        baseOver k R' ⟶ _)).obj
        (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient N k)).obj
          (StableSystem.obj A'.obj a)).obj (StableSystem.obj A.obj N))))
  {c : k} (hc : c ≠ 0)

include I hA hA' hL hL' hLe hL'i e e' hc in
/-- **Every map between the cuts at a non-zero point of the module of a pair and of the translate
of that of the opposite pair is that of a map of the modules.** -/
theorem surjective_map_cutTarget_satake_translation :
    Function.Surjective
      ((cutTarget (parameterFunction (ρ.latticeAmbient b k) (X - C c : k[X]))).map :
        (L ⟶ (modulePullback (lineProductTranslation ρ b)).obj L') → _) := by
  have := smoothOfRelativeDimension_fst_away (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
    (R' := R')
  exact exists_map_cutTarget_eq_translation ρ hb hs hq hq' e' I hc
    (isHolonomicDModule_externalProduct inferInstance (hA.2 N le_rfl).1.1 (hA'.2 a le_rfl).1.1)
    (isHolonomicDModule_externalProduct inferInstance (hA'.2 a le_rfl).1.1 (hA.2 N le_rfl).1.1)
    hL hL' hLe hL'i e

end LanglandsSatake

end
