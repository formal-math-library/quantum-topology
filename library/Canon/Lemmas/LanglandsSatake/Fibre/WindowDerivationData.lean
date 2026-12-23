/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.PairingFamilies
import Canon.Lemmas.LanglandsSatake.Fibre.PointProductsInstance
import Canon.Lemmas.LanglandsSatake.Fibre.WindowBottomLaws
import Canon.Lemmas.LanglandsSatake.Fibre.WindowCupInputs

/-!
# The classes that make cups derivations, at the windows of graphs

At the products of the functions of the point the determinant classes of the windows have the
properties that the monoidal structure on cohomology asks of them: they are even, add under
composition, are classes times units on the factors, and give the cups on the bottom classes.

## Main results

* `LanglandsSatake.exists_windowDerivationData`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

namespace LanglandsSatake

open SmoothSpace

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
  (N : AssociatorSystem (smoothExternalSystem k))
  (hN : N.CarriesPairing (fstV := fun _ _ => prod.fst) (sndV := fun _ _ => prod.snd)
    fun P Q A B => externalPairing P.toOver Q.toOver A B)

/-- **The classes of the determinant lines**, as the derivation of cohomology asks for them. -/
theorem exists_windowDerivationData
    (mult : PairingWindows.MultFamily (smoothExternalSystem k) (windowSpace ρ))
    (hmul : ∀ a b c, mult a b c = windowMult ρ a b c) :
    ∃ (c : Fin ρ.count → ∀ a b n, Ext.{u}
          (((smoothPullbackSystem k).pull
            ((smoothPointProducts N hN).terminal.from (windowSpace ρ a b))).obj
              (smoothPointProducts N hN).O)
          (((smoothPullbackSystem k).pull
            ((smoothPointProducts N hN).terminal.from (windowSpace ρ a b))).obj
              (smoothPointProducts N hN).O) n)
      (c₁ c₂ : Fin ρ.count → ∀ a b c' n, Ext.{u}
          (((smoothPullbackSystem k).pull ((smoothPointProducts N hN).terminal.from
            (((smoothExternalSystem k).tensor.obj (windowSpace ρ b c')).obj
              (windowSpace ρ a b)))).obj (smoothPointProducts N hN).O)
          (((smoothPullbackSystem k).pull ((smoothPointProducts N hN).terminal.from
            (((smoothExternalSystem k).tensor.obj (windowSpace ρ b c')).obj
              (windowSpace ρ a b)))).obj (smoothPointProducts N hN).O) n),
      (∀ i a b, IsEven (c i a b)) ∧
      (∀ i b c',
        gradedPre (((smoothPullbackSystem k).compMap (mult 0 b c') _ _
            ((smoothPointProducts N hN).terminal.hom_ext _ _)).app (smoothPointProducts N hN).O)
            (gradedMap ((smoothPullbackSystem k).pull (mult 0 b c')) (c i 0 c')) =
          gradedPost (c₁ i 0 b c' + c₂ i 0 b c')
            (((smoothPullbackSystem k).compMap (mult 0 b c') _ _
              ((smoothPointProducts N hN).terminal.hom_ext _ _)).app
                (smoothPointProducts N hN).O)) ∧
      (∀ i a b c', gradedPre ((smoothPointProducts N hN).iota (windowSpace ρ b c')
            (windowSpace ρ a b))
          ((smoothExternalSystem k).extClasses (c i b c') (gradedOf (𝟙 _))) =
        gradedPost (c₁ i a b c')
          ((smoothPointProducts N hN).iota (windowSpace ρ b c') (windowSpace ρ a b))) ∧
      (∀ i a b c', gradedPre ((smoothPointProducts N hN).iota (windowSpace ρ b c')
            (windowSpace ρ a b))
          ((smoothExternalSystem k).extClasses (gradedOf (𝟙 _)) (c i a b)) =
        gradedPost (c₂ i a b c')
          ((smoothPointProducts N hN).iota (windowSpace ρ b c') (windowSpace ρ a b))) ∧
      ∀ i (A : ρ.SatakeCategory P), ∃ n, ∀ b, n ≤ b → ∀ x,
        windowBottom ρ γ hγ (fun b => toPoint (windowSpace ρ 0 b)) A b
            (((ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ)).app A).hom x) =
          gradedComp (c i 0 b)
            (windowBottom ρ γ hγ (fun b => toPoint (windowSpace ρ 0 b)) A b x) := by
  refine ⟨fun i => windowCup ρ i, fun i => windowCupFst ρ i, fun i => windowCupSnd ρ i,
    fun i => isEven_windowCup ρ i,
    fun i b c' => gradedPre_gradedMap_windowCup ρ i 0 b c' (hmul 0 b c') _,
    fun i a b c' => gradedPre_extClasses_pointDeterminantClass_fst ρ i _,
    fun i a b c' => gradedPre_extClasses_pointDeterminantClass_snd ρ i _,
    fun i A => exists_windowBottom_cupMap ρ γ hγ _ i A⟩

end LanglandsSatake

end
