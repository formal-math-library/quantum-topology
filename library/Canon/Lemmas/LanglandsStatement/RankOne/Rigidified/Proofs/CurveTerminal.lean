import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.Proofs.CurveModuliExists
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.RigidifiedTerminal

/-!
# The rigidified local systems of rank one on a pointed curve

A pointed smooth projective curve `(X, x)` has a torsor of the multiplicative group with a
connection along `X` and a point over the section along `x`, on `X × S` for a smooth connected
commutative group scheme `S` of dimension twice the genus, to which every other such torsor with
connection and point has exactly one map, over exactly one map of the bases.

## Main results

* `ClassicalLanglands.exists_terminal_rigidified_of_curve`: the terminal rigidified local system.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory DerivedGeometry
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open AlgebraicSet (functionFieldAlgebra)
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 2000000 in
-- morphisms into a product are slow to unify
/-- **The terminal rigidified local system of rank one of a pointed curve.** -/
theorem exists_terminal_rigidified_of_curve (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ (S : Over (Spec (CommRingCat.of k))) (_ : GrpObj S)
      (P : SchemeTorsor (multiplicativeGroup k) (X ⊗ S)) (c : P.ConnectionAlongFst)
      (σ : S ⟶ P.tot),
      IsCommMonObj S ∧
      (letI := CurveBridge.isIntegral X.hom; letI := functionFieldAlgebra X.hom
        SmoothOfRelativeDimension (2 * CurveField.genus k X.left.functionField) S.hom) ∧
      ConnectedSpace S.left ∧ σ ≫ P.proj = sectionAlong x S ∧
      ∀ (T : Over (Spec (CommRingCat.of k))) (Q : SchemeTorsor (multiplicativeGroup k) (X ⊗ T))
        (c' : Q.ConnectionAlongFst) (σ' : T ⟶ Q.tot), σ' ≫ Q.proj = sectionAlong x T →
        ∃! h : T ⟶ S, ∃! m : SchemeTorsor.MapOver (X ◁ h) Q P,
          m.Commutes (firstOver X ◁ h) (whisker_exchange (firstSnd X) h)
            (whisker_exchange (firstFst X) h) c'.iso c.iso ∧ σ' ≫ m.hom = h ≫ σ := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨S, i, L, C, hcomm, hsm, hconn, hL, hxL, huniv⟩ := exists_connectionModuli_of_curve X x
  obtain ⟨P, c, C₀, σ, ψ, hσ, hC₀, hψ⟩ :=
    SchemeTorsor.exists_rigidified_of_connection x hL hxL C
  refine ⟨S, i, P, c, σ, hcomm, hsm, hconn, hσ, fun T Q c' σ' hσ' => ?_⟩
  obtain ⟨h, ⟨m, hm⟩, huniq⟩ :=
    SchemeTorsor.existsUnique_classifyingMap hC₀ hσ hσ' ψ hψ (huniv T) c'
  refine ⟨h, ⟨m, hm, fun m' hm' => ?_⟩, fun h' ⟨m', hm', _⟩ => huniq h' ⟨m', hm'⟩⟩
  exact SchemeTorsor.rigidifiedMap_eq hσ' (surjective_app_snd_left x T ⊤)
    (hm'.2.trans hm.2.symm)

end ClassicalLanglands

end
