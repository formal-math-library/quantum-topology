import Canon.ClassicalLanglands.Picard.Proofs
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.TrivialDeterminant
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.CurveBase
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.JacobianModuli

/-!
# The moduli of line bundles with connection of a pointed curve

A pointed smooth projective curve `(X, x)` has a commutative group scheme `S`, smooth of
dimension twice the genus and connected, with a line bundle with connection along `X` on `X × S`,
trivial along `x`, whose pullbacks give each line bundle with connection along `X` on each
`X × T`, trivial along `x`, exactly once.

## Main results

* `ClassicalLanglands.exists_connectionModuli_of_curve`: the moduli scheme.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj CurveField
open AlgebraicSet (functionFieldAlgebra)
open ClassicalLanglands.Picard (TwoChartCover exists_twoChartCover)

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- **The moduli of rigidified line bundles with connection on a curve.** -/
theorem exists_connectionModuli_of_curve (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ (S : Over (Spec (CommRingCat.of k))) (_ : GrpObj S) (L : (X ⊗ S).left.Modules)
      (C : ConnectionAlong (fst X S) (snd X S) L),
      IsCommMonObj S ∧
      (letI := CurveBridge.isIntegral X.hom; letI := functionFieldAlgebra X.hom
        SmoothOfRelativeDimension (2 * genus k X.left.functionField) S.hom) ∧
      ConnectedSpace S.left ∧ L.IsInvertible ∧
      Nonempty ((Scheme.Modules.pullback (sectionAlong x S).left).obj L ≅
        SheafOfModules.unit S.left.ringCatSheaf) ∧
      ∀ (T : Over (Spec (CommRingCat.of k))) (N : (X ⊗ T).left.Modules), N.IsInvertible →
        Nonempty ((Scheme.Modules.pullback (sectionAlong x T).left).obj N ≅
          SheafOfModules.unit T.left.ringCatSheaf) →
        ∀ C' : ConnectionAlong (fst X T) (snd X T) N,
          ∃! h : T ⟶ S, ∃ χ : L ⟶ (Scheme.Modules.pushforward (X ◁ h).left).obj N,
            IsIso (((pullbackPushforwardAdjunction (X ◁ h).left).homEquiv _ _).symm χ) ∧
              IsHorizontal C C' (X ◁ h) (whiskerLeft_fst X h) χ := by
  let _ : HasDerivedCategory X.left.Modules := HasDerivedCategory.standard _
  let _ : HasDerivedCategory (ModuleCat.{u} (CommRingCat.of k)) := HasDerivedCategory.standard _
  have := CurveBridge.isIntegral X.hom
  let _ := functionFieldAlgebra X.hom
  obtain ⟨C⟩ : Nonempty (TwoChartCover X.hom) := by
    have := CurveBridge.isCurveField X.hom
    obtain ⟨u, hu⟩ := exists_transcendental (k := k) (K := X.left.functionField)
    exact ⟨(exists_twoChartCover X.hom hu).choose⟩
  obtain ⟨P, U, hP, -, i, hav, hμ, hg, f, hf, -, D, iD, Q, hQ, hT, hD, φ, -, hφ⟩ :=
    picardStack_jacobian_proved X x
  obtain ⟨⟨r, hU⟩, -⟩ := hP 0
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherian X.left := {}
  have hgenus := CurveBridge.genus_eq_finrank_cohomology_one X.hom
  obtain ⟨V, i', P', φ₀, C₀, C₀', -, -, hcomm, hsm, hconn, -, -, -, -, h⟩ :=
    exists_connectionModuli_curve C f r hU hμ hf hQ hT φ hφ hg hgenus.symm
  exact ⟨_, i', _, C₀', hcomm, hgenus ▸ hsm, hconn, Q.bundle.2.pullback _,
    nonempty_pullback_sectionAlong_curveBundle_iso_unit (comp_abelJacobi_eq_unit r hU hμ hf) Q _,
    h⟩

end ClassicalLanglands

end
