/-
Roots of determinant bundles on the stack of bundles are ample.
-/
import Canon.Lemmas.FurtherProofs.BundleProducts.TrivialPoint
import Canon.Lemmas.FurtherProofs.BundleQuotient.Ample
import Canon.Lemmas.FurtherProofs.BundleQuotient.BasicExtension
import Canon.Lemmas.FurtherProofs.BundleQuotient.ChartGenerators
import Canon.Lemmas.FurtherProofs.BundleQuotient.Powers
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaBundle
import Canon.Lemmas.FurtherProofs.SemistableCriterion.TrivialBundle

/-!
# Roots of determinant bundles are ample

Let a reductive group have a representation with irreducible blocks whose trace form is a multiple
of an invariant form.  A power of a root of determinant bundles for this form comes from an ample
line bundle on the moduli space of semistable bundles, because the determinants that cut out the
charts of the moduli space are sections of it.

## Main results

* `BundleQuotient.isAmpleGenerator_of_isDeterminantRoot`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Polynomial
open ClassicalLanglands HopfAlgebra StatementNotions
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver

namespace BundleQuotient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

variable (H C) in
/-- Some bundle is semistable. -/
theorem exists_model_hasSemistableAdjoint (hH : IsReductive k H) :
    ∃ (T : TwoChartTorsor H C.toTwoChartCurve k) (M : Model T),
      M.E.HasSemistableAdjoint (snd X ((Spec (.of k)).asOver (Spec (.of k)))).left := by
  obtain ⟨T, q₀, q₁, h⟩ := BunG.exists_isRealisation_family (R := k) C
    ((Bun.trivialPoint X ((Spec (.of H)).asOver (Spec (.of k)))).torsor.pullback (X ◁ toUnit _))
  exact ⟨T, ⟨_, q₀, q₁, h⟩, Bun.hasSemistableAdjoint_trivialPoint hH X k _ (toUnit _)⟩

/-- **Roots of determinant bundles are ample**: one that generates the group of line bundles is an
ample generator. -/
theorem isAmpleGenerator_of_isDeterminantRoot [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) {V : BlockRepresentation k H} (hV : V.IsIrreducible) {m : ℕ} (hm : 0 < m)
    {b : LinearMap.BilinForm k (PointDerivation k H)}
    (hb : (FDComod.ofMatrix V.c V.isComatrix).traceForm = m • b)
    (hline : ∀ T T' : TwoChartTorsor H C.toTwoChartCurve k,
      ∃ F : TwoChartTorsor H C.toTwoChartCurve k[X],
        Nonempty (TwoChartTorsor.Hom (aeval (0 : k)) F T) ∧
          Nonempty (TwoChartTorsor.Hom (aeval (1 : k)) F T'))
    {L : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of k))))}
    (hL : FurtherNotions.IsDeterminantRoot X b L) (hL₁ : ∀ L' : StackModule (Bun.toBase (C := X)
      (G := (Spec (.of H)).asOver (Spec (.of k)))), L'.IsLineBundle → ∃ n : ℕ,
        Nonempty (L' ≅ L.tensorPow n) ∨ Nonempty (L'.tensor (L.tensorPow n) ≅ L.tensorPow 0))
    (hL₂ : ∀ n, (L.tensorPow n).sections ≠ ⊥) : IsAmpleGenerator Bun.HasSemistableAdjoint L := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨D, rfl, -, hD⟩ := exists_detectsSemistable C hH hV 0
  obtain ⟨T, M, hM⟩ := exists_model_hasSemistableAdjoint H C hH
  obtain ⟨l, w, h⟩ := (hD.2 T M).1 hM
  obtain ⟨L', _, _, g, ν, ι, _, l, A, Q, -, hν, -, -, hA, hatlas, -, -, hQ, -⟩ :=
    D.exists_quotient hD hμ hline h
  have := Bun.isFiberedInGroupoids_hasSemistableAdjoint H X
  obtain ⟨N, _, σ, hN, hσ, hσ'⟩ := Q.exists_isAmple hatlas hν
  obtain ⟨i⟩ := hA.nonempty_iso hD hatlas (Q.isLineBundle_pullModule hN.1)
    (fun i ↦ Q.pull_mem_sections (σ i)) (Q.isGenerator_pull hN.1 hσ) hσ' hV.det_of hL hb
  obtain ⟨j⟩ := Q.nonempty_pullModule_tensorPower hN.1 2
  refine ⟨hL.1, hL₁, ⟨_, Bun.hasSemistableAdjoint_trivialPoint hH X, inferInstanceAs
    (Nonempty (Spec (CommRingCat.of k)))⟩, Setting.exists_opens hD, ⟨_, Q.q⟩, 2 * (D.r * m), _, hQ,
    Nat.mul_pos two_pos (Nat.mul_pos D.r_pos hm), hL₂ _,
    (isAmple_tensorPower_iff hN.1 two_pos).2 hN, ?_⟩
  rw [StackModule.ofScheme_eq _ (Limits.Cocone.w ⟨Q.pt, Q.q⟩)]
  exact ⟨j ≪≫ i⟩

end BundleQuotient

end
