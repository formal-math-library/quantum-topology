/-
The line bundle of the theta functions is a power of a root of determinant bundles.
-/
import Canon.Lemmas.FurtherNotions.DeterminantRoot
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameDual
import Canon.Lemmas.FurtherProofs.BundleQuotient.InverseBasis
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaGluing
import Canon.Lemmas.FurtherProofs.BundleQuotient.TwistFormula
import Canon.Lemmas.FurtherProofs.BundleQuotient.TwistModule

/-!
# The line bundle of the theta functions

On the moduli space of semistable bundles the theta functions are sections of a line bundle.  The
square of its pullback to the stack of semistable bundles is a power of a root of determinant
bundles, with the trace form of the representation in the exponent.

## Main results

* `BundleQuotient.Setting.IsThetaAtlas.nonempty_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands StatementNotions
open ClassicalLanglands.Picard (TwoChartCover)

namespace BundleQuotient.Setting

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {D : Setting C.toTwoChartCurve H}
  {L : Type u} [CommRing L] [HopfAlgebra k L] {g : Fin D.a → Fin D.a → L} {ι : Type u}
  {l : ι → Fin (D.r * D.e) → Fin D.r → k}
  {A : QuotientCharts L (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙
    Bun.toBase) ι}

/-- **The square of the line bundle of the theta functions is a power of a root of determinant
bundles.** -/
theorem IsThetaAtlas.nonempty_iso (hA : D.IsThetaAtlas l g A) (hD : D.DetectsSemistable)
    (hA' : A.IsAtlas)
    {P : StackModule (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙ Bun.toBase)}
    (hL : P.IsLineBundle) {σ : ι → ∀ y, Γ(P.obj y, ⊤)} (hP : ∀ i, σ i ∈ P.sections)
    (hσ : ∀ i, Scheme.Modules.IsGenerator (P.obj (A.obj i)) (σ i (A.obj i)))
    (hσ' : ∀ i j, σ j (A.obj i) = A.ratioFunction i j • σ i (A.obj i))
    (hdet : (Matrix.of D.c).det = 1)
    {β : LinearMap.BilinForm k (HopfAlgebra.PointDerivation k H)}
    {B : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of k))))}
    (hB : FurtherNotions.IsDeterminantRoot X β B) {m : ℕ}
    (hm : (FDComod.ofMatrix D.c D.isComatrix).traceForm = m • β) :
    Nonempty (P.tensorPow 2 ≅
      (B.tensorPow (2 * (D.r * m))).pullback (ObjectProperty.ι Bun.HasSemistableAdjoint)) := by
  obtain ⟨b, hb, hb'⟩ := D.exists_basis_ofMatrix hdet
  obtain ⟨N', l₀, l₁, hN', h₀, h₁, hl⟩ := exists_twistModule C D.m
  have hG := hB.1.tensorPow m
  obtain ⟨F⟩ := nonempty_frameGenerators b hb h₀ h₁ hl hG
    (nonempty_iso_detCohomologyModule hN' _ b hb' hG (hB.2 _ m hm))
  obtain ⟨φ, -⟩ := hA.exists_iso hD hA' hL hP hσ hσ' hG F
  have h : Nonempty ((B.tensorPow m).tensorPow (2 * D.r) ≅ B.tensorPow (2 * (D.r * m))) := by
    refine ((hG.tensorPow _).class_eq_iff (hB.1.tensorPow _)).1 ?_
    rw [hG.class_tensorPow, hB.1.class_tensorPow, hB.1.class_tensorPow, ← pow_mul]
    congr 1
    ring
  exact ⟨φ ≪≫ (StackModule.pullbackFunctor _).mapIso h.some⟩

end BundleQuotient.Setting
