/-
The moduli space of semistable bundles.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.Homogeneous
import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Canon.Lemmas.FurtherProofs.BundleQuotient.BlockLinear
import Canon.Lemmas.FurtherProofs.BundleQuotient.Covectors
import Canon.Lemmas.FurtherProofs.BundleQuotient.Geometry
import Canon.Lemmas.FurtherProofs.BundleQuotient.Glue
import Canon.Lemmas.FurtherProofs.BundleQuotient.Irreducible
import Canon.Lemmas.FurtherProofs.BundleQuotient.Points
import Canon.Lemmas.FurtherProofs.BundleQuotient.SemistableFamilies
import Canon.Lemmas.FurtherProofs.BundleQuotient.Smooth
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaAtlas

/-!
# The moduli space of semistable bundles

The families of bundles with a frame whose determinant is invertible are an atlas of the stack of
semistable bundles.  Its quotient is a normal and integral scheme, separated and of finite type, and
a moduli space of semistable bundles.

## Main results

* `BundleQuotient.Setting.exists_quotient`: the moduli space as the quotient of an atlas.
-/

noncomputable section

universe u

open TensorProduct CategoryTheory AlgebraicGeometry Limits
open ClassicalLanglands RightComodule Polynomial StatementNotions
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover)

namespace BundleQuotient.Setting

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- **The moduli space of semistable bundles** is the quotient of an atlas of families with an
invertible determinant; the covectors of the atlas are good for a given bundle. -/
theorem exists_quotient (D : Setting C.toTwoChartCurve H) (hD : D.DetectsSemistable)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (hline : ∀ T T' : TwoChartTorsor H C.toTwoChartCurve k,
      ∃ F : TwoChartTorsor H C.toTwoChartCurve k[X],
        Nonempty (TwoChartTorsor.Hom (aeval (0 : k)) F T) ∧
          Nonempty (TwoChartTorsor.Hom (aeval (1 : k)) F T'))
    {T₀ : TwoChartTorsor H C.toTwoChartCurve k} {l₀ w₀} (h₀ : D.IsThetaFrame l₀ T₀ w₀) :
    ∃ (L : Type u) (_ : CommRing L) (_ : HopfAlgebra k L) (g : Fin D.a → Fin D.a → L)
      (ν : L →ₗ[k] k) (ι : Type u) (_ : Finite ι) (l : ι → Fin (D.r * D.e) → Fin D.r → k)
      (A : QuotientCharts L (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙
        Bun.toBase) ι)
      (Q : A.Quotient), IsBlockLinear k D.frameBlock g ∧ IsNormalizedIntegral ν ∧
        Algebra.FiniteType k L ∧ IsDomain L ∧ D.IsThetaAtlas l g A ∧ A.IsAtlas ∧
        (∀ i, D.IsThetaFrame (l i) T₀ w₀) ∧
        (∀ i, Algebra.FinitePresentation k (A.B i) ∧ IsDomain (A.B i) ∧ Algebra.Smooth k (A.B i)) ∧
        IsModuliSpace (⟨Q.pt, Q.q⟩ : Cocone (ObjectProperty.ι Bun.HasSemistableAdjoint ⋙
          Bun.toBase)) ∧
        IsSeparated Q.pt.hom ∧ LocallyOfFiniteType Q.pt.hom ∧ CompactSpace Q.pt.left ∧
        IsIntegral Q.pt.left ∧ ∀ p, IsIntegrallyClosed (Q.pt.left.presheaf.stalk p) := by
  obtain ⟨Λ, hΛ, hΛ'⟩ := D.exists_finset h₀
  obtain ⟨L, _, _, g, ν, hg, hν, hL, hL'⟩ := exists_isBlockLinear (k := k) D.frameBlock
  let l : Λ → Fin (D.r * D.e) → Fin D.r → k := Subtype.val
  obtain ⟨A, hfp, hA⟩ := exists_isThetaAtlas hD hμ hg l
  have hatlas : A.IsAtlas := hA.isAtlas hD hg fun K _ _ T l' w h ↦
    let ⟨l'', h₁, h₂⟩ := hΛ' K T l' w h
    ⟨⟨l'', h₁⟩, h₂⟩
  have := Bun.isFiberedInGroupoids_hasSemistableAdjoint H X
  obtain ⟨Q⟩ := hatlas.nonempty_quotient hν
  have hB (i : Λ) : IsDomain (A.B i) ∧ Algebra.Smooth k (A.B i) := by
    obtain ⟨U, v, M, f, -, hU, hv, -⟩ := hA.exists_model i
    have := hfp i
    have := hU.formallySmooth hμ
    have : Algebra.Smooth k (A.B i) := ⟨this, hfp i⟩
    obtain ⟨ψ, -⟩ := (hU.existsUnique k T₀ w₀ (hΛ i.1 i.2)).exists
    have := ψ.toRingHom.domain_nontrivial
    exact ⟨hU.isDomain hg hv hline, ‹_›⟩
  have (i : Λ) : IsDomain (A.B i) := (hB i).1
  have (i : Λ) : Algebra.Smooth k (A.B i) := (hB i).2
  have (i : Λ) : Algebra.FiniteType k (A.B i) := have := hfp i; inferInstance
  have (i : Λ) : IsIntegrallyClosed (A.B i) :=
    FurtherTheory.GinzburgKazhdan.isIntegrallyClosed_of_smooth k _
  have hK (K : Type u) [Field K] [Algebra k K] : IsDomain (K ⊗[k] L) :=
    LanglandsSatake.isDomain_tensorProduct K L
  obtain ⟨M₀⟩ := BunG.nonempty_model T₀
  have hM₀ := hasSemistableAdjoint_of_isThetaFrame hD M₀ h₀
  have hr (i j : Λ) : A.ratio i j ≠ 0 := fun h ↦ by
    obtain ⟨f, b, hb, -⟩ := hA.exists_liesOver M₀ hM₀ (i := i) (hΛ i.1 i.2)
    obtain ⟨f', b', hb', -⟩ := hA.exists_liesOver M₀ hM₀ (i := j) (hΛ j.1 j.2)
    simpa [hatlas.ratio_self, h] using hatlas.ratio_mul _ hb hb' i
  have : Nonempty Λ := by
    obtain ⟨l', h', -⟩ := hΛ' k T₀ _ _ h₀
    exact ⟨⟨l', h'⟩⟩
  exact ⟨L, _, _, g, ν, Λ, inferInstance, l, A, Q, hg, hν, hL, hL', hA, hatlas,
    fun i ↦ hΛ i.1 i.2, fun i ↦ ⟨hfp i, hB i⟩, Q.isModuliSpace hatlas hν hK,
    Q.isSeparated hatlas hν, Q.locallyOfFiniteType hν, Q.compactSpace, Q.isIntegral hr,
    Q.isIntegrallyClosed⟩

end BundleQuotient.Setting
