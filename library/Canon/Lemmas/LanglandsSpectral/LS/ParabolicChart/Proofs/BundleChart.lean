import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.FiniteUnion
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramDet
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Coordinates
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Ambient
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Boundedness
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyLifting
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.ReducedFrames

/-!
# A chart of bundles for closed subgroups

For a smooth closed subgroup of a group with a normalised integral, in characteristic zero, one
smooth affine scheme has a bundle on the curve times it that is affine and smooth over the stack
of bundles and is met by every bundle with connection over a field.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10. The subgroup is the stabiliser of a vector in a representation of an
ambient group, so its bundles are bundles of that group with sections in a quasi-affine orbit.

## Main results

* `LanglandsSpectral.exists_bundleChart_of_closedSubgroup`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open Function
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)

namespace LanglandsSpectral

/-- **A chart of bundles for a closed subgroup**: a smooth affine scheme with a bundle that is
affine and smooth over the stack of bundles and is met by every bundle with connection over a
field. -/
theorem exists_bundleChart_of_closedSubgroup {k H H' : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing H']
    [HopfAlgebra k H'] [Algebra.Smooth k H'] (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] (π : H →ₐc[k] H') (hπ : Surjective π) {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : Algebra.Smooth k R)
      (P : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
        (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))),
      let z : Bun X ((Spec (.of H')).asOver (Spec (.of k))) :=
        ⟨(Spec (.of R)).asOver (Spec (.of k)), P⟩
      Bun.toBase.IsSchematicAt (@IsAffineHom ⊓ @Smooth) z ∧
      ∀ A : LocalSystemPoint X ((Spec (.of H')).asOver (Spec (.of k))),
        IsField A.toBunPoint.algebra →
        Nonempty ((⟨(Spec (.of A.toBunPoint.algebra)).asOver (Spec (.of k)),
          A.toBunPoint.torsor⟩ : Bun X ((Spec (.of H')).asOver (Spec (.of k)))) ⟶ z) := by
  obtain ⟨G, _, _, _, π, μ, hπ, hμ, ⟨O⟩⟩ := exists_ambient_orbitChart π hπ hμ
  have : Algebra.Smooth k G := HopfAlgebra.smooth_of_charZero
  have : Algebra.FinitePresentation k G := inferInstance
  obtain ⟨C, -⟩ := Picard.exists_twoChartCover_etale X.hom
  obtain ⟨N, c, σ, hc, hσ, hdet, htop⟩ := HopfAlgebra.exists_isSelfPairing_det_eq_one k G
  obtain ⟨m, a, hfr⟩ := O.exists_forall_localSystem_frame C hπ hσ hc hdet hμ htop
  obtain ⟨F, hF⟩ := O.exists_universalFrames (C := C.toTwoChartCurve) hπ hσ hc hμ htop m a
  have (i : F.ι) : Algebra.Smooth k (F.B i) :=
    ⟨O.formallySmooth_universalFrames hπ hσ hc hμ htop (isComatrix_comp π hc) F i,
      F.finitePresentation i⟩
  let M := fun i ↦ (nonempty_model (F.U i)).some
  obtain ⟨R, _, _, _, P, hz, hM⟩ := exists_affine_union M fun i t ↦ by
    obtain ⟨d, φ, ψ, h, hψ⟩ := F.isSchematicAt (isComatrix_comp π hc) (M i) t
    exact ⟨d, φ, ψ, h, hψ.smooth⟩
  refine ⟨R, inferInstance, inferInstance, inferInstance, P, hz, fun A hL ↦ ?_⟩
  obtain ⟨T, MT, u, w, hs, hw⟩ := hfr _ _ A.connection hL
  obtain ⟨g, hg, hcov⟩ := F.cover _ T w hs hw
  have := hL.isDomain
  obtain ⟨i, hi⟩ : ∃ i, g i ≠ 0 := by
    by_contra! h
    refine one_ne_zero (α := A.toBunPoint.algebra) (Ideal.mem_bot.1 ?_)
    exact (hg ▸ Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact Ideal.mem_bot.2 (h i)) :
      ⊤ ≤ (⊥ : Ideal A.toBunPoint.algebra)) Submodule.mem_top
  obtain ⟨y, hy⟩ := hL.mul_inv_cancel hi
  obtain ⟨ψ, h', -⟩ := (hcov i _ (AlgHom.id k _) T (TwoChartTorsor.Hom.id T)).1
    (IsUnit.of_mul_eq_one _ hy)
  obtain ⟨e⟩ := hM i
  exact ⟨u ≫ (M i).map MT h' ≫ e⟩

end LanglandsSpectral
