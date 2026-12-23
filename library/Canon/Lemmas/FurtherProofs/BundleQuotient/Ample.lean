/-
The ample line bundle on the quotient of a stack by charts modulo a group.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.RatioBundle
import Canon.Lemmas.FurtherProofs.BundleQuotient.Sections
import Canon.Lemmas.FurtherProofs.BundleQuotient.Separated
import Canon.Lemmas.StatementNotions.AmpleLineBundle.Basic

/-!
# The ample line bundle on the quotient

Let a stack be covered by finitely many charts modulo an affine group with a normalised integral.
The ratios of the charts are invariant functions and change as the ratios of sections of a line
bundle do. So they are the ratios of sections of a line bundle on the quotient, and this line bundle
is ample, as the sections cut out the quotients of the charts.

## Main results

* `AlgebraicGeometry.QuotientCharts.Quotient.exists_isAmple`: the ample line bundle.
-/

noncomputable section

universe u v w

open CategoryTheory Limits RightComodule TopologicalSpace StatementNotions

namespace AlgebraicGeometry.QuotientCharts.Quotient

open Scheme.Modules hiding pullback

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Y : Type w}
  [Category.{v} Y] {π : Y ⥤ Over (Spec (CommRingCat.of k))} {ι : Type u}
  {A : QuotientCharts H π ι} {μ : H →ₗ[k] k} (Q : A.Quotient)

/-- **The ample line bundle** of the ratios: its sections `σ j` cut out the charts, and over the
chart `i` the section `σ j` is the ratio times `σ i`. -/
theorem exists_isAmple [π.IsFiberedInGroupoids] [Finite ι] (hA : A.IsAtlas)
    (hμ : IsNormalizedIntegral μ) :
    ∃ (N : Q.pt.left.Modules) (_ : N.IsQuasicoherent) (σ : ι → Γ(N, ⊤)), IsAmple N ∧
      (∀ i, (nonvanishingLocus N (σ i) : Set Q.pt.left) = Set.range (Q.chart i).left) ∧
      ∀ i j, Q.pull N (σ j) (A.obj i) = ratioFunction A i j • Q.pull N (σ i) (A.obj i) := by
  obtain ⟨N, σ, hN, h1, h2⟩ := exists_sections_of_cover Q.chartMap Q.exists_mem_range
    (ratioSection hA) (ratioSection_self hA) (Q.ratioSection_mul hA hμ)
  have h3 : ∀ j, (nonvanishingLocus N (σ j) : Set Q.pt.left) = Set.range (Q.chart j).left := by
    intro j
    ext x
    obtain ⟨i, s, rfl⟩ := Q.exists_mem_range x
    obtain ⟨s, rfl⟩ := (A.isAlgebraCoaction i).surjective_comap_invariants hμ s
    refine (h1 i j _).trans (Iff.trans ?_ (Q.mem_range_iff i j s).symm)
    rw [basicOpen_eq_of_affine]
    rfl
  have := Q.compactSpace
  have := hN.isQuasicoherent
  refine ⟨N, this, σ, isAmple_of_sections hN fun x ↦ ?_, h3, fun i j ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Q.exists_mem_range x
    refine ⟨σ i, (h3 i).ge hi, ?_⟩
    rw [show nonvanishingLocus N (σ i) = (Q.chartMap i).opensRange from Opens.ext (h3 i)]
    exact isAffineOpen_opensRange _
  · let φ := CommRingCat.ofHom (algebraMap (A.invariants i) (A.B i))
    have h4 := h2 i j (A.toBase i ≫ Spec.map φ) (Q.toPt (A.obj i))
      (congrArg (·.left) (Q.q_obj i)).symm
    have h5 (j : ι) : pullbackSectionHom (Q.toPt (A.obj i)) N le_top (σ j) =
        Q.pull N (σ j) (A.obj i) :=
      res_self _
    rw [h5, h5] at h4
    refine h4.trans (congrArg (· • _) (congrArg (A.toBase i).appTop ?_))
    exact congr($(Scheme.ΓSpecIso_inv_naturality φ)
      ⟨A.ratio i j, hA.ratio_mem_invariants i j⟩).symm

end AlgebraicGeometry.QuotientCharts.Quotient
