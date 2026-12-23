/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.CompactMatrixGroup
import Canon.Lemmas.FurtherProofs.BundleQuotient.AlgebraicBlocks
import Canon.Lemmas.FurtherProofs.BundleQuotient.Projective
import Canon.Lemmas.FurtherProofs.CompactFactors.BigCell
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.ModuliPoints
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.PointedCover
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Setting
import Canon.Lemmas.FurtherProofs.VerlindeGroup.LineBundle

/-!
# The moduli space of semistable bundles is projective

On a curve of genus at least two, the moduli space of semistable bundles under the complexification
of a compact simply connected group is homeomorphic to the space of classes of representations of
the surface group, which is compact.  So it is projective.

## Main results

* `UnitaryBundles.isProjectiveOverComplex_of_isModuliSpace`: **the moduli space is projective.**
-/

noncomputable section

open AlgebraicGeometry BundleQuotient CategoryTheory Limits ClassicalLanglands CharacterVariety
open LowDimensionalTopology.TwistedHodge Goldman HopfAlgebra FurtherProofs.CompactFactors StatementNotions
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace UnitaryBundles

/-- A compact group of matrices has a representation with determinant one that is irreducible in
blocks. -/
theorem exists_isIrreducible {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    {A : Type} [CommRing A] [HopfAlgebra ℂ A] [Algebra.FiniteType ℂ A] [IsDomain A]
    [LieAlgebra.IsKilling ℂ (PointDerivation ℂ A)] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}
    (hι : IsComplexification ι) {ρ : G →* Matrix.unitaryGroup (Fin n) ℂ} (hρ : Continuous ρ)
    (hinj : Function.Injective ρ) :
    ∃ (V : BlockRepresentation ℂ A) (σ : G →* Matrix.specialUnitaryGroup (Fin V.n) ℂ),
      V.IsIrreducible ∧ (∀ g i j, (σ g).1 i j = (ι g).ofConv (V.c i j)) ∧ Function.Injective σ := by
  obtain ⟨u, block, hblock, hind⟩ := exists_unitaryBlocks ρ
  let w : G →* Matrix.unitaryGroup (Fin n) ℂ := (MulAut.conj u).toMonoidHom.comp ρ
  obtain ⟨V, e, hV, hVind⟩ := exists_doubling hι (w := w) ((continuous_const.mul hρ).mul
    continuous_const) ((MulAut.conj u).injective.comp hinj) hblock hind
  refine ⟨V, ((double e : _ →* _).comp ((Matrix.unitaryGroup (Fin n) ℂ).subtype.comp w)).codRestrict
    _ fun g ↦ double_mem e (w g), V.isIrreducible_of_linearIndependent hVind, fun g i j ↦ ?_,
    fun g g' h ↦ (MulAut.conj u).injective.comp hinj (Subtype.ext ?_)⟩
  · have h := congrFun (congrFun (hV g) (e.symm i)) (e.symm j)
    simp only [Matrix.of_apply, Equiv.apply_symm_apply] at h
    exact h.symm
  · have h' := (Matrix.reindexAlgEquiv ℂ ℂ e).injective (congrArg Subtype.val h)
    exact (Matrix.fromBlocks_inj.1 h').1

/-- There is a projective moduli space of semistable bundles. -/
theorem exists_isProjectiveOverComplex (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G]
    [SimplyConnectedSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {A : Type}
    [CommRing A] [HopfAlgebra ℂ A] [Algebra.FiniteType ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}
    (hι : IsComplexification ι) (X : Over (Spec (CommRingCat.of ℂ))) [IsSmoothProjectiveCurve X.hom]
    {g : ℕ} (hg : 2 ≤ g) (hX : Surface.IsOfType (analyticPoints X) g 0 0) :
    ∃ M : Cocone (ObjectProperty.ι (Bun.IsSemistable (C := X) (H := A)) ⋙ Bun.toBase),
      IsModuliSpace M ∧ IsProjectiveOverComplex M.pt.hom := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := .of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)
  have : Algebra.FinitePresentation ℂ A := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨_, _, -⟩ := exists_cellDatum_of_isComplexification E hι
  have hred : IsReductive ℂ A := isReductive_of_isKilling
  rw [Bun.isSemistable_eq_hasSemistableAdjoint hred X]
  have : Algebra.Smooth ℂ A := hred.1
  obtain ⟨μ, hμ⟩ := hι.exists_isNormalizedIntegral
  obtain ⟨h, C, U, d, hh, hU, y, hy⟩ := exists_isPointed hg X hX
  obtain ⟨n, ρ, hρ, hinj, hρu⟩ := LieGroup.exists_injective_unitary_representation E G
  obtain ⟨V, σ, hirr, hσ, hσi⟩ := exists_isIrreducible hι (ρ := ρ.codRestrict _ hρu)
    (hρ.subtype_mk _) fun _ _ h ↦ hinj (congrArg Subtype.val h)
  obtain ⟨D, -, rfl, hD, -, -, -, hsharp, -⟩ := exists_setting_of_isIrreducible hirr hred hg hh hU
  have hline := exists_family_line_of_isComplexification E hι hy
  obtain ⟨T, hT⟩ := exists_isFlatAt U hg hh hι 1
  obtain ⟨_, _, h₀⟩ := hT.exists_isThetaFrame hg hh hU hι hD
  obtain ⟨L, _, _, γ, ν, J, _, l, 𝒜, Q, hγ, hν, _, _, h𝒜, hA, -, hcharts, hM, _, -⟩ :=
    D.exists_quotient hD hμ hline h₀
  have := Bun.isFiberedInGroupoids_hasSemistableAdjoint A X
  have (i : J) : Algebra.FiniteType ℂ (𝒜.B i) := by
    have := (hcharts i).1
    infer_instance
  let _ := Goldman.homTopology (RelatorGroup g) G
  let _ := homConjTopology (RelatorGroup g) G
  obtain ⟨Φ, -⟩ := exists_homeomorph_point (E := E) hg hh hU hsharp hred hι hσ hσi hirr hD hγ hν h𝒜
    hA Q hline
  have := compactSpace_hom (RelatorGroup g) G
  have : CompactSpace (HomConj (RelatorGroup g) G) := Quotient.compactSpace
  have : CompactSpace (analyticPoints Q.pt) := Φ.symm.compactSpace
  exact ⟨⟨Q.pt, Q.q⟩, hM, Q.isProjectiveOverComplex hA hν⟩

/-- **The moduli space of semistable bundles is projective**: on a curve of genus at least two,
every moduli space of semistable bundles under the complexification of a simply connected compact
group. -/
theorem isProjectiveOverComplex_of_isModuliSpace {n : Type} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] [SimplyConnectedSpace G] {A : Type}
    [CommRing A] [HopfAlgebra ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} (hι : IsComplexification ι)
    {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom] {g : ℕ} (hg : 2 ≤ g)
    (hX : Surface.IsOfType (analyticPoints X) g 0 0)
    {M : Cocone (ObjectProperty.ι (Bun.IsSemistable (C := X) (H := A)) ⋙ Bun.toBase)}
    (hM : IsModuliSpace M) : IsProjectiveOverComplex M.pt.hom := by
  have := FurtherProofs.VerlindeRow.finiteType_of_isComplexification hι
  obtain ⟨d, _, _⟩ := LieGroup.exists_lieGroup_of_injective
    (ι := (Matrix.unitaryGroup n ℂ).subtype.comp G.subtype)
    (continuous_subtype_val.comp continuous_subtype_val)
    (Subtype.val_injective.comp Subtype.val_injective)
  obtain ⟨M', hM', m, i, hi, h⟩ := exists_isProjectiveOverComplex (EuclideanSpace ℝ (Fin d)) hι X
    hg hX
  obtain ⟨c⟩ := hM.nonempty_isColimit
  obtain ⟨c'⟩ := hM'.nonempty_isColimit
  let e : M.pt ≅ M'.pt := c.coconePointUniqueUpToIso c'
  have : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
  exact ⟨m, e.hom.left ≫ i, inferInstance, by rw [Category.assoc, h, Over.w]⟩

end UnitaryBundles
