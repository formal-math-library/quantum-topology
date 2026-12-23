/-
Geometry of a scheme glued from quotients of charts by a group.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Finiteness
import Canon.Lemmas.FurtherProofs.BundleQuotient.AffineFamilies
import Canon.Lemmas.FurtherProofs.BundleQuotient.FreeOrbit
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Geometry of quotients

A scheme glued from quotients of charts by a group inherits properties of the charts.

## Main results

* `AlgebraicGeometry.QuotientCharts.Quotient.locallyOfFiniteType`,
  `AlgebraicGeometry.QuotientCharts.Quotient.compactSpace`: finiteness.
* `AlgebraicGeometry.QuotientCharts.Quotient.isIntegral`: it is integral if the charts are and meet.
* `AlgebraicGeometry.QuotientCharts.Quotient.isIntegrallyClosed`: it is normal if the charts are.
-/

noncomputable section

universe u v w

open CategoryTheory RightComodule

namespace AlgebraicGeometry.QuotientCharts.Quotient

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Y : Type w}
  [Category.{v} Y] {π : Y ⥤ Over (Spec (CommRingCat.of k))} {ι : Type u}
  {A : QuotientCharts H π ι} {μ : H →ₗ[k] k} (Q : A.Quotient)

/-- The quotient of a chart as an open part of the quotient. -/
def chartMap (i : ι) : Spec (.of (A.invariants i)) ⟶ Q.pt.left :=
  (Q.chart i).left

instance (i : ι) : IsOpenImmersion (Q.chartMap i) :=
  Q.isOpenImmersion i

/-- The structure map on the quotient of a chart. -/
@[reassoc (attr := simp)]
theorem chartMap_hom (i : ι) : Q.chartMap i ≫ Q.pt.hom =
    Spec.map (CommRingCat.ofHom (algebraMap k (A.invariants i))) :=
  Over.w (Q.chart i)

/-- The quotients of the charts as an open cover. -/
def cover : Q.pt.left.OpenCover :=
  Scheme.Cover.mkOfCovers ι (fun i ↦ Spec (.of (A.invariants i))) Q.chartMap Q.exists_mem_range

/-- Maps from the quotient are equal if they agree on the quotients of the charts. -/
theorem chart_hom_ext {Z : Scheme.{u}} {u v : Q.pt.left ⟶ Z}
    (h : ∀ i, Q.chartMap i ≫ u = Q.chartMap i ≫ v) : u = v :=
  Scheme.Cover.hom_ext Q.cover _ _ h

instance (i : Q.cover.I₀) : IsAffine (Q.cover.X i) :=
  inferInstanceAs (IsAffine (Spec _))

/-- The quotient is locally of finite type. -/
theorem locallyOfFiniteType [∀ i, Algebra.FiniteType k (A.B i)] (hμ : IsNormalizedIntegral μ) :
    LocallyOfFiniteType Q.pt.hom := by
  have h₁ (i : ι) : LocallyOfFiniteType (Q.chartMap i ≫ Q.pt.hom) := by
    rw [chartMap_hom, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr
      ((A.invariants i).fg_iff_finiteType.mp (fg_invariantSubalgebra (A.isAlgebraCoaction i) hμ))
  exact (HasRingHomProperty.iff_of_source_openCover (P := @LocallyOfFiniteType) Q.cover).mpr
    fun i ↦ (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp (h₁ i)

/-- The quotient of finitely many charts is quasi-compact. -/
theorem compactSpace [Finite ι] : CompactSpace Q.pt.left := by
  have : Finite Q.cover.I₀ := inferInstanceAs (Finite ι)
  exact Q.cover.compactSpace

/-- A space is irreducible if it is covered by irreducible open sets that meet one another. -/
theorem irreducibleSpace_of_iUnion {X ι : Type*} [TopologicalSpace X] [Nonempty ι] {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hirr : ∀ i, IsIrreducible (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hmeet : ∀ i j, (U i ∩ U j).Nonempty) : IrreducibleSpace X where
  toNonempty := (hirr (Classical.arbitrary ι)).1.to_type
  isPreirreducible_univ u v hu hv := by
    rintro ⟨x, -, hx⟩ ⟨y, -, hy⟩
    obtain ⟨i, hi⟩ := hcov x
    obtain ⟨j, hj⟩ := hcov y
    obtain ⟨z, -, hz⟩ := (hirr i).2 u (U j) hu (hU j) ⟨x, hi, hx⟩ (hmeet i j)
    obtain ⟨t, -, ht⟩ := (hirr j).2 u v hu hv ⟨z, hz.2, hz.1⟩ ⟨y, hj, hy⟩
    exact ⟨t, trivial, ht⟩

/-- The quotient is integral if the charts are and meet. -/
theorem isIntegral [Nonempty ι] [∀ i, IsDomain (A.B i)] (h : ∀ i j, A.ratio i j ≠ 0) :
    IsIntegral Q.pt.left := by
  have hint (i : ι) : IsIntegral (Spec (.of (A.invariants i))) :=
    (affine_isIntegral_iff _).mpr inferInstance
  have hred (i : ι) : IsReduced (Spec (.of (A.invariants i))) := inferInstance
  have (i : Q.cover.I₀) : IsReduced (Q.cover.X i) := hred i
  have : IsReduced Q.pt.left := .of_openCover _ Q.cover
  have : IrreducibleSpace Q.pt.left := irreducibleSpace_of_iUnion
    (U := fun i ↦ Set.range (Q.chartMap i)) (fun i ↦ (Q.chartMap i).isOpenEmbedding.isOpen_range)
    (fun i ↦ by
      rw [← Set.image_univ]
      exact IsIrreducible.image (IrreducibleSpace.isIrreducible_univ _) _
        (Q.chartMap i).continuous.continuousOn)
    Q.exists_mem_range fun i j ↦
      ⟨_, ⟨_, rfl⟩, (Q.mem_range_iff i j ⟨⊥, Ideal.isPrime_bot⟩).mpr (h i j)⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- The local rings of the spectrum of an integrally closed domain. -/
theorem isIntegrallyClosed_stalk_spec {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (x : Spec (.of R)) : IsIntegrallyClosed ((Spec (.of R)).presheaf.stalk x) := by
  let p : PrimeSpectrum R := x
  let _ : Algebra R ((Spec (.of R)).presheaf.stalk x) := StructureSheaf.stalkAlgebra R p
  have : IsLocalization.AtPrime ((Spec (.of R)).presheaf.stalk x) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R p
  exact isIntegrallyClosed_of_isLocalization _ _ p.asIdeal.primeCompl_le_nonZeroDivisors

/-- The quotient is normal if the charts are. -/
theorem isIntegrallyClosed [∀ i, IsDomain (A.B i)] [∀ i, IsIntegrallyClosed (A.B i)]
    (p : Q.pt.left) : IsIntegrallyClosed (Q.pt.left.presheaf.stalk p) := by
  obtain ⟨i, x, hx⟩ : ∃ i x, Q.chartMap i x = p := Q.exists_mem_range p
  subst hx
  have := (A.isAlgebraCoaction i).isIntegrallyClosed_invariants
  have := isIntegrallyClosed_stalk_spec x
  exact .of_equiv (asIso ((Q.chartMap i).stalkMap x)).commRingCatIsoToRingEquiv.symm

end AlgebraicGeometry.QuotientCharts.Quotient
