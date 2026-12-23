import Canon.Lemmas.DerivedGeometry.DGModule.UnitMaps
import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.DerivedGeometry.SmoothDescent.StructureSheafDatum
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.IdempotentUnion
import Canon.Lemmas.LanglandsTheory.RankOne.PointValueUnit
import Canon.Lemmas.FurtherNotions.PerfectStacks.SheafMultiples

/-!
# A derived stack with affine diagonal whose structure sheaf is not compact

Where an increasing sequence of idempotents becomes one at every point of a prestack, every
quasi-coherent sheaf is the colimit of its multiples by them.  So the structure sheaf is not compact
when each idempotent vanishes at some point.  On an increasing union of open and closed parts of
`Spec k` this means that no part is the whole union.

## Main results

* `FurtherNotions.not_isCardinalCompact_structureSheaf_of_idempotents`: the general statement.
* `FurtherNotions.not_isCardinalCompact_structureSheaf_unionLocus`: the structure sheaf of the union.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.DGModule DerivedGeometry.FurtherTheory
  DerivedGeometry.Prestack
open scoped Cardinal

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Over a nonzero ring the identity of the free module of rank one is not homotopic to zero. -/
theorem homId_unit_ne_zero [Nontrivial R.1.zeroHomology] :
    homId (SemifreeModule.unit R.1.obj).toDGModule ≠ 0 := fun h => by
  obtain ⟨ψ, hψ⟩ := exists_homHomology_unit_equiv (SemifreeModule.unit R.1.obj).toDGModule 0
  have h₁ : freeZeroEquiv R.1 1 = 0 := by
    rw [freeZeroEquiv_one, ← map_zero ψ, ← h]
    exact Eq.trans (congrArg QuotientAddGroup.mk (Subtype.ext rfl))
      (hψ (homCycleOfHom (𝟙 _))).symm
  exact one_ne_zero ((LinearEquiv.map_eq_zero_iff _).1 h₁)

variable [Algebra ℚ k]

/-- The homology in degree zero of the resolution of an algebra is the algebra. -/
def resolvedZeroEquiv (A : CommAlgCat.{u} k) : (resolvedObj k A).1.zeroHomology ≃ₐ[k] A :=
  (AlgEquiv.ofBijective _ (bijective_zeroHomologyMap_resolutionProj A)).trans
    (CommDGAlgCat.zeroHomologyOfAlgebraEquiv k A)

variable {e : ℕ → k} (he : ∀ i j, i < j → e j * e i = e i)

include he in
/-- **The structure sheaf is not compact** when the `e i` become one at every point, but each of
them vanishes at some point. -/
theorem not_isCardinalCompact_structureSheaf_of_idempotents {Y : Prestack k}
    (h₁ : ∀ v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, ∃ n, ∀ i, n ≤ i →
      algebraMap k (algebraOf ((dgPoints.algebra Y).app _ v)).1.zeroHomology (e i) = 1)
    (h₀ : ∀ i, ∃ (A : CommAlgCat.{u} k) (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌), Nontrivial A ∧
      algebraMap k A (e i) = 0 ∧ (dgPoints.algebra Y).app _ v = algebraVertex (resolvedObj k A)) :
    ¬ SSet.IsCardinalCompact.{u} ℵ₀ (structureSheaf Y) := by
  intro hO
  have := LanglandsTheory.RankOne.quasicategory_sheaves Y
  obtain ⟨a, g, ℓ, hℓ, hgl⟩ := IsColimitCocone.exists_factor_of_isCardinalCompact hO
    small_nerve_steps isCardinalFiltered_nerve_steps ⟨nerveEquiv.symm ⟨0⟩⟩
    (isColimitCocone_sheafCocone _ he h₁) (Edge.id _)
  obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨A, v, hA, hi, hv⟩ := h₀ i.down
  let φ := resolvedZeroEquiv A
  have hR : Nontrivial (resolvedObj k A).1.zeroHomology := φ.toEquiv.nontrivial
  exact homId_unit_ne_zero (homId_eq_zero_of_factor hv
    ((sheafScaling _).ι₀_multiplesCocone _ he i)
    (LanglandsTheory.RankOne.pointValue_app_structureSheaf hv)
    (φ.injective ((φ.commutes _).trans (hi.trans (map_zero φ).symm))) g ℓ
    (hℓ.trans (leg_sheafCocone he i)) hgl)

variable {P : CommAlgCat.{u} k → Prop} {hP : ∀ ⦃A B : CommAlgCat.{u} k⦄, (A ⟶ B) → P A → P B}

/-- The homology in degree zero of the algebra of a dg point of a locus has its property. -/
theorem property_zeroHomology (v : (dgPoints (algebraLocus P hP) : SSet.{u + 1}) _⦋0⦌) :
    P (.of k (algebraOf ((dgPoints.algebra _).app _ v)).1.zeroHomology) :=
  hP (CommAlgCat.ofHom (dgPoints.piZeroEquiv v).symm.toAlgHom)
    ((vertex_mem_fullSubcomplex_iff _).1 v.1.1.2)

/-- A semifree algebra whose homology in degree zero has the property gives a dg point. -/
theorem exists_dgPoint_algebraLocus (h : P (.of k R.1.zeroHomology)) :
    ∃ v : (dgPoints (algebraLocus P hP) : SSet.{u + 1}) _⦋0⦌,
      (dgPoints.algebra _).app _ v = algebraVertex R :=
  ⟨⟨(⟨(toAnimated k).app _ (algebraVertex R), (vertex_mem_fullSubcomplex_iff _).2
    (hP (CommAlgCat.ofHom (zeroHomologyEquiv (algebraVertex R) (0 : Fin 1)).toAlgHom) h)⟩,
      algebraVertex R), rfl⟩, rfl⟩

include he in
/-- **The structure sheaf of the union is not compact** when no part is the whole of it: each
`e i` vanishes in some nonzero algebra in which a later one is one. -/
theorem not_isCardinalCompact_structureSheaf_unionLocus
    (hsep : ∀ i, ∃ A : CommAlgCat.{u} k, Nontrivial A ∧ algebraMap k A (e i) = 0 ∧
      ∃ N, algebraMap k A (e N) = 1) :
    ¬ SSet.IsCardinalCompact.{u} ℵ₀ (structureSheaf (unionLocus e)) := by
  refine not_isCardinalCompact_structureSheaf_of_idempotents he
    (fun v => (property_zeroHomology v).imp fun _ hn _ hi => algebraMap_eq_one_of_le he hi hn)
    fun i => ?_
  obtain ⟨A, hA, hi, N, hN⟩ := hsep i
  let φ := resolvedZeroEquiv A
  obtain ⟨v, hv⟩ := exists_dgPoint_algebraLocus (R := resolvedObj k A)
    (hP := exists_algebraMap_eq_one_of_hom e)
    ⟨N, φ.injective ((φ.commutes _).trans (hN.trans (map_one φ).symm))⟩
  exact ⟨A, v, hA, hi, hv⟩

end FurtherNotions

end
