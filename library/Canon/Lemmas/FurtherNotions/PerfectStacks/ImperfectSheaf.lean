import Canon.Lemmas.DerivedGeometry.PerfectExamples.PointSheaf
import Canon.Lemmas.FurtherTheory.InfinityCat.InfiniteCopower
import Canon.Lemmas.FurtherNotions.PerfectStacks.AffinePerfect
import Canon.Lemmas.FurtherNotions.PerfectStacks.UnionNotCompact

/-!
# A sheaf on the point that is not dualisable

Over a nonzero algebra the free module on countably many generators is compact for the first
uncountable cardinal and not dualisable.  Over a nonzero ground ring it gives such a sheaf on the
point.

## Main results

* `FurtherNotions.PerfectModules.exists_not_isDualisable`: modules.
* `FurtherNotions.exists_not_isDualisable_point`: sheaves on the point.
-/

universe u

open CategoryTheory Opposite SSet InfinityCat Limits Simplicial DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.DGModule

namespace FurtherNotions

variable {k : Type u} [CommRing k] [Algebra ℚ k]

open PerfectModules in
/-- Over a nonzero algebra some module is compact for the first uncountable cardinal and not
dualisable. -/
theorem PerfectModules.exists_not_isDualisable (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    [Nontrivial R.1.zeroHomology] : ∃ x : (moduleCategory R) _⦋0⦌,
      SSet.IsCardinalCompact.{u} (Cardinal.aleph 1) x ∧
        ¬ IsDualisable (modProj (algebraVertex R)) x := by
  have := locallySmall_moduleCategory R
  obtain ⟨x, hx, h⟩ := FurtherTheory.exists_copower_not_isCardinalCompact
    (isStableCategory_moduleCategory R) (isCocomplete_moduleCategory R) (factorsFiniteSums_unit R)
    (fun _ hX => isZero_of_forall_isShift_unit R hX) fun h => homId_unit_ne_zero
      (homMk_chainMapEdge_eq_iff.1 (h.eq_of_src (moduleClass (R := R) (𝟙 _)) (moduleClass 0)))
  exact ⟨x, hx, fun hd => h (((compactlyGenerated_modTensorCategory R).2 x).2 hd)⟩

/-- On a prestack with an initial point over a nonzero algebra some sheaf is compact for the first
uncountable cardinal and not dualisable. -/
theorem exists_not_isDualisable_of_isStronglyInitial {Y : Prestack k}
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} [Nontrivial R.1.zeroHomology]
    (hR : (dgPoints.algebra Y).app _ y = algebraVertex R) :
    ∃ x : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} (Cardinal.aleph 1) x ∧ ¬ IsDualisable (qcohProj Y) x := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨hv, z, hz, hz'⟩ : ∃ _ : IsSymmetricMonoidal (modProj ((dgPoints.algebra Y).app _ y)),
      ∃ z : (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1}) _⦋0⦌,
        SSet.IsCardinalCompact.{u} (Cardinal.aleph 1) z ∧
          ¬ IsDualisable (modProj ((dgPoints.algebra Y).app _ y)) z := by
    rw [hR]
    exact ⟨isSymmetricMonoidal_modProj R, PerfectModules.exists_not_isDualisable R⟩
  obtain ⟨x, hx, hd⟩ := DerivedGeometry.FurtherTheory.exists_counterpart_of_isEquivalence
    (C := ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩) (D := ⟨_, modProj _, hv⟩)
    (isEquivalence_evaluation_of_isStronglyInitial hq.1 Y hy)
    (isSymMonFunctor_evaluation hq Y y).1 z
  exact ⟨x, (hx _).2 hz, fun h => hz' (hd.1 h)⟩

omit [Algebra ℚ k] in
/-- Over a nonzero ring the homology of the ground algebra in degree zero is nonzero. -/
theorem nontrivial_zeroHomology_groundSemifree [Nontrivial k] :
    Nontrivial (groundSemifree k).1.zeroHomology := by
  refine ⟨1, 0, fun h => ?_⟩
  obtain ⟨b, hb, hb'⟩ := Ideal.Quotient.eq_zero_iff_mem.1
    ((map_one (CommDGAlgCat.toZeroHomology (groundSemifree k).1)).trans h)
  rw [eq_zero_of_mem_groundDeg k (by norm_num) hb, map_zero] at hb'
  exact one_ne_zero (α := k) hb'.symm

/-- **Over a nonzero ring some sheaf on the point is not dualisable**, though it is compact for the
first uncountable cardinal. -/
theorem exists_not_isDualisable_point [Nontrivial k] :
    ∃ x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} (Cardinal.aleph 1) x ∧
        ¬ IsDualisable (qcohProj (point k)) x := by
  have := nontrivial_zeroHomology_groundSemifree (k := k)
  obtain ⟨y, hy, hR⟩ := exists_isStronglyInitial_point (k := k)
  exact exists_not_isDualisable_of_isStronglyInitial (Y := point k) hy hR

end FurtherNotions
