import Canon.Lemmas.LanglandsSpectral.HK.DiscStages
import Canon.Lemmas.LanglandsStatement.RankedRunDet
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Line

/-!
# The common lattices of two bundles identified off some points

For a connected reductive group in characteristic zero every common lattice of the adjoint sections
of two bundles on a disc, identified off some points, contains one whose quotients have one rank.
So the relative determinant is a line, and its elements are the compatible families at the stages of
one rank.

## Main results

* `LanglandsSpectral.exists_stage_le_lattice`
* `LanglandsSpectral.invertible_detLine`
* `LanglandsSpectral.exists_rankedFamily_eq`, `LanglandsSpectral.eq_of_rankedFamily_eq`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open LanglandsStatement LanglandsStatement.RelativeDet LanglandsStatement.ChainPoint LanglandsTheory

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    (A : ChainPoint.{u, w} X (hopfGroup k H))
  {L : Set (FactorisationOperation.Label A.operation)} {m m' : ChainNode A.operation}
  (h : ChainNode.AgreesOff m m' L)

include hH

/-- **Every common lattice contains a stage.** -/
theorem exists_stage_le_lattice (K : CommonLattice A.algebra (A.graphsUnionIdeal L)
    (A.agreeing h)) :
    ∃ s : RankedDet.Stage A.algebra (A.graphsSumIdeal L) (A.agreeing h), s.1.1 ≤ K.pairs := by
  obtain ⟨n, hn⟩ := K.2.2.1.2.2
  obtain ⟨e₀, he₀⟩ := exists_isStage_agreeing hH A h
  obtain ⟨hs, hf⟩ := he₀ (max e₀ n) (le_max_left _ _)
  refine ⟨⟨(_, _), hs⟩, fun p hp => ?_⟩
  have hp₁ : p.1 ∈ K.left := hn (Submodule.smul_mono_left
    ((Ideal.pow_right_mono (GraphUnion.graphsSumIdeal_le A L) _).trans
      (Ideal.pow_le_pow_right (le_max_right e₀ n))) (hf.le (Submodule.mem_map_of_mem hp)))
  obtain ⟨q, hq, hqp⟩ := hp₁
  obtain rfl : p = q := sub_eq_zero.1 ((eq_zero_of_mem_agreeing hH A h).1 _
    (sub_mem (hs.1 hp) (K.2.1 hq)) (sub_eq_zero.2 hqp.symm))
  exact hq

/-- Common lattices are directed downwards. -/
theorem exists_lattice_le_agreeing
    (K M : CommonLattice A.algebra (A.graphsUnionIdeal L) (A.agreeing h)) :
    ∃ T : CommonLattice A.algebra (A.graphsUnionIdeal L) (A.agreeing h),
      T.pairs ≤ K.pairs ∧ T.pairs ≤ M.pairs :=
  exists_lattice_le (GraphUnion.exists_graphsUnionIdeal_pow_le A L)
    (exists_stage_le_agreeing hH A h)
    (exists_stage_le_lattice hH A h) K M

theorem nonempty_stage_agreeing :
    Nonempty (RankedDet.Stage A.algebra (A.graphsSumIdeal L) (A.agreeing h)) := by
  obtain ⟨e₀, he₀⟩ := exists_isStage_agreeing hH A h
  exact ⟨⟨(_, _), (he₀ e₀ le_rfl).1⟩⟩

/-- **The relative determinant of two bundles is a line.** -/
theorem invertible_detLine : Module.Invertible A.algebra (A.detLine h) :=
  (nonempty_stage_agreeing hH A h).elim fun s =>
    invertible_relativeDetLine (eq_zero_of_mem_agreeing hH A h).1 (eq_zero_of_mem_agreeing hH A h).2
      (exists_lattice_le_agreeing hH A h)
        (ofStage (GraphUnion.exists_graphsUnionIdeal_pow_le A L) s)

/-- Every compatible family at the stages of one rank comes from the relative determinant. -/
theorem exists_rankedFamily_eq
    {ζ : RankedDet.Family A.algebra (A.graphsSumIdeal L) (A.agreeing h)}
    (hζ : RankedDet.IsCompatible ζ) : ∃ ω : A.detLine h, rankedFamily ω = ζ :=
  exists_ranked_eq (GraphUnion.exists_graphsUnionIdeal_pow_le A L)
    (eq_zero_of_mem_agreeing hH A h).1
    (eq_zero_of_mem_agreeing hH A h).2 (exists_stage_le_agreeing hH A h)
    (exists_stage_le_lattice hH A h) (nonempty_stage_agreeing hH A h) hζ

/-- An element of the relative determinant is determined at the stages of one rank. -/
theorem eq_of_rankedFamily_eq {ω ω' : A.detLine h} (e : rankedFamily ω =
    rankedFamily ω') : ω = ω' :=
  eq_of_ranked_eq (GraphUnion.exists_graphsUnionIdeal_pow_le A L) (eq_zero_of_mem_agreeing hH A h).1
    (eq_zero_of_mem_agreeing hH A h).2 (exists_stage_le_agreeing hH A h)
    (exists_stage_le_lattice hH A h) (nonempty_stage_agreeing hH A h) e

/-- An element of the relative determinant of a run is compatible at the stages of one rank. -/
theorem isCompatible_family {D : RootSet A.operation} (ω : A.RunDet D) :
    RankedDet.IsCompatible (RunDet.family ω) :=
  isCompatible_ranked (GraphUnion.exists_graphsUnionIdeal_pow_le A _)
    (eq_zero_of_mem_agreeing hH A _).1 (eq_zero_of_mem_agreeing hH A _).2 ω.2

end LanglandsSpectral
