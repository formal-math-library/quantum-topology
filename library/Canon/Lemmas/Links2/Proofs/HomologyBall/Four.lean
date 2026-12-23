/-
Integral homology four-balls of the proofs and of the library.
-/
import Canon.Lemmas.SingularHomology.HomologyOfPoint
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Other.Proofs.Knot.Concordance.HomologyBall
import Canon.TopManifold.HomologyBall

/-!
# Integral homology four-balls of the proofs and the official ones

`Canon.IsIntegralHomologyFourBall X` asks for a compact connected space with half-space charts whose
integral homology vanishes in positive degrees.  The official `TopManifold.IsIntegralHomologyBall`,
in dimension four, asks for a compact manifold with the integral homology of a point, for an atlas
that is part of the data.  The first is the second for some atlas, and then for every atlas: a
connected manifold is path-connected, so its zeroth homology is free of rank one.

## Main statements

* `Published2.Links.HomologyBall.isIntegralHomologyFourBall_iff`: for every atlas of half-space
  charts.
* `Published2.Links.HomologyBall.isIntegralHomologyFourBall_iff_exists`: for a space without a
  chosen atlas.
-/

open AlgebraicTopology

namespace Published2.Links.HomologyBall

variable {X : Type} [TopologicalSpace X]

/-- The homology groups of the proofs, with coefficients in the group of integers, are the official
ones. -/
noncomputable def singularHomologyEquiv (k : ℕ) (X : Type) [TopologicalSpace X] :
    Canon.singularHomology k X ≃ₗ[ℤ] singularHomology ℤ k X :=
  singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of ℤ ℤ)
    (B := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv.symm k X

/-- A path-connected space whose integral homology vanishes in positive degrees has the homology of
a point, and conversely. -/
theorem hasHomologyOfPoint_iff : HasHomologyOfPoint ℤ X ↔
    PathConnectedSpace X ∧ ∀ k : ℕ, 0 < k → Subsingleton (Canon.singularHomology k X) := by
  let A := ModuleCat.of ℤ (ULift.{0} ℤ)
  constructor
  · intro h
    obtain ⟨e⟩ := nonempty_zerothHomotopy_equiv_of_singularHomologyZero (A := A) (B := A)
      ULift.moduleEquiv ULift.moduleEquiv (h 0).some
    have hu := pathConnectedSpace_iff_zerothHomotopy.1 (inferInstance : PathConnectedSpace Unit)
    refine ⟨pathConnectedSpace_iff_zerothHomotopy.2 ⟨hu.1.map e.symm, e.subsingleton⟩,
      fun k hk => ?_⟩
    have : Subsingleton (singularHomology ℤ k Unit) :=
      subsingleton_singularHomology_of_contractibleSpace A hk.ne' Unit
    exact ((singularHomologyEquiv k X).trans (h k).some).toEquiv.subsingleton
  · rintro ⟨_, h⟩ k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨(singularHomologyZeroLinearEquivOfPathConnected A X).trans
        (singularHomologyZeroLinearEquivOfPathConnected A Unit).symm⟩
    · have := h k hk
      have : Subsingleton (singularHomology ℤ k X) :=
        (singularHomologyEquiv k X).symm.toEquiv.subsingleton
      have : Subsingleton (singularHomology ℤ k Unit) :=
        subsingleton_singularHomology_of_contractibleSpace A hk.ne' Unit
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- For a space with an atlas of charts in the closed half-space of dimension four, the integral
homology four-balls of the proofs are the official ones. -/
theorem isIntegralHomologyFourBall_iff [ChartedSpace (EuclideanHalfSpace 4) X] :
    Canon.IsIntegralHomologyFourBall X ↔ TopManifold.IsIntegralHomologyBall 4 X := by
  constructor
  · rintro ⟨⟨_, _, _⟩, _, _, h⟩
    exact ⟨‹_›, ‹_›, ‹_›, hasHomologyOfPoint_iff.2
      ⟨TopManifold.IsTopologicalManifold.of_chartedSpace.pathConnectedSpace (n := 4), h⟩⟩
  · rintro ⟨_, _, _, h⟩
    obtain ⟨_, h⟩ := hasHomologyOfPoint_iff.1 h
    exact ⟨⟨‹_›, ‹_›, fun x => ⟨chartAt _ x, mem_chart_source _ x⟩⟩, ‹_›, inferInstance, h⟩

/-- A space is an integral homology four-ball in the sense of the proofs exactly when it has an
atlas of charts in the closed half-space with which it is an official one. -/
theorem isIntegralHomologyFourBall_iff_exists :
    Canon.IsIntegralHomologyFourBall X ↔
      ∃ _ : ChartedSpace (EuclideanHalfSpace 4) X, TopManifold.IsIntegralHomologyBall 4 X := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => isIntegralHomologyFourBall_iff.2 h⟩
  choose e he using h.isManifold.exists_chart
  let _ : ChartedSpace (EuclideanHalfSpace 4) X :=
    { atlas := Set.range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := Set.mem_range_self }
  exact ⟨_, isIntegralHomologyFourBall_iff.1 h⟩

end Published2.Links.HomologyBall
