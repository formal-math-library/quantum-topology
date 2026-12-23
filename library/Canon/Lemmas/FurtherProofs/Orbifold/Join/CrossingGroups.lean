/-
The local groups of orbifolds which are cut open and glued crosswise.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Given
import Canon.Lemmas.FurtherProofs.Orbifold.NearlyDouble
import Canon.Lemmas.FurtherProofs.Orbifold.Union.LocalGroups

/-!
# Local groups of crossings

An orbifold whose local groups have order at most two off finitely many points is cut open and glued
again crosswise.  Then the new orbifold has this property, too.

## Main result

* `FurtherProofs.Orbifold.Join.IsFrameCrossing.isNearlyDouble`
-/

open Set

noncomputable section

namespace FurtherProofs.Orbifold.Join

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Y Y' : Type*} [TopologicalSpace Y] [OrbifoldSpace I Y] [TopologicalSpace Y'] [OrbifoldSpace I Y']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [OrbifoldSpace I' S] {n : ℕ} {TS : MetricFrame I' S n}
  {T : MetricFrame I Y (n + 1)} {T' : MetricFrame I Y' (n + 1)}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'}
  {Ψ : Y ≃ Y'}

/-- **The local groups** have order at most two off finitely many points if this is so for the given
orbifold. -/
theorem IsFrameCrossing.isNearlyDouble [IsNearlyDouble I Y] (h : IsFrameCrossing TS T T' u v Ψ) :
    IsNearlyDouble I Y' := by
  have key (z : Y') : ∃ (y : Y) (j : OpenPartialHomeomorph Y Y'), Ψ y = z ∧ y ∈ j.source ∧
      j y = z ∧ T.IsPositive T' j := by
    obtain ⟨y, rfl⟩ := Ψ.surjective z
    by_cases hy : ∀ b s, u b (0, s) ≠ y
    · obtain ⟨j, hj, h1, h2⟩ := h.exists_isPositive y hy
      exact ⟨y, j, rfl, hj, h1.eq_of_nhds, h2⟩
    · push Not at hy
      obtain ⟨b, s, rfl⟩ := hy
      exact ⟨_, (u b).symm.trans (v b), rfl, ⟨(u b).map_source (h.isPair.mem_source _ _),
        h.isPair'.mem_source _ _⟩, (congrArg (v b) ((u b).left_inv (h.isPair.mem_source _ _))).trans
          (h.apply_of_nonpos b 0 s le_rfl).symm, (h.isPositive b).symm.trans (h.isPositive' b)⟩
  obtain ⟨P, hP, h1⟩ := IsNearlyDouble.exists_finite (I := I) (X := Y)
  refine ⟨?_, fun z => ?_, Ψ '' P, hP.image Ψ, fun z hz => ?_⟩
  · rintro z ⟨V, hV, hi⟩
    obtain ⟨y, j, -, hy, hj, h2⟩ := key (proj z)
    exact h2.mem_regular IsNearlyDouble.isSharp (hj ▸ j.map_source hy) hV hi
  · obtain ⟨y, j, -, hy, hj, h2⟩ := key (proj z)
    exact h2.hasOrderAt IsNearlyDouble.hasOrder (hj ▸ j.map_source hy)
  · obtain ⟨y, j, hyz, hy, hj, h2⟩ := key (proj z)
    obtain ⟨e, he, -⟩ := h2 y hy
    have h3 : IsDoubleAt I (lift y : Cover I Y) :=
      h1 _ fun h3 => hz ⟨y, by rwa [proj_lift] at h3, hyz⟩
    exact hasOrderAt_two_iff.1 ((he.hasOrderAt (hasOrderAt_two_iff.2 h3)).of_proj_eq
      ((proj_lift _).trans hj))

end FurtherProofs.Orbifold.Join
