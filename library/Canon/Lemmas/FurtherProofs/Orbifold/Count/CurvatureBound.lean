/-
Bounds of the curvature on four-orbifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.CurvatureBound

/-!
# The curvature of orbifolds with ends is bounded

On the ends the bundle of forms is a product with a half line, so its curvature is bounded there by
that of a slice.  The rest of the orbifold is compact.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isCurvatureBound_forms`
-/

open scoped Manifold
open Set
open FurtherProofs.InstantonKnot (translate)

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- The curvature of the bundle of forms is bounded on orbifolds with ends. -/
theorem QuaternionBundle.Ends.exists_isCurvatureBound_forms (W : F.Ends N ε) :
    ∃ R, F.imaginaryForms.forms.IsCurvatureBound R := by
  obtain ⟨R, hR⟩ := F.imaginaryForms.forms.exists_norm_curvatureMap_le
    (W.isEndSystem.isCompact_le 0)
  have hG (k : κ) : (N k).bundle.cylinder.imaginaryForms.forms.IsIdentification
      F.imaginaryForms.forms (W.toEnd k).toEnd.map :=
    ((W.toEnd k).isIdentification.forms.restrict _ _).forms
  have hF (k : κ) (c : ℝ) : (N k).bundle.cylinder.imaginaryForms.forms.IsIdentification
      (N k).bundle.cylinder.imaginaryForms.forms (translate (N k).Slice c) :=
    (((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _).forms
  choose C hC using fun k => (N k).bundle.cylinder.imaginaryForms.forms.exists_norm_curvatureMap_le
    (isCompact_singleton.prod isCompact_univ : IsCompact (({0} : Set ℝ) ×ˢ univ))
  obtain ⟨C₀, hC₀⟩ := (finite_range C).bddAbove
  refine ⟨|max R C₀|, MetricBundle.isCurvatureBound_of_curvatureMap (abs_nonneg _) fun x i j => ?_⟩
  refine le_trans ?_ (le_abs_self _)
  obtain hx | hx := le_or_gt (W.time x) 0
  · exact (hR x hx i j).trans (le_max_left _ _)
  · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
    refine (congrArg norm (((hF k (-p.1)).curvatureMap_eq (mem_univ p) i j).symm.trans
      ((hG k).curvatureMap_eq hp i j))).ge.trans ?_
    exact (hC k _ ⟨mem_singleton_iff.2 (add_neg_cancel p.1), mem_univ _⟩ i j).trans
      ((hC₀ ⟨k, rfl⟩).trans (le_max_right _ _))

end FurtherProofs.Orbifold
