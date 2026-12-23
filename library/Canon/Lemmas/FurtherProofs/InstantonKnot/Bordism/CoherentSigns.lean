/-
Coherent orientations in normal form over the cylinder of an end.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.NormalSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.LabelParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.SliceParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CoherentCylinder

/-!
# Coherent orientations over the cylinder of an end

The linearised equations over the cylinder of an end have coherent orientations.  They are given by
signs in normal form, which also belong to limits that are complex linear for the vector field of
the data.

## Main result

* `FurtherProofs.InstantonKnot.FloerSlice.exists_isNormal`: **coherent orientations in normal
  form** exist.
-/

open scoped Manifold
open Set MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

set_option maxSynthPendingDepth 3

/-- Orientations at equal limits are equal. -/
private theorem SliceDatum.sign_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J} (o : N.Signs)
    {x y : ∀ k : Fin 1 ⊕ Fin 1, (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass} (h : x = y)
    {A : ℝ × N.Slice → FormSpace} (hx : A ∈ N.cylinder.withLimits x)
    (hy : A ∈ N.cylinder.withLimits y) {p q : ℕ}
    (S : N.bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q → ℝ)) :
    (o x).sign ⟨((), A), hx⟩ S = (o y).sign ⟨((), A), hy⟩ S := by
  subst h
  rfl

/-- **Coherent orientations in normal form** exist over the cylinder of an end. -/
theorem FloerSlice.exists_isNormal (N : FloerSlice) :
    ∃ σ o, N.IsNormal o σ ∧ SliceDatum.IsCoherent N.degree o := by
  obtain ⟨d, h1, h2, h3⟩ :=
    SliceDatum.exists_labelDegree N.isRegular N.unitForm N.hasParity_limitLines
  obtain ⟨σ, o, h4, h5, h6⟩ := SliceDatum.exists_isCoherent N.isRegular h3 h2 h1
  refine ⟨σ, o, ⟨h4.isNormalLine (by norm_num), fun s t => ?_, fun B B' A hA hB p q S hS i => ?_⟩,
    h6⟩
  · exact (congrArg (fun D => Orients (hull D) (σ s t)) SliceDatum.lines_neg).mpr (h4.orients t s)
  · refine (SliceDatum.sign_congr o (funext (Sum.rec (fun _ => rfl) fun _ => rfl)) hA
      (N.datum.cylinder.near_subset _ hB) S).trans ?_
    exact (h5 fun | .inl _ => B | .inr _ => B').sign_eq
      (y := ⟨⟨((), A), trivial, hB⟩, (N.datum.family Unit).isField_of_isInvertible hS i⟩) hS i

end FurtherProofs.InstantonKnot
