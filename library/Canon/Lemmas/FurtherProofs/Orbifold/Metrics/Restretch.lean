/-
Identifications of bundles over orbifolds for other metrics.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.One
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Relative

/-!
# Identifications of bundles for other metrics

Bundles over orbifolds which are identified for one metric are identified for others too.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.restretch`
* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.restretch_of_mul_eq_one`: the metric is
  taken back.
-/

open Set

namespace FurtherProofs.Orbifold.MetricBundle.IsIdentification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L] {n : ℕ}
  {T : MetricFrame I M n} {T' : MetricFrame I' L n} {j : OpenPartialHomeomorph L M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {G G₀ : T.Stretch} {G' : T'.Stretch}

/-- Bundles which are identified for one metric are so for another one. -/
theorem restretch (h : F'.IsIdentification (F.stretch G₀) j)
    (hG : ∀ x ∈ j.source, G.toFun (j x) = G'.toFun x * G₀.toFun (j x)) :
    (F'.stretch G').IsIdentification (F.stretch G) j := by
  have h1 := (h.stretch (G := G₀.relative G) (G' := G') fun x hx => ?_).trans
    (F.isIdentification_relative G₀ G)
  · rwa [OpenPartialHomeomorph.trans_refl] at h1
  · show G.toFun (j x) * (G₀.toFun (j x))⁻¹ = _
    rw [hG x hx, Matrix.mul_nonsing_inv_cancel_right _ _ (G₀.det_pos _).ne'.isUnit]

theorem restretch_of_eq (h : F'.IsIdentification (F.stretch G₀) j)
    (hG : ∀ x ∈ j.source, G.toFun (j x) = G₀.toFun (j x)) :
    F'.IsIdentification (F.stretch G) j := by
  have h1 := (F'.isIdentification_stretch (G := 1) isOpen_univ fun _ _ => rfl).trans
    (h.restretch (G := G) fun x hx => (hG x hx).trans (one_mul _).symm)
  rwa [OpenPartialHomeomorph.ofSet_univ_eq_refl, OpenPartialHomeomorph.refl_trans] at h1

/-- The metric of the second bundle is taken back. -/
theorem restretch_of_mul_eq_one (h : F'.IsIdentification (F.stretch G₀) j)
    (hG : ∀ x ∈ j.source, G'.toFun x * G₀.toFun (j x) = 1) :
    (F'.stretch G').IsIdentification F j := by
  have h1 := (h.restretch (G := 1) (G' := G') fun x hx => (hG x hx).symm).trans
    (F.isIdentification_stretch (G := 1) isOpen_univ fun _ _ => rfl).symm
  rwa [OpenPartialHomeomorph.ofSet_univ_eq_refl, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.trans_refl] at h1

end FurtherProofs.Orbifold.MetricBundle.IsIdentification
