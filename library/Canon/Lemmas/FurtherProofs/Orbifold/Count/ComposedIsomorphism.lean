/-
Inverses and composites of isomorphisms of families of equations over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Isomorphism

/-!
# Inverses and composites of isomorphisms of problems over orbifolds

## Main definitions

* `FurtherProofs.Orbifold.Problem.Isomorphism.symm`: inverses.
* `FurtherProofs.Orbifold.Problem.Isomorphism.trans`: composites.
-/

open scoped Manifold ContDiff
open MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.Problem.Isomorphism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [OrbifoldSpace I' M'] [MeasurableSpace M'] [BorelSpace M'] {T' : MetricFrame I' M' 4}
  {V' D' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup D']
  [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D'] {𝒯' : Theory T' V' D'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M'']
  [OrbifoldSpace I'' M''] [MeasurableSpace M''] [BorelSpace M''] {T'' : MetricFrame I'' M'' 4}
  {V'' D'' : Type*} [NormedAddCommGroup V''] [NormedSpace ℝ V''] [NormedAddCommGroup D'']
  [InnerProductSpace ℝ D''] [FiniteDimensional ℝ D''] {𝒯'' : Theory T'' V'' D''} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : Problem 𝒯 Λ Φ} {P' : Problem 𝒯' Λ Φ} {P'' : Problem 𝒯'' Λ Φ}

/-- **The inverse** of an isomorphism. -/
def symm (e : P.Isomorphism P') : P'.Isomorphism P where
  field := e.field.symm
  jets := e.jets.symm
  values l := (e.values l).symm
  isField_iff A := by rw [← e.isField_iff, e.field.apply_symm_apply]
  isGaugeEquivalent_iff {A B} hA hB := by
    obtain ⟨A, rfl⟩ := e.field.surjective A
    obtain ⟨B, rfl⟩ := e.field.surjective B
    rw [e.field.symm_apply_apply, e.field.symm_apply_apply]
    exact (e.isGaugeEquivalent_iff ((e.isField_iff A).1 hA) ((e.isField_iff B).1 hB)).symm
  isSolution_iff l A := by rw [← e.isSolution_iff, e.field.apply_symm_apply]
  isLinearization_iff {l A L} hA := by
    obtain ⟨A, rfl⟩ := e.field.surjective A
    obtain ⟨L, rfl⟩ := (e.operators l).surjective L
    have h1 : ((ContinuousLinearEquiv.refl ℝ Λ).prodCongr e.jets.symm).arrowCongr
        ((e.values l).symm.prodCongr (.refl ℝ Φ)) (e.operators l L) = L := by
      ext x <;> simp [operators]
    rw [e.field.symm_apply_apply, h1]
    exact (e.isLinearization_iff ((e.isSolution_iff l A).1 hA)).symm

/-- **Composites** of isomorphisms. -/
def trans (e : P.Isomorphism P') (e' : P'.Isomorphism P'') : P.Isomorphism P'' where
  field := e.field.trans e'.field
  jets := e.jets.trans e'.jets
  values l := (e.values l).trans (e'.values l)
  isField_iff A := (e'.isField_iff _).trans (e.isField_iff A)
  isGaugeEquivalent_iff hA hB := (e'.isGaugeEquivalent_iff ((e.isField_iff _).2 hA)
    ((e.isField_iff _).2 hB)).trans (e.isGaugeEquivalent_iff hA hB)
  isSolution_iff l A := (e'.isSolution_iff l _).trans (e.isSolution_iff l A)
  isLinearization_iff {l A L} hA := by
    have h1 : ((ContinuousLinearEquiv.refl ℝ Λ).prodCongr (e.jets.trans e'.jets)).arrowCongr
        (((e.values l).trans (e'.values l)).prodCongr (.refl ℝ Φ)) L =
          e'.operators l (e.operators l L) := by
      ext x <;> simp [operators]
    rw [h1]
    exact (e'.isLinearization_iff ((e.isSolution_iff _ _).2 hA)).trans (e.isLinearization_iff hA)

end FurtherProofs.Orbifold.Problem.Isomorphism
