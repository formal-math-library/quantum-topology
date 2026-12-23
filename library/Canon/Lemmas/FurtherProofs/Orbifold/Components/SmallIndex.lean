/-
Instantons of small index over an orbifold with several parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Restrictions
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Fredholm
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Obstructions

/-!
# Instantons of small index over a disjoint union

Let a closed three-orbifold be the disjoint union of finitely many connected parts.  The index of an
instanton is the sum of the indices over the parts.  If over each part the instantons of small index
are regular, then none of these indices is negative, so the instantons of small index over the whole
orbifold are regular.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.AreRestrictions.isRegularWith_empty_of_smallInstantons`
-/

open scoped NNReal
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm.AreRestrictions

variable {κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [CompactSpace M] [SecondCountableTopology M] [T2Space M] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {N : κ → Type} [∀ k, TopologicalSpace (N k)] [∀ k, OrbifoldSpace I' (N k)]
  [∀ k, MeasurableSpace (N k)] [∀ k, BorelSpace (N k)] [∀ k, CompactSpace (N k)]
  [∀ k, SecondCountableTopology (N k)] [∀ k, T2Space (N k)] [∀ k, ConnectedSpace (N k)]
  [∀ k, IsNearlyDouble I' (N k)] {T : MetricFrame I M 3} {T' : ∀ k, MetricFrame I' (N k) 3}
  {F : QuaternionBundle T} {F' : ∀ k, QuaternionBundle (T' k)} {S' : ∀ k, SliceTerm (F' k)}
  {S : SliceTerm F} {j : ∀ k, OpenPartialHomeomorph (N k) M} {C : ℝ≥0} {C' : κ → ℝ≥0}
  {hC : F.cylinder.imaginaryForms.IsEmbedded C}
  {hC' : ∀ k, (F' k).cylinder.imaginaryForms.IsEmbedded (C' k)}

/-- **Instantons of small index** are regular if those over the parts are so. -/
theorem isRegularWith_empty_of_smallInstantons [Finite κ] (h : AreRestrictions S' S j)
    (hS' : ∀ k, (S' k).IsRegular) {m : ℤ}
    (hr : ∀ k, ∀ A ∈ (S' k).smallInstantons (hC' k) (max m 0), (S' k).IsRegularWith ∅ A)
    {A : ℝ × M → FormSpace} (hA : A ∈ S.smallInstantons hC m) : S.IsRegularWith ∅ A := by
  have := Fintype.ofFinite κ
  obtain ⟨hA, hb, hi⟩ := hA
  have hA' (k : κ) := h.isInstanton_comp (k := k) hA
  have hb' (k : κ) : ∃ K, ∀ x, ‖(A ∘ Prod.map id (j k)) x‖ ≤ K := hb.imp fun _ h _ => h _
  have hf (k : κ) := (hA' k).isFredholm_sliceDeriv (hS' k) (hb' k) (hC' k)
  rw [h.index_sliceDeriv hC hC' hA.isConnection hb (fun k => (hA' k).isConnection) hb' hf] at hi
  -- no index is negative
  have h0 (k : κ) :
      0 ≤ ((S' k).line.sliceDeriv (hA' k).isConnection (hb' k) (hC' k) 0).toLinearMap.index := by
    by_contra! h1
    have h2 := (hr k _ ⟨hA' k, hb' k, h1.le.trans (le_max_right _ _)⟩).surjective_sliceDeriv
      (hA' k).isConnection (hb' k) (hC' k) (hf k)
    rw [LinearMap.index_of_surjective h2] at h1
    exact h1.not_ge (Int.natCast_nonneg _)
  exact h.isRegularWith_empty hA.isConnection fun k => hr k _ ⟨hA' k, hb' k,
    (Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ k)).trans (hi.trans (le_max_left _ _))⟩

end FurtherProofs.Orbifold.SliceTerm.AreRestrictions
