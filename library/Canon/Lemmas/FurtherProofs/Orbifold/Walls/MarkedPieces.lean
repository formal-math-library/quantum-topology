/-
The parts of a marked four-orbifold between walls are marked.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MarkedPart
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PieceEquivalence

/-!
# Marked parts between walls

The part of a four-orbifold between walls has the same bundle, with another metric.  So the marking
of the four-orbifold is one of the part.

## Main result

* `FurtherProofs.Orbifold.IsPiece.isMarked`
-/

open scoped Quaternion
open Set TopologicalSpace

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {r : ℝ}
  {w : ∀ k, Wall F (N k) r} {O : Opens M} {T₁ : MetricFrame I O 4} {F₁ : QuaternionBundle T₁}
  {W : F₁.Ends N ε}

/-- **The parts between walls of a marked orbifold are marked.** -/
theorem IsPiece.isMarked (h : IsPiece w W) (hr : 0 ≤ r) {m : Set M} {ι : Type*} {A : ι → Set M}
    {p : ι → M → ℍ[ℝ]} (hF : F.IsMarked m A p) :
    F₁.IsMarked ((↑) ⁻¹' m) (fun i => (↑) ⁻¹' A i) fun i x => p i x := by
  rcases isEmpty_or_nonempty O with hO | hO
  · exact ⟨⟨fun i => (hF.isUnitLift.isOpen i).preimage continuous_subtype_val,
      ext fun x => isEmptyElim x, fun i => ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩,
      fun i k x => isEmptyElim x⟩, fun {x} => isEmptyElim x, fun {x} => isEmptyElim x⟩
  · obtain ⟨j, hj, hv, hA⟩ := MetricBundle.exists_agreesAlong_of_agreesAt isOpen_univ
      Subtype.val_injective.injOn fun x _ => h.agreesAt_coe hr x
    exact funext hv ▸ hF.comp_of_agreesAlong hj hA

end FurtherProofs.Orbifold
