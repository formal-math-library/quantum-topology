/-
The numbers of four-orbifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Indices
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.OfEnds

/-!
# Numbers of orbifolds with cylindrical ends

A four-orbifold with cylindrical ends is a bordism.  The numbers of this bordism give the index of
the linearised equation.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.hasIndices_of_toBordism`: the numbers.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isPart_toBordism`: the bordism as a part of the
  four-orbifold with another metric.
-/

open scoped Manifold Quaternion
open Set

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open Bordism SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮} {M : Type}
  [TopologicalSpace M] [T2Space M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T} {F₀ : QuaternionBundle T₀}
  {W : F.Ends (slice N N') (endSign ι κ)}
  {hM : HasIndexStep (indexStep 𝒮) (𝓘(ℝ, ℝ).prod (𝓡 3)) M} {hU}

/-- **The numbers of the bordism** are those of the four-orbifold. -/
theorem hasIndices_of_toBordism [MeasurableSpace M] [BorelSpace M] {c}
    (hc : (W.toBordism hM hU).HasIndices c) {P : Perturbation F}
    (hP : ∃ R, ∀ e, (W.toEnd e).IsSliceTermAfter P.toFun R) :
    W.HasIndices P fun z => c (fun i => z (.inl i)) fun k => z (.inr k) := by
  obtain rfl : ‹MeasurableSpace M› = borel M := BorelSpace.measurable_eq
  exact hc (W.toModel hM hU) hP

/-- **The bordism** is the whole four-orbifold, also with another metric and another connection. -/
theorem isPart_toBordism (h : F₀.AgreesAlong F.toMetricBundle (.refl M))
    {e : ∀ i, ℝ × (datum (N i)).Slice → M} {e' : ∀ k, ℝ × (datum (N' k)).Slice → M}
    (he : ∀ i p, p.1 < 0 → (W.endAt (.inl i)).map p = e i p)
    (he' : ∀ k p, 0 < p.1 → (W.endAt (.inr k)).map p = e' k p) :
    (W.toBordism hM hU).IsPart F₀ univ e e' (fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ _ => .refl ℝ ℍ[ℝ])
      (.refl M) fun _ => .refl ℝ ℍ[ℝ] where
  source_eq := rfl
  target_eq := rfl
  isPositive := h.symm.isPositive
  map_mul _ _ _ := rfl
  isCovered := h.symm.isCovered
  incoming i p hp := he i p (hp.trans (neg_lt_zero.2 one_pos))
  outgoing k p hp := he' k p (one_pos.trans hp)
  eqOn_incoming _ _ _ _ := rfl
  eqOn_outgoing _ _ _ _ := rfl

end FurtherProofs.Orbifold.QuaternionBundle.Ends
