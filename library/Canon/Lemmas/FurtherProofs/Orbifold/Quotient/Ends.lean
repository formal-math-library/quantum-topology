/-
Ends of the manifold over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism

/-!
# Ends of the manifold over an orbifold

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.onCover`: the manifold over a slice.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsBelow W W'`: the ends `W` of the orbifold lie
  below the ends `W'` of the manifold.
-/

open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- The manifold over a slice, without a perturbation. -/
def SliceDatum.onCover (N : SliceDatum J) [CompactSpace (Cover J N.Slice)] :
    InstantonKnot.SliceDatum J where
  Slice := Cover J N.Slice
  frame := N.frame.cover
  bundle := N.bundle.onCover
  term := 0

instance {ι κ : Type*} (N : SliceDatum J) [CompactSpace (Cover J N.Slice)] (k : ι ⊕ κ) :
    CompactSpace (Cover J (Sum.elim (fun _ : ι => N) (fun _ : κ => N) k).Slice) := by
  rcases k with _ | _ <;> exact ‹CompactSpace (Cover J N.Slice)›

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} [∀ k, CompactSpace (Cover J (N k).Slice)]

/-- The ends `W'` of the manifold over the orbifold are mapped to the ends `W`. -/
structure QuaternionBundle.Ends.IsBelow (W : F.Ends N ε)
    (W' : F.onCover.Ends (fun k => (N k).onCover) ε) : Prop where
  time_proj (y : Cover I M) : W.time (proj y) = W'.time y
  proj_map (k : κ) {p : ℝ × Cover J (N k).Slice} : 0 < ε k * p.1 →
    proj ((W'.endAt k).map p) = (W.endAt k).map (p.1, proj p.2)

end FurtherProofs.Orbifold
