/-
Signs on an orbifold bordism with one end on each side for either order of the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Comparison
import Canon.Lemmas.FurtherProofs.Orbifold.Count.ReindexedSystem

/-!
# The order of the two ends

A four-orbifold with one incoming and one outgoing end is a half of another one in two ways: the end
at the neck is listed first.  The signs of the linearised equations are the same for both orders.

## Main definitions

* `FurtherProofs.Orbifold.Bordism.outgoingFirst`,
  `FurtherProofs.Orbifold.Bordism.incomingFirst`: the signs for the two orders.
-/

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N N' : FloerSlice}
  {W : F.Ends (slice (fun _ : Unit => N) fun _ : Unit => N') (endSign Unit Unit)}
  {Q : Perturbation F} {r r' : Unit → ℕ} (σ : SignSystem W Q r r')

/-- The signs for the ends `V`, the outgoing one first. -/
def outgoingFirst {V : F.Ends (Sum.elim (fun _ : Unit => N'.datum) fun _ : Unit => N.datum)
    (Sum.elim (fun _ => 1) fun _ => -1)} (h : V.IsReindexed W (Equiv.sumComm Unit Unit)) :
    V.SignSystem Q (Sum.elim r' r) (Sum.rec (fun _ => N'.degree) fun _ => N.degree)
      (Sum.rec (fun _ => N'.signs) fun _ => N.signs) :=
  h.signSystem (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => .rfl) fun _ => .rfl)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) σ

/-- The signs for the ends `V`, the incoming one first. -/
def incomingFirst {V : F.Ends (Sum.elim (fun _ : Unit => N.datum) fun _ : Unit => N'.datum)
    (Sum.elim (fun _ => -1) fun _ => 1)} (h : V.IsReindexed W (Equiv.refl _)) :
    V.SignSystem Q (Sum.elim r r') (Sum.rec (fun _ => N.degree) fun _ => N'.degree)
      (Sum.rec (fun _ => N.signs) fun _ => N'.signs) :=
  h.signSystem (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => .rfl) fun _ => .rfl)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) σ

end FurtherProofs.Orbifold.Bordism
