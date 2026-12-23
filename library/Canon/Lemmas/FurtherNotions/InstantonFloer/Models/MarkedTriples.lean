/-
Marked bifold connections are the triples of Kronheimer and Mrowka.
-/
import Canon.InstantonFloer.Webs.BifoldConnection.Witnesses.Determined
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Compatible

/-!
# Marked connections and triples

Kronheimer and Mrowka mark a bifold connection `(E, A)` by an isomorphism `σ` from a given `SO(3)`
bundle `P` over a region `U` to `E`.  Let `P` be the bundle of a submanifold `w`: it has a lift to
`SU(2)` off `w` with monodromy `-1` around `w`.  Then the triples `(E, A, σ)` are the marked
connections by `(U, w)`: they have the same isomorphisms and the same classes.

The dimension is at most three, or it is four and no part of `U \ S` but the empty one is compact
and open.

* `FurtherNotions.MarkedTriples.marked`: the marked connection of a triple.
* `FurtherNotions.MarkedTriples.exists_triple`: up to isomorphism there are no others.
* `FurtherNotions.MarkedTriples.isIso_iff`: the isomorphisms are the same.
* `FurtherNotions.MarkedTriples.exists_bijective`: a bijection of the classes.
-/

open scoped Manifold ContDiff
open Set Module InstantonWeb

noncomputable section

namespace FurtherNotions.MarkedTriples

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] {S : Set M}
  {A : BifoldAtlas n I M S} {P : BifoldBundle A} {U w : Set M} {L : SpinLift P (U \ (S ∪ w))}
  (h : L.IsMarking U w ∧ (finrank ℝ E < 4 ∨
    finrank ℝ E = 4 ∧ ∀ K ⊆ U \ S, IsCompact K → IsOpen K → K = ∅))

/-- The marked connection of the triple `(E, A, σ)`. -/
def marked (s : BundleMarking.Connection P U) : MarkedConnection A U w :=
  (BundleMarking.exists_markedConnection_surjective h.2 h.1).choose s

/-- It has the bundle and the connection of the triple. -/
theorem marked_bundle_and_form (s : BundleMarking.Connection P U) :
    (marked h s).bundle = s.bundle ∧ (marked h s).form = s.form :=
  (BundleMarking.exists_markedConnection_surjective h.2 h.1).choose_spec.1 s

/-- **Every marked connection is a triple** `(E, A, σ)`, up to an isomorphism over the identity. -/
theorem exists_triple (c : MarkedConnection A U w) : ∃ s, (marked h s).IsIso c 1 :=
  (BundleMarking.exists_markedConnection_surjective h.2 h.1).choose_spec.2.2 c

variable {s s' : BundleMarking.Connection P U} {τ : FrameZeroForm A}

/-- **The isomorphisms are those of the triples**: the `τ` that carry one connection to the other
and for which `σ'⁻¹ τ σ` lifts to determinant one. -/
theorem isIso_iff : MarkedConnection.IsIso (marked h s) (marked h s') τ ↔ s.IsIso s' τ :=
  (BundleMarking.exists_markedConnection_surjective h.2 h.1).choose_spec.2.1 s s' τ

include h in
/-- **A bijection of the classes** of the triples with those of the marked connections. -/
theorem exists_bijective :
    ∃ F : (Quot fun s s' : BundleMarking.Connection P U => ∃ τ, s.IsIso s' τ) →
      Quot fun c c' : MarkedConnection A U w => ∃ τ, c.IsIso c' τ, F.Bijective := by
  refine ⟨Quot.map (marked h) fun s s' ⟨τ, hτ⟩ => ⟨τ, (isIso_iff h).2 hτ⟩, ?_, ?_⟩
  · rintro ⟨s⟩ ⟨s'⟩ e
    obtain ⟨τ, hτ⟩ := (GaugeAnalysis.MarkedExamples.equivalence_isIso.quot_mk_eq_iff _ _).1 e
    exact Quot.sound ⟨τ, (isIso_iff h).1 hτ⟩
  · rintro ⟨c⟩
    obtain ⟨s, hs⟩ := exists_triple h c
    exact ⟨Quot.mk _ s, Quot.sound ⟨_, hs⟩⟩

end FurtherNotions.MarkedTriples
