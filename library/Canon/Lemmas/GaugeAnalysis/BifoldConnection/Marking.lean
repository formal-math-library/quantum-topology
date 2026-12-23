/-
Being a marking depends only on the isomorphism class of a lift.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible

/-!
# Markings and isomorphisms of lifts

A lift of a bifold bundle that is isomorphic, by the identity of the bundle, to a marking by
`(U, w)` is a marking by `(U, w)`, and a lift which extends across a point of `w` is none.  So the
monodromy `-1` around `w` is a property of the isomorphism class of the lift.

## Main results

* `GaugeAnalysis.BifoldConnection.isCompatible_mono`: restriction to a smaller set.
* `GaugeAnalysis.BifoldConnection.isMarking_of_isCompatible`: markings are closed under isomorphisms.
* `GaugeAnalysis.BifoldConnection.not_isMarking_of_extends`: a lift that extends across `w` is none.
-/

open Set InstantonWeb

noncomputable section

namespace GaugeAnalysis.BifoldConnection

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}
  {R R' T T' U w : Set M}

/-- An isomorphism of lifts over a set restricts to smaller sets. -/
theorem isCompatible_mono {L : SpinLift P R} {L' : SpinLift Q R'} {τ : FrameZeroForm A}
    (hT : T' ⊆ T) (h : L.IsCompatible L' T τ) : L.IsCompatible L' T' τ := by
  obtain ⟨u, h1, h2, h3⟩ := h
  exact ⟨u, fun p hp q hq x hx y hy e hm => h1 p hp q hq x hx y hy e (hT hm),
    fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e1 e2 e3 hm =>
      h2 p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e1 e2 e3 (hT hm),
    fun p hp q hq V ψ hl => (h3 p hp q hq V ψ hl).mono fun r hr => ⟨hr.1, hr.2.1, hT hr.2.2⟩⟩

/-- A lift isomorphic to a marking by `(U, w)`, over the identity of the bundle, is a marking by
`(U, w)`. -/
theorem isMarking_of_isCompatible {L : SpinLift P R} {L' : SpinLift P R'} (hR : R' = R)
    (h : L.IsCompatible L' R fun _ _ => 1) (hL : L.IsMarking U w) : L'.IsMarking U w := by
  obtain ⟨e, hm⟩ := hL
  refine ⟨hR.trans e, fun m hmw => ⟨(hm m hmw).1, fun N hN hmN hNU L₁ hc =>
    (hm m hmw).2 N hN hmN hNU L₁ ?_⟩⟩
  have hs : N \ w ⊆ R := by
    rw [e]
    exact fun p hp => ⟨(hNU hp.1).1, fun h' => h'.elim (hNU hp.1).2 hp.2⟩
  simpa using isCompatible_trans (isBundleIso_refl P) (hs.trans_eq hR.symm)
    (isCompatible_mono hs h) hc

/-- A lift which extends to a lift near a regular point of `w` is no marking by `(U, w)`. -/
theorem not_isMarking_of_extends {L : SpinLift P R} {N : Set M} {m : M} (hm : m ∈ (w ∩ U) \ S)
    (hN : IsOpen N) (hmN : m ∈ N) (hNU : N ⊆ U \ S) (L' : SpinLift P N)
    (h : L'.IsCompatible L (N \ w) fun _ _ => 1) : ¬ L.IsMarking U w :=
  fun hL => (hL.2 m hm).2 N hN hmN hNU L'
    (by simpa using isCompatible_symm (isBundleIso_refl P) h)

end GaugeAnalysis.BifoldConnection

end
