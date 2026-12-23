/-
The degrees of the critical connections over a framed neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Induction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.CoverFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignClasses
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignCritical
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignLevel
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignModel

/-!
# Degrees over a framed neck

A critical connection of a bundle over the quotient of a framed neck has three signs, and these
determine its class.  The spectral flow from one to the other is modulo eight the difference of two
degrees: two of the signs count one and the third one counts four.

## Main definition

* `FurtherProofs.InstantonKnot.signDegree`: the degree of three signs.

## Main result

* `FurtherProofs.InstantonKnot.TwistedCover.Carries.exists_sign`: the signs of the classes.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer.Closed (OrientedFrame chernSimons)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The degree of a critical connection with the signs `s`. -/
def signDegree (s : Fin 3 → ℤˣ) : ZMod 8 :=
  (if s 2 = -1 then 4 else 0) - Finset.card {k : Fin 2 | s (![1, 0] k) = -1}

/-- The difference of two degrees from two levels. -/
private theorem cast_eq_sub {s s' : Fin 3 → ℤˣ} {k m a b : ℤ} {x y l : ℝ} (hk : k = 0) {n : ℤ}
    (hm : n = m) (hx : k - x = l - Finset.card {k : Fin 2 | s (![1, 0] k) = -1})
    (hy : n - y = l - Finset.card {k : Fin 2 | s' (![1, 0] k) = -1}) (ha : x = 4 * a)
    (hb : y = 4 * b) (ha' : Odd a ↔ s 2 = -1) (hb' : Odd b ↔ s' 2 = -1) :
    (m : ZMod 8) = signDegree s' - signDegree s := by
  have h1 : (m : ℝ) = (((4 * b - Finset.card {k : Fin 2 | s' (![1, 0] k) = -1}) -
      (4 * a - Finset.card {k : Fin 2 | s (![1, 0] k) = -1}) : ℤ) : ℝ) := by
    subst hk hm ha hb
    push_cast at hx hy ⊢
    linarith
  have h2 (c : ℤ) : (4 * c : ZMod 8) = if Odd c then 4 else 0 := by
    have h8 : (8 : ZMod 8) = 0 := rfl
    obtain ⟨j, rfl | rfl⟩ := c.even_or_odd'
    · rw [if_neg (by simp)]
      push_cast
      linear_combination j * h8
    · rw [if_pos ⟨j, rfl⟩]
      push_cast
      linear_combination j * h8
  rw [Int.cast_injective h1]
  push_cast
  rw [h2, h2, signDegree, signDegree]
  simp only [ha', hb']

namespace TwistedCover

open PropertyP (IsFramedNeck IsNeckFrame IsLoopProfile IsSmallProfile pairTwist)

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  {T : MetricFrame I M 3} [MulAction (Fin 2 → ℤˣ) N] {o : Manifold.Orientation (𝓡 3) N}
  {f : OrientedFrame o} {F : QuaternionBundle T} {C : TwistedCover F f.isFrame pairTwist}
  {S S' : SliceTerm F} {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N} {κ : Fin 2 → ℝ → ℝ → ℝ}
  {hκ : IsLoopProfile κ} (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low)
  {X Y : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {s s' : Fin 3 → ℤˣ} {g g' k k' : ℝ × ℂ → ℍ[ℝ]}

include hN in
/-- The spectral flow between critical connections with given signs. -/
theorem Carries.cast_eq_signDegree_sub (h : C.Carries S (hN.term f.isFrame hκ))
    (hκ' : IsSmallProfile κ) (h0 : ∀ k t r, κ k t r ≤ 0) (hX : F.IsConnection X)
    (hY : F.IsConnection Y) (hs : IsNeckFrame f.isFrame pairTwist d d' up low (C.pullForm X) s g g')
    (hs' : IsNeckFrame f.isFrame pairTwist d d' up low (C.pullForm Y) s' k k') {m : ℤ}
    (hm : IsSliceFlow pairSymbol (S.hessian hX) (S.hessian hY) m) :
    (m : ZMod 8) = signDegree s' - signDegree s := by
  have hX' := C.isConnection_pullForm_iff.2 hX
  have hY' := C.isConnection_pullForm_iff.2 hY
  have hK := add_mem_symmOps (PropertyP.connectionTerm_mem_symmOps C.isTwist f.isFrame hX')
    (PropertyP.SliceTerm.operator_mem_symmOps (S := hN.term f.isFrame hκ) C.isTwist hX')
  have h1 := h.boundedFlow_eq hX hY hm hX' hY'
  have h2 := hN.level_eq_of_nonpos (hκ := hκ) hX' hs hK h0 hκ'
  have h3 := hN.level_eq_of_nonpos (hκ := hκ) hY' hs' hK h0 hκ'
  obtain ⟨a, ha, ha'⟩ := hs.exists_chernSimons_eq hN.toIsGenusTwoNeck hN.isTwist hN.toIsNeckTwist
    hX'
  obtain ⟨b, hb, hb'⟩ := hs'.exists_chernSimons_eq hN.toIsGenusTwoNeck hN.isTwist hN.toIsNeckTwist
    hY'
  exact cast_eq_sub (boundedFlow_self (PropertyP.compactResolvent_sliceOperator C.isTwist f.isFrame)
    hK) h1 h2 h3 (by simpa using ha) (by simpa using hb) ha' hb'

/-- **The signs of the critical connections** number their classes, and the spectral flows are the
differences of their degrees.  This stays true if directions are added to the perturbation. -/
theorem Carries.exists_sign [SecondCountableTopology M] [ConnectedSpace M]
    (h : C.Carries S (hN.term f.isFrame hκ)) (hκ' : IsSmallProfile κ) (h0 : ∀ k t r, κ k t r ≤ 0)
    (hS' : S.IsRefinement {R | S.IsDirection R} S') :
    ∃ s : S'.CriticalClass → Fin 3 → ℤˣ, Bijective s ∧
      ∀ (X Y : {A // S'.IsCritical A}) (m : ℤ),
        IsSliceFlow pairSymbol (S'.hessian X.2.1) (S'.hessian Y.2.1) m →
          (m : ZMod 8) = signDegree (s ⟦Y⟧) - signDegree (s ⟦X⟧) := by
  obtain ⟨⟨n, R, c, hR, rfl⟩, -, hcr⟩ := hS'
  choose s g g' hs using fun X : {A // (S + SliceTerm.combination R c).IsCritical A} =>
    hN.exists_isNeckFrame (he := f.isFrame) hκ' (h.isCritical_iff.2 ((hcr X).1 X.2))
  have hc (X : {A // (S + SliceTerm.combination R c).IsCritical A}) :=
    C.isConnection_pullForm_iff.2 X.2.1
  have h1 (X Y) (hXY : s X = s Y) : F.IsGaugeEquivalent X.1 Y.1 := by
    have h2 := hs Y
    rw [← hXY] at h2
    exact C.isGaugeEquivalent_pullForm_iff.1
      ((hs X).isGaugeEquivalent hN.toIsGenusTwoNeck hN.isTwist (hc X) (hc Y) h2)
  refine ⟨Quotient.lift s fun X Y hXY => (hs X).eq_of_isGaugeEquivalent hN (hc X) (hc Y) (hs Y)
    (C.isGaugeEquivalent_pullForm_iff.2 hXY), ⟨fun x y => Quotient.inductionOn₂ x y fun X Y hXY =>
      Quotient.sound (h1 X Y hXY), fun t => ?_⟩, fun X Y m hm => ?_⟩
  · obtain ⟨B, hB, ht⟩ := hN.toIsGenusTwoNeck.exists_isNeckFrame_sign (he := f.isFrame) hN.isTwist
      hN.toIsNeckTwist t
    obtain ⟨X, rfl⟩ : ∃ X, C.pullForm X = B := ⟨_, C.pullForm_pushForm fun i => (hB i).2.2⟩
    have hX := (hcr X).2 (h.isCritical_iff.1 (hN.isCritical hB ht))
    exact ⟨⟦⟨_, hX⟩⟧, (hs ⟨_, hX⟩).eq_of_isGaugeEquivalent hN hB hB ht (.refl _)⟩
  · rw [SliceTerm.hessian_add_combination hR c ((hcr X).1 X.2),
      SliceTerm.hessian_add_combination hR c ((hcr Y).1 Y.2)] at hm
    exact h.cast_eq_signDegree_sub hN hκ' h0 X.2.1 Y.2.1 (hs X) (hs Y) hm

end TwistedCover

end FurtherProofs.InstantonKnot
