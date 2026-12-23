/-
Gauge classes over quotients by an involution.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.QuotientEquivalence
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Involution

/-!
# Classes over quotients by an involution

An orbifold is the quotient of a manifold by an involution.  A class of connections over the
manifold comes from at most two classes over the orbifold.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.coverClass`: the classes over the manifold of classes over a
  slice without a perturbation.

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.IsInvolution.isGaugeEquivalent_or`,
  `FurtherProofs.Orbifold.SliceDatum.eq_or_of_coverClass_eq`: at most two classes.
-/

open scoped Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle

section

private theorem ne_neg_self {q : ℍ[ℝ]} (hq : q ≠ 0) : q ≠ -q := fun h => hq <| by
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h
  exact h.resolve_left two_ne_zero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- Gauge equivalent connections are so on the manifold over the orbifold. -/
theorem QuaternionBundle.IsGaugeEquivalent.comp_proj (h : F.IsGaugeEquivalent A B) :
    F.onCover.IsGaugeEquivalent (A ∘ proj) (B ∘ proj) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u ∘ proj, comp_proj_mem_gaugeGroup hu, (gaugeTransform_comp_proj hu.1 A).symm⟩

variable {s : Finset (Move I X)} {m : Move I X} (hs : IsInvolution s m) [ConnectedSpace (Cover I X)]
include hs

/-- **Gauge equivalence over quotients by an involution.**  Connections are gauge equivalent if they
are so over the manifold and the involution does not change the sign of the gauge transformation. -/
theorem OrbifoldSpace.IsInvolution.isGaugeEquivalent (hA : F.IsConnection A)
    (hi : F.onCover.IsIrreducible (A ∘ proj)) {u : Cover I X → ℍ[ℝ]} (hu : u ∈ F.onCover.gaugeGroup)
    (h : F.onCover.gaugeTransform u (A ∘ proj) = B ∘ proj) {y : Cover I X} (hy : y ∈ regular)
    (hu' : u (move m y) ≠ -u y) : F.IsGaugeEquivalent A B := by
  refine isGaugeEquivalent_of_onCover hs.isUniformized hA hi hu h fun a ha => ⟨y, hy, ?_⟩
  by_cases ham : a = m
  · rwa [ham]
  · rw [hs.move_eq ha ham]
    exact ne_neg_self (InstantonKnot.QuaternionBundle.ne_zero_of_mem_gaugeGroup hu y)

/-- Each class over the manifold comes from at most two classes over the quotient. -/
theorem OrbifoldSpace.IsInvolution.isGaugeEquivalent_or (hA : F.IsConnection A)
    (hB : F.IsConnection B) {C : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hi : F.onCover.IsIrreducible (A ∘ proj))
    (hi' : F.onCover.IsIrreducible (B ∘ proj))
    (hAB : F.onCover.IsGaugeEquivalent (A ∘ proj) (B ∘ proj))
    (hAC : F.onCover.IsGaugeEquivalent (A ∘ proj) (C ∘ proj)) :
    F.IsGaugeEquivalent A B ∨ F.IsGaugeEquivalent A C ∨ F.IsGaugeEquivalent B C := by
  obtain ⟨u, hu, huB⟩ := hAB
  obtain ⟨v, hv, hvC⟩ := hAC
  by_contra! hc
  obtain ⟨y, hy⟩ := (dense_regular (I := I) (X := X)).nonempty
  have h1 : u (move m y) = -u y := not_not.1 fun h => hc.1 (hs.isGaugeEquivalent hA hi hu huB hy h)
  have h2 : v (move m y) = -v y := not_not.1 fun h =>
    hc.2.1 (hs.isGaugeEquivalent hA hi hv hvC hy h)
  have hu' := InstantonKnot.QuaternionBundle.inv_mem_gaugeGroup hu
  have h3 : F.onCover.gaugeTransform ((fun y => (u y)⁻¹) * v) (B ∘ proj) = C ∘ proj := by
    rw [← huB, ← InstantonKnot.QuaternionBundle.gaugeTransform_mul hu (mul_mem hu' hv), ← hvC]
    congr 1
    exact funext fun y => mul_inv_cancel_left₀
      (InstantonKnot.QuaternionBundle.ne_zero_of_mem_gaugeGroup hu y) (v y)
  refine hc.2.2 (hs.isGaugeEquivalent hB hi' (mul_mem hu' hv) h3 hy ?_)
  rw [Pi.mul_apply, h1, h2, inv_neg, neg_mul_neg]
  exact ne_neg_self (InstantonKnot.QuaternionBundle.ne_zero_of_mem_gaugeGroup (mul_mem hu' hv) y)

end

namespace SliceDatum

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {N : SliceDatum J}
  [CompactSpace (Cover J N.Slice)] (hN : N.term = 0) {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

include hN in
/-- Critical connections on the manifold over a slice without a perturbation. -/
theorem isCritical_comp_proj_iff : N.onCover.term.IsCritical (B ∘ proj) ↔ N.term.IsCritical B := by
  have h1 (hB : N.bundle.IsConnection B) (i : Fin 3) (y : Cover J N.Slice) :
      N.onCover.bundle.curvature (B ∘ proj) (i + 1) (i + 2) y +
        N.onCover.term.toFun (B ∘ proj) y i =
          N.bundle.curvature B (i + 1) (i + 2) (proj y) + N.term.toFun B (proj y) i := by
    rw [hN]
    exact congrArg (· + (0 : ℍ[ℝ])) (curvature_proj (hB.1.isDiffAt _) _ _)
  refine ⟨fun h => ⟨isConnection_comp_proj_iff.1 h.1, fun i x => ?_⟩, fun h =>
    ⟨isConnection_comp_proj_iff.2 h.1, fun i y => (h1 h.1 i y).trans (h.2 i _)⟩⟩
  rw [← proj_lift (I := J) x, ← h1 (isConnection_comp_proj_iff.1 h.1)]
  exact h.2 i _

/-- The classes on the manifold over a slice, if the slice has no perturbation. -/
def coverClass : N.CriticalClass → N.onCover.CriticalClass :=
  Quotient.map (fun B => ⟨B.1 ∘ proj, (isCritical_comp_proj_iff hN).2 B.2⟩) fun _ _ h =>
    QuaternionBundle.IsGaugeEquivalent.comp_proj h

/-- At most two classes are the same on the manifold over a slice, if the slice is the quotient by
an involution. -/
theorem eq_or_of_coverClass_eq [ConnectedSpace (Cover J N.Slice)] {s : Finset (Move J N.Slice)}
    {m : Move J N.Slice} (hs : IsInvolution s m)
    (hi : ∀ B, N.term.IsCritical B → N.bundle.onCover.IsIrreducible (B ∘ proj))
    {a b c : N.CriticalClass} (hab : coverClass hN a = coverClass hN b)
    (hac : coverClass hN a = coverClass hN c) : a = b ∨ a = c ∨ b = c := by
  induction a using Quotient.ind with | _ A
  induction b using Quotient.ind with | _ B
  induction c using Quotient.ind with | _ C
  exact (hs.isGaugeEquivalent_or A.2.1 B.2.1 (hi _ A.2) (hi _ B.2) (Quotient.exact hab)
    (Quotient.exact hac)).imp Quotient.sound (.imp Quotient.sound Quotient.sound)

end SliceDatum

end FurtherProofs.Orbifold
