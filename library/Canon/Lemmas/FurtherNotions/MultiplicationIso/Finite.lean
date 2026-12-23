/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.SquareIntegrable.Sequences
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Discrete
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Lines
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Untwisted
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# The levels of a finite commutative group

For a finite commutative group acting on itself by conjugation every family of characters consists
of the lines of some isomorphism over the multiplication: the group acts on the square integrable
functions of sequences, and the characters of the first element multiply these.

## Main results

* `FurtherNotions.MultiplicationIso.exists_hasLines`: the isomorphism with given lines.
-/

open Set KTheory MeasureTheory
open scoped unitInterval

noncomputable section

namespace FurtherNotions.MultiplicationIso

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]

/-- **Isomorphisms over the multiplication with given lines**, from operators that commute with a
representation up to these. -/
theorem exists_hasLines_of_covariant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (π : G →* unitary (H →L[ℂ] H)) {T : H →ₗ[ℂ] H →ₗ[ℂ] H}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : H × H => T q.1 q.2)).topologicalClosure = ⊤)
    (hπ : ∀ g v w, (π g : H →L[ℂ] H) (T v w) = T ((π g : H →L[ℂ] H) v) ((π g : H →L[ℂ] H) w))
    {k : G → G → G → UnitAddCircle} (Ω : G → G → unitary (H →L[ℂ] H))
    (hΩ : ∀ x y g, Ω x y * π g = phase (k x y g) * (π g * Ω x y)) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : MulAction G P)
      (τ : CompactOperatorBundle G (Conjugation G) H P) (μ : MultiplicationIso τ),
        HasLines μ k := by
  let s : ProjectiveRep G H := ⟨π, ⟨1, by simp⟩, fun g h => ⟨1, norm_one, by simp⟩⟩
  obtain ⟨μ, hμT, hμ⟩ := exists_of_covariant s hT hd (fun g v w => (hπ g v w).symm) Ω
    fun g x y => ⟨k x y g, by rw [mul_inv_cancel_comm, mul_inv_cancel_comm]; exact hΩ x y g⟩
  refine ⟨_, inferInstance, inferInstance, _, μ, fun x => (Conjugation.mk x, Frame.one), fun _ => π,
    Ω, fun _ => rfl, fun g x => Prod.ext (mul_inv_cancel_comm g x) (Frame.one_conj _), hμ,
    fun x y g => ?_⟩
  have h : μ.left (π g) * μ.right (π g) = π g := μ.ext_of_tensor fun v w => by
    rw [mul_apply_eq_comp, μ.right_tensor, μ.left_tensor, hμT, hπ]
  rw [h]
  exact (congrArg Subtype.val (hΩ x y g)).trans (coe_phase_mul _ _)

/-- **Every family of characters gives an isomorphism over the multiplication.** -/
theorem exists_hasLines [Finite G] {k : G → G → G → UnitAddCircle}
    (hk : ∀ x y g h, k x y (g * h) = k x y g + k x y h) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (P : Type) (_ : TopologicalSpace P) (_ : MulAction G P)
      (τ : CompactOperatorBundle G (Conjugation G) H P) (μ : MultiplicationIso τ),
        HasLines μ k := by
  borelize G
  let ν : Measure G := Measure.haarMeasure ⊤
  have hν : IsProbabilityMeasure ν :=
    ⟨by simpa [ν] using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩
  have hE : Nontrivial (Lp ℂ 2 (sequenceMeasure ν)) := by
    refine ⟨⟨Lp.const 2 _ (1 : ℂ), 0, fun h => ?_⟩⟩
    have h₁ := (Lp.norm_const (μ := sequenceMeasure ν) (c := (1 : ℂ)) (p := 2) two_ne_zero).symm
    rw [h, norm_zero] at h₁
    simp at h₁
  obtain ⟨T, hT, hd, hTg, -⟩ :=
    exists_sequenceTensor ν (untwisted G).inner_tensor (untwisted G).dense_tensor
  have hV (x y : G) : IsMeasurableFamily fun ω : ℕ → G × I =>
      (phase (k x y (ω 0).1) : unitary (ℂ →L[ℂ] ℂ)) := by
    have h : Measurable fun ω : ℕ → G × I => (ω 0).1 := measurable_fst.comp (measurable_pi_apply 0)
    exact ⟨fun v => (StronglyMeasurable.of_discrete
        (f := fun a => (phase (k x y a) : unitary (ℂ →L[ℂ] ℂ)).1 v)).comp_measurable h,
      fun v => (StronglyMeasurable.of_discrete
        (f := fun a => (star (phase (k x y a) : unitary (ℂ →L[ℂ] ℂ)).1) v)).comp_measurable h⟩
  refine ⟨_, inferInstance, inferInstance, inferInstance, hE, exists_hasLines_of_covariant
    (sequenceChange ℂ ν).outer hT hd hTg (fun x y => multiplier (hV x y)) fun x y g => ?_⟩
  have h := multiplier_eq_of_translate ν (hV x y) (hV x y) g (m := phase (k x y g)) (m' := 1)
    fun ω => by
      change phase (k x y (g * (ω 0).1)) = _
      rw [hk, phase_add, mul_one]
  rwa [map_one, mul_one, (sequenceChange ℂ ν).map_phase, mul_phase_mul] at h

end FurtherNotions.MultiplicationIso
