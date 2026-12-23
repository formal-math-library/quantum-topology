/-
Symmetries of the equation on a half with characters which are trivial off a wall.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Characters
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.NeckTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.SignedSlices

/-!
# Characters and symmetries

If the perturbation and the regions of the insertions lie off the wall of a half with characters,
then the signed fields are symmetries of the equation.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_norm_signedTransform_zero_le`: transforms of the
  trivial connection are bounded.
* `FurtherProofs.PropertyP.TwistedHalf.HasCharacters.exists_isSymmetry`: the symmetries.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

section Neck

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {L : TwistedHalf f A c} {w : L.toPiece → ℍ[ℝ]} {θ : N → ℍ[ℝ]}

/-- **Transforms of the trivial connection** are bounded if the signed field does not depend on the
time on the neck and is one up to sign far out. -/
theorem exists_norm_signedTransform_zero_le [T2Space N] [CompactSpace N]
    (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist f pairTwist)
    (hw : IsSignedField (𝓡 4) pairTwist univ w) (hθ : IsSignedField J pairTwist univ θ)
    (hwθ : ∀ t y, 0 < t → w (L.neck (t, y)) = θ y ∨ w (L.neck (t, y)) = -θ y) {r : ℝ}
    (hr : ∀ x, r < L.time x → w x = 1 ∨ w x = -1) :
    ∃ K, ∀ i y, ‖signedTransform L.toPiece.frame w 0 i y‖ ≤ K := by
  have h0 : HasExpLimit L.neckTime A L.neck (0 : Fin 4 → L.toPiece → ℍ[ℝ]) 0 :=
    ⟨1, one_pos, 0, fun x _ i => by simp⟩
  obtain ⟨T, K₁, hK₁⟩ := L.isProductEnd.exists_forall_norm_le
    (hθ.isConnection ht hf (isConnection_zero _))
      (h0.signedTransform L.isProductEnd hθ hwθ).hasFormLimit
  obtain ⟨K, hK⟩ := (L.isCompact_le (max r T)).exists_bound_of_continuousOn
    (continuous_pi fun i => (hw.isConnection L.toPiece.isTwist L.toPiece.isLocalFrameOn
      (isConnection_zero _) i).1.continuous).continuousOn
  refine ⟨max |K| K₁, fun i y => ?_⟩
  rcases lt_or_ge r (L.time y) with h1 | h1
  · rw [signedTransform_eq_self (Filter.mem_of_superset
      ((isOpen_lt continuous_const L.contMDiff_time.continuous).mem_nhds h1) hr)]
    exact norm_zero.trans_le ((abs_nonneg K).trans (le_max_left _ _))
  rcases lt_or_ge T (L.neckTime y) with h2 | h2
  · exact (hK₁ y h2 i).trans (le_max_right _ _)
  · exact (norm_le_pi_norm (fun i => signedTransform L.toPiece.frame w 0 i y) i).trans ((hK y
      ⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩).trans ((le_abs_self K).trans
        (le_max_left _ _)))

end Neck

variable {k : ℕ} [NeZero k] {m : Fin 2 → ℤ}
  {L : TwistedHalf (slicesFrame k) (slicesTurn m) fun _ => unitI} {U W : Set L.toPiece} {b b' : ℝ≥0}
  {C : rootsOfUnity k ℂ → TorusColumn (𝓡 3) (HalfTori k) (Fin 2 → ℤˣ)}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist} {ι : Type*} {ϑ : Type}
  {C' : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ} {σ : rootsOfUnity k ℂ → ℤˣ}
  {u : rootsOfUnity k ℂ → (Fin 3 → ℝ) → ℍ[ℝ]} {θ : HalfTori k → ℍ[ℝ]}

/-- **Signed fields are symmetries** of the equation if the perturbation and the insertions lie off
the wall. -/
theorem HasCharacters.exists_isSymmetry (hL : L.HasCharacters U W b C) (hP : P.LiesIn W)
    (hC : ∀ i, IsOpen (C'.region i) ∧ C'.region i ⊆ W) (hσ : ∏ᶠ ζ, σ ζ = 1)
    (hu : ∀ ζ, IsSignedTurn (σ ζ) (u ζ)) (hθ : IsSignedField (𝓡 3) pairTwist univ θ)
    (hθu : ∀ ζ y, θ (slicePoint ζ y) = u ζ y ∨ θ (slicePoint ζ y) = -u ζ y) :
    ∃ w, ((L.later b).later b').IsSymmetry P C' w ∧ ((L.later b).later b').HasNeckTurn w θ ∧
      ∃ r, ∀ z, r < L.time z → w z = 1 ∨ w z = -1 := by
  have hq := L.toPiece.isTwist.ne_zero
  have hN := isHalfTorusUnion_slicePoint (k := k)
  obtain ⟨w, hw, hwu, hwW, r, hr⟩ := hL.exists_isSignedField σ hσ
  have h1 : ((L.later b).later b').HasNeckTurn w θ := hN.hasNeckTurn hu hθu fun ζ => by
    obtain ⟨v, hv, hwv⟩ := hwu ζ
    exact ⟨v, hv, fun t x ht => by
      rw [later_neck]
      exact hwv _ x (by positivity)⟩
  obtain ⟨v, hv, hwv⟩ := h1
  refine ⟨w, ⟨hw, exists_norm_signedTransform_zero_le (L := (L.later b).later b')
    (isLocalFrameOn_slicesFrame k) isHalfTorusUnion_halfTori.isTwist hw
      (hθ.mul hq (isSignedField_of_mem_gaugeGroup hq hv univ)) hwv hr,
    hP.commutesWith hw L.toPiece.isTwist L.toPiece.isLocalFrameOn hL.isOpen hwW, fun i =>
      ⟨1, isLocalGauge_of_mem_gaugeGroup hq (one_mem _) (hC i).1, fun y hy => hwW y ((hC i).2 hy)⟩⟩,
    ⟨v, hv, hwv⟩, r, hr⟩

end FurtherProofs.PropertyP.TwistedHalf
