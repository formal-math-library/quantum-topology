/-
Coloured spheres with holes do not vanish at `ω = i`.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DisorientationChange

/-!
# Coloured spheres with holes

Closed by discs, one of them with a dot, a connected coloured surface of genus zero between circles
without marks has a twisted sum other than zero, whatever its seams: the first part of Lemma 2.1 of
Clark, Morrison and Walker for these surfaces.

## Main results

* `ClarkMorrisonWalker.DisCob.ofSurface_ne_zero_of_colouring`.
-/

noncomputable section

namespace ClarkMorrisonWalker.DisCob

open CategoryTheory Sum Twist DottedDiscs DisorientedSurface

variable {S T : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty T.Source]
  [IsEmpty T.Sink] [Finite S.Circle] [Finite T.Circle]

/-- A connected coloured surface between circles without marks whose degree and number of circles
make two is not zero at `ω = i`, if it starts at some circle. -/
theorem ofSurface_ne_zero_of_colouring (Y : DisorientedSurface S T) [Subsingleton Y.Component]
    [Nonempty Y.Component] [Nonempty S.Circle] (p : Y.Colouring)
    (hdeg : Y.degree + Nat.card S.Circle + Nat.card T.Circle = 2) :
    (ofSurface Y : (of S : DisCob GaussianInt gaussianI) ⟶ of T) ≠ 0 := by
  classical
  intro h0
  obtain ⟨c₀⟩ := ‹Nonempty S.Circle›
  let d : S.Circle → ℕ := fun c => if c = c₀ then 1 else 0
  have hd : (cups d).degree = Nat.card S.Circle - 2 := by
    have : Fintype S.Circle := Fintype.ofFinite _
    show ∑ᶠ _c : S.Circle, (1 : ℤ) - _ - 2 * ∑ᶠ c : S.Circle, (d c : ℤ) = _
    simp [finsum_eq_sum_of_fintype, d]
  let Z := ((cups d).comp Y).comp (caps fun _ => 0)
  have hZ : (ofSurface Z : (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) =
      (0 : GaussianInt) • 𝟙 _ := by
    rw [← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' Z),
      ← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' ((cups d).comp Y)), h0, Limits.comp_zero,
      Limits.zero_comp, zero_smul]
  have hv := gradedTwist_eq_of_eq_smul_id Z hZ
  rw [map_zero, gradedTwist_closed Y p (fun c => p.1 (Y.regionOf (inl c)))
    (fun c => p.1 (Y.regionOf (inr (inl c)))) (fun _ => rfl) (fun _ => rfl),
    if_pos (by rw [hd, degree_caps_zero]; omega)] at hv
  exact mul_ne_zero two_ne_zero (Units.ne_zero _) hv

end ClarkMorrisonWalker.DisCob

end
