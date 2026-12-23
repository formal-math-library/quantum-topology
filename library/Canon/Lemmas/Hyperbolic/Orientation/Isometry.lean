/-
The isometries of hyperbolic 3-space that preserve its orientation.
-/
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Lemmas.Hyperbolic.Orientation.Local

/-!
# Orientation-preserving isometries of hyperbolic 3-space

An isometry of hyperbolic 3-space has local degree `1` in the coordinates `(Re z, Im z, t)` exactly
when it is the isometry of a matrix of `SL(2, ℂ)`: the other isometries are such a one after the
reflection `(z, t) ↦ (conj z, t)`, which has degree `-1`.

## Main results

* `Hyperbolic.carries_neg_stdClass_reflection`: the reflection has degree `-1`.
* `Hyperbolic.preservesStandardOrientation_isometry_iff`: an isometry preserves the standard
  orientation exactly when it is the isometry of a Möbius transformation.
-/

noncomputable section

open Set TopManifold FiniteTypeFoundations.LocalDegree

namespace Hyperbolic

/-- The homeomorphism of `ℝ³` that exchanges the first two coordinates. -/
def swapCoordinates : E3 ≃ₜ E3 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)).toHomeomorph

/-- The reflection `(z, t) ↦ (conj z, t)` has degree `-1` in the coordinates. -/
theorem carries_neg_stdClass_reflection (p : UpperHalfSpace) :
    Carries stdClass ((-1 : ℤ) • stdClass) (coordMap reflection) p.coordinates := by
  refine (carries_of_semiconj_reflect (s := fun v => !₂[v 0, -v 1, v 2]) swapCoordinates
    (fun v => ?_) p.coordinates).congr ?_
  · ext i
    fin_cases i <;> simp [swapCoordinates, DoubleModels.reflect_apply_zero,
      DoubleModels.reflect_apply_of_ne, Equiv.swap_apply_def]
  · filter_upwards [isOpenEmbedding_coordinates.isOpen_range.mem_nhds ⟨p, rfl⟩]
    rintro _ ⟨q, rfl⟩
    rw [coordMap_apply]
    ext i
    fin_cases i <;> simp [UpperHalfSpace.coordinates]

/-- **An isometry of hyperbolic 3-space preserves the standard orientation exactly when it is the
isometry of a Möbius transformation.** -/
theorem preservesStandardOrientation_isometry_iff (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    PreservesStandardOrientation (coordMap γ) (range UpperHalfSpace.coordinates) ↔
      γ ∈ moebius.range := by
  have hiff := preservesStandardOrientation_iff isOpenEmbedding_coordinates.isOpen_range
    (continuousOn_injOn_coordMap γ.continuous γ.injective).1
    (continuousOn_injOn_coordMap γ.continuous γ.injective).2
  refine hiff.trans ⟨fun h => ?_, ?_⟩
  · obtain ⟨A, hA | hA⟩ := exists_moebius_eq_or_eq_mul_reflection γ
    · exact ⟨A, hA.symm⟩
    let p := UpperHalfSpace.mk 0 1 one_pos
    have h₁ : Carries stdClass ((-1 : ℤ) • stdClass) (coordMap γ) p.coordinates := by
      have := carries_comp_degree (b := 1) (carries_neg_stdClass_reflection p)
        (by rw [one_smul, coordMap_apply]; exact carries_moebius A _)
      rw [mul_one] at this
      rw [hA]
      exact this.congr (coordMap_comp_eventuallyEq (moebius A) reflection p)
    have := degree_unique (.inl rfl) (.inr rfl) (by rw [one_smul]; exact h _ ⟨p, rfl⟩) h₁
    norm_num at this
  · rintro ⟨A, rfl⟩ _ ⟨p, rfl⟩
    exact carries_moebius A p

end Hyperbolic

end
