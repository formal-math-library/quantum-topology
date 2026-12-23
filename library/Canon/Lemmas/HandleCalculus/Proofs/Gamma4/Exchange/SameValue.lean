/-
Two marked balls with corresponding values.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Assembly.Transport
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.Independence
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Straighten

/-!
# Corresponding values

Two markings correspond when the values of their balls, read in them, are equivalent. As values
do not depend on the valid levels this is transitive through balls with valid levels, and
holds between the ends of a path of markings with the same valid levels.

## Main definitions and results

* `HandleCalculus.Gamma4.SameValue`
* `HandleCalculus.Gamma4.SameValue.trans`, `HandleCalculus.Gamma4.SameValue.of_path`,
  `HandleCalculus.Gamma4.SameValue.of_height`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- The values of two marked balls, read in the markings, are equivalent. -/
def SameValue (φ φ' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : Prop :=
  ∀ A A' ψ ψ', IsValid A (φ '' unitBall) → IsValid A' (φ' '' unitBall) →
    IsValueOn A (φ '' unitBall) ψ → IsValueOn A' (φ' '' unitBall) ψ' →
    MarkingEquiv (ψ.trans φ.symm) (ψ'.trans φ'.symm)

namespace SameValue

variable {φ φ' φ'' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {A : Finset ℝ}

/-- The other way round. -/
theorem symm (h : SameValue φ φ') : SameValue φ' φ :=
  fun A A' ψ ψ' hA hA' hψ hψ' => (h A' A ψ' ψ hA' hA hψ' hψ).symm

/-- Transitivity through a ball with valid levels. -/
theorem trans (h : SameValue φ φ') (h' : SameValue φ' φ'') (hpos : IsPositive φ')
    (hv : IsValid A (φ' '' unitBall)) : SameValue φ φ'' := by
  intro A₁ A₂ ψ ψ' hA hA' hψ hψ'
  obtain ⟨χ, -, hχ⟩ := exists_isValueOn ⟨φ', hpos, rfl⟩ hv
  exact (h A₁ A ψ χ hA hv hψ hχ).trans (h' A A₂ χ ψ' hv hA' hχ hψ')

/-- The ends of a path of markings with one set of valid levels correspond. -/
theorem of_path {P : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hP : IsDiffeoPath P)
    (hpos : ∀ t, IsPositive (P t)) (hv : ∀ t ∈ Icc (0 : ℝ) 1, IsValid A (P t '' unitBall)) :
    SameValue (P 0) (P 1) := by
  intro A₁ A₂ ψ ψ' hA hA' hψ hψ'
  obtain ⟨χ, -, hχ⟩ := exists_isValueOn ⟨P 1, hpos 1, rfl⟩ (hv 1 (right_mem_Icc.2 zero_le_one))
  refine ((IsValueOn.markingEquiv ⟨P 0, hpos 0, rfl⟩ hA (hv 0 (left_mem_Icc.2 zero_le_one)) hψ
    (IsValueOn.transport hP hv hχ)).comp_left (P 0).symm).trans ?_
  refine (MarkingEquiv.of_eqOn fun p _ => ?_).trans
    ((IsValueOn.markingEquiv ⟨P 1, hpos 1, rfl⟩ (hv 1 (right_mem_Icc.2 zero_le_one)) hA' hχ
      hψ').comp_left (P 1).symm)
  show (P 0).symm (P 0 ((P 1).symm (χ p))) = (P 1).symm (χ p)
  rw [Diffeomorph.symm_apply_apply]

/-- A marking corresponds to one joined to it through markings of its ball. -/
theorem of_markingEquiv (hpos : IsPositive φ) (h : MarkingEquiv φ φ') :
    SameValue φ φ' := by
  intro A₁ A₂ ψ ψ' hA hA' hψ hψ'
  rw [← h.image_eq] at hA' hψ'
  refine ((IsValueOn.markingEquiv ⟨φ, hpos, rfl⟩ hA hA' hψ hψ').comp_left φ.symm).trans ?_
  -- both inverses carry the ball to the unit ball along the path of markings
  obtain ⟨Φ, hΦ, himg, h0, h1⟩ := h
  have himg' : ∀ t, (Φ t).symm '' (φ '' unitBall) = unitBall := fun t => by
    rw [← himg t, symm_image_image]
  have hψimg : ψ' '' unitBall = φ '' unitBall := by
    obtain ⟨-, -, -, -, -, h6, -⟩ := hψ'
    exact h6
  have key : MarkingEquiv (ψ'.trans (Φ 0).symm) (ψ'.trans (Φ 1).symm) :=
    .of_path (hΦ.symm.const_trans ψ') fun t _ => by
      rw [image_trans, image_trans, hψimg, himg', himg']
  refine (MarkingEquiv.of_eqOn fun p hp => ?_).trans (key.trans (.of_eqOn fun p hp => ?_))
  · show φ.symm (ψ' p) = (Φ 0).symm (ψ' p)
    obtain ⟨u, hu, hu'⟩ : ψ' p ∈ φ '' unitBall := hψimg ▸ mem_image_of_mem ψ' hp
    rw [← hu', φ.symm_apply_apply, ← h0 hu, (Φ 0).symm_apply_apply]
  · show (Φ 1).symm (ψ' p) = φ'.symm (ψ' p)
    obtain ⟨u, hu, hu'⟩ : ψ' p ∈ Φ 1 '' unitBall := by
      rw [himg]; exact hψimg ▸ mem_image_of_mem ψ' hp
    rw [← hu', (Φ 1).symm_apply_apply, h1 hu, φ'.symm_apply_apply]

/-- A marking corresponds to its composite with an end of a height-preserving isotopy. -/
theorem of_height (hpos : IsPositive φ)
    {Θ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΘ : IsDiffeoPath Θ) (hΘ0 : ∀ p, Θ 0 p = p)
    (hΘz : ∀ s p, (Θ s p).2 = p.2) (hv : IsValid A (φ '' unitBall)) :
    SameValue φ (φ.trans (Θ 1)) := by
  have e : φ.trans (Θ 0) = φ := Diffeomorph.ext fun p => hΘ0 _
  have h := of_path (hΘ.const_trans φ) (A := A)
    (fun t => IsPositive.of_path (hΘ.const_trans φ) (s := 0) (by rw [e]; exact hpos) t)
    fun t _ => by rw [image_trans]; exact hv.image fun p => hΘz t p
  rwa [e] at h

/-- Two markings correspond if, at some valid levels of each, one value is carried to the
other. -/
theorem of_value (hpos : IsPositive φ) (hpos' : IsPositive φ') {A' : Finset ℝ}
    (hA : IsValid A (φ '' unitBall)) (hA' : IsValid A' (φ' '' unitBall))
    {χ χ' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hχ : IsValueOn A (φ '' unitBall) χ)
    (hχ' : IsValueOn A' (φ' '' unitBall) χ')
    (h : MarkingEquiv (χ.trans (φ.symm.trans φ')) χ') : SameValue φ φ' := by
  intro A₁ A₂ ψ ψ' hA₁ hA₂ hψ hψ'
  refine ((IsValueOn.markingEquiv ⟨φ, hpos, rfl⟩ hA₁ hA hψ hχ).comp_left φ.symm).trans ?_
  refine (MarkingEquiv.of_eqOn fun p _ => ?_).trans ((h.comp_left φ'.symm).trans
    ((IsValueOn.markingEquiv ⟨φ', hpos', rfl⟩ hA' hA₂ hχ' hψ').comp_left φ'.symm))
  exact (φ'.symm_apply_apply (φ.symm (χ p))).symm

end SameValue

/-- A value of a straight ball with valid levels is its value at these levels. -/
theorem IsValue.isValueOn {A : Finset ℝ} {B : Set (ℂ × ℝ)} {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (h : IsValue A B φ) (hv : IsValid A B) (hs : IsStraight A B) : IsValueOn A B φ := by
  obtain ⟨n, hn⟩ := isValue_iff.1 h
  have e : φ '' unitBall = B := hn.image_eq
  exact ⟨fun _ => φ, .const φ, fun _ _ => e.symm ▸ hv, e.symm ▸ hs, e.symm ▸ h, e, .refl _⟩

end HandleCalculus.Gamma4

end
