/-
The manifolds of a surgery triangle as fillings of one exterior.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Surgery
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Level

/-!
# The fillings of a surgery triangle

## Main results

* `FurtherProofs.InstantonKnot.exists_isFilling`: the three manifolds of a surgery triangle are
  the three fillings of the exterior of one tube.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {P : Fin 3 → Marked} {κ : ℝ × ℂ → (P 0).Y} {f : (P 0).Y → (P 1).Y} {ν : ℝ × ℂ → (P 1).Y}
  {f' : (P 0).Y → (P 2).Y} {ν' : ℝ × ℂ → (P 2).Y}

/-- The solid torus of a surgery. -/
theorem Marked.IsSurgery.isTube {A B : Marked} {κ : ℝ × ℂ → A.Y} {f : A.Y → B.Y} {ν : ℝ × ℂ → B.Y}
    (h : A.IsSurgery B κ f ν) : IsTube (unroll κ) :=
  (exists_isRefilling h.isFramedSurgery).choose_spec.1.left

/-- **The manifolds of a surgery triangle are the fillings of one exterior.** -/
theorem exists_isFilling (h : (P 0).IsSurgery (P 1) κ f ν)
    (h' : (P 0).IsSurgery (P 2) (turnedTube κ 1) f' ν') :
    ∃ (ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (P 0).Y (P k).Y ∞) (τ' : ∀ k, Circle × ℂ → (P k).Y),
      (∀ k : Fin 3, IsFilling k (unroll κ) (ψ k) (τ' k)) ∧ (∀ y ∈ h.isTube.exterior, ψ 0 y = y) ∧
        (∀ y ∈ h.isTube.exterior, ψ 1 y = f y) ∧ ∀ y ∈ h.isTube.exterior, ψ 2 y = f' y := by
  obtain ⟨ψ₀, h0, h0'⟩ := h.isTube.exists_isFilling
  obtain ⟨ψ₁, h1, h1'⟩ := exists_isRefilling h.isFramedSurgery
  obtain ⟨ψ₂, h2, h2'⟩ := exists_isRefilling h'.isFramedSurgery
  rw [unroll_turnedTube] at h2
  have h3 := h1.isFilling.trans (h1.between h2)
  refine ⟨fun k => match k with | 0 => ψ₀ | 1 => ψ₁ | 2 => ψ₁.trans (ψ₁.symm.trans ψ₂),
    fun k => match k with
      | 0 => unroll κ
      | 1 => unroll ν ∘ spin.symm
      | 2 => (unroll ν' ∘ spin.symm) ∘ cross.symm,
    fun k => ?_, fun y _ => h0' y, fun y _ => congrFun h1' y, fun y hy => ?_⟩
  · fin_cases k
    exacts [h0, h1.isFilling, h3]
  · refine (congrArg ψ₂ (ψ₁.left_inv ?_)).trans (congrFun h2' y)
    exact h1.source_eq ▸ hy

end FurtherProofs.InstantonKnot
