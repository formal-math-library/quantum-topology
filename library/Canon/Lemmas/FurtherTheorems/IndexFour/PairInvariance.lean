import Canon.Lemmas.FurtherTheorems.IndexFour.Pair
import Canon.Subfactor.Conjugacy
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Conjugate subfactors have the same obstruction

## Main results

* `FurtherTheorems.IndexFour.IsCyclicPair.eq_of_areConjugate`: the subfactors of an automorphism.
* `FurtherTheorems.IndexFour.IsDihedralPair.eq_of_areConjugate`: the subfactors of two involutions.
-/

open Subfactor

namespace FurtherTheorems.IndexFour

variable {A A₁ H H₁ : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Ring A₁] [StarRing A₁]
  [Algebra ℂ A₁] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  {N M : VonNeumannAlgebra H} {N₁ M₁ : VonNeumannAlgebra H₁} {σ τ : A ≃⋆ₐ[ℂ] A}
  {σ₁ τ₁ : A₁ ≃⋆ₐ[ℂ] A₁} {m : ℕ} {u w : A} {u₁ w₁ : A₁} {γ γ₁ : ℂ}

/-- **The obstruction is an invariant of the subfactor of an automorphism.** -/
theorem IsCyclicPair.eq_of_areConjugate [Nontrivial A] [Nontrivial A₁] {θ : A ≃⋆ₐ[ℂ] A}
    {θ₁ : A₁ ≃⋆ₐ[ℂ] A₁} (hp : IsCyclicPair θ N M) (hp₁ : IsCyclicPair θ₁ N₁ M₁)
    (hA₁ : HasTrivialCentre A₁) (h : IsTwist θ m u γ) (h₁ : IsTwist θ₁ m u₁ γ₁)
    (hc : AreConjugate N M N₁ M₁) : γ = γ₁ := by
  obtain ⟨φ, hφ⟩ := hc
  obtain ⟨Ψ, hΨ⟩ := hp
  obtain ⟨Ψ₁, hΨ₁⟩ := hp₁
  refine h.eq_of_matrix hA₁ h₁ ((Ψ.symm.trans φ).trans Ψ₁) ?_
  have key : ∀ x : M.toStarSubalgebra,
      (∃ a, Ψ x = Matrix.diagonal ![a, θ a]) ↔ ∃ b, Ψ₁ (φ x) = Matrix.diagonal ![b, θ₁ b] :=
    fun x => (hΨ x).symm.trans ((hφ x).symm.trans (hΨ₁ (φ x)))
  ext z
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    obtain ⟨b, hb⟩ := (key (Ψ.symm (Matrix.diagonal ![a, θ a]))).1 ⟨a, Ψ.apply_symm_apply _⟩
    exact ⟨b, hb.symm⟩
  · rintro ⟨b, rfl⟩
    have e : Ψ₁ (φ (φ.symm (Ψ₁.symm (Matrix.diagonal ![b, θ₁ b])))) =
        Matrix.diagonal ![b, θ₁ b] := by rw [φ.apply_symm_apply, Ψ₁.apply_symm_apply]
    obtain ⟨a, ha⟩ := (key _).2 ⟨b, e⟩
    exact ⟨_, ⟨a, rfl⟩, (congrArg (fun y => Ψ₁ (φ (Ψ.symm y))) ha).symm.trans
      ((congrArg (fun y => Ψ₁ (φ y)) (Ψ.symm_apply_apply _)).trans e)⟩

/-- An algebra whose crossed product is an algebra of operators has no elements of length zero. -/
theorem IsInvolutionProduct.eq_zero_of_star_mul_self {ι : A →⋆ₐ[ℂ] M.toStarSubalgebra}
    {s : M.toStarSubalgebra} (h : IsInvolutionProduct ι τ s) {a : A} (ha : star a * a = 0) :
    a = 0 := by
  have e : star (ι a : H →L[ℂ] H) * ι a = 0 :=
    congrArg Subtype.val (by rw [← map_star, ← map_mul, ha, map_zero] : star (ι a) * ι a = 0)
  rw [CStarRing.star_mul_self_eq_zero_iff] at e
  exact h.injective (Subtype.ext (e.trans (congrArg Subtype.val (map_zero ι)).symm))

/-- **The obstruction is an invariant of the subfactor of two involutions.** -/
theorem IsDihedralPair.eq_of_areConjugate [Nontrivial A] [Nontrivial A₁]
    (hp : IsDihedralPair σ τ N M) (hp₁ : IsDihedralPair σ₁ τ₁ N₁ M₁) (hA : HasTrivialCentre A)
    (hA₁ : HasTrivialCentre A₁) (h : IsDihedralTwist σ τ m u w γ)
    (h₁ : IsDihedralTwist σ₁ τ₁ m u₁ w₁ γ₁) (hc : AreConjugate N M N₁ M₁) : γ = γ₁ := by
  obtain ⟨ι, s, hs, -, hN⟩ := hp
  obtain ⟨ι₁, s₁, hs₁, -, hN₁⟩ := hp₁
  obtain ⟨Φ, hΦ⟩ := hc
  refine h.eq_of_isInvolutionProduct h₁ hs hs₁ hA hA₁ (fun a => hs.eq_zero_of_star_mul_self)
    (fun a => hs₁.eq_zero_of_star_mul_self) Φ (Set.ext fun y => ?_)
  obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
  refine Iff.trans ?_ ((hΦ x).symm.trans (hN₁ (Φ x)))
  rw [hN]
  exact exists_congr fun a => and_congr_right fun _ => Φ.injective.eq_iff

end FurtherTheorems.IndexFour
