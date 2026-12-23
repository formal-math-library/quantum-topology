/-
The commutation of `E_i` and `F_i` in the formal sums of shifted words.
-/
import Canon.Lemmas.FurtherTheory.Bicategory.SumOfRetracts
import Canon.Lemmas.KacMoody.SameColour

/-!
# `E_i F_i` and `F_i E_i` up to shifted identities

In the 2-category `KacMoody.U` completed by shifts and formal finite direct sums alone, the
composites `E_i F_i 1_λ` and `F_i E_i 1_λ` differ by `|⟨h_i, λ⟩|` shifted copies of `1_λ`.

* `FurtherTheory.nonempty_iso_E_F`, `FurtherTheory.nonempty_iso_F_E`.
-/

open CategoryTheory Bicategory Limits KacMoody

universe w v u

namespace FurtherTheory

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  [Fact (IsBubbleCompatible α h Q c)]

/-- At a weight `λ` with `⟨h_i, λ⟩ = d ≥ 0` the composite `E_i F_i` is the sum of `F_i E_i` and of
`d` shifted identities. -/
theorem nonempty_iso_E_F (i : I) (lam : X) (d : ℕ) (hd : h i lam = d)
    (f g : U.obj k α h Q c lam ⟶ U.obj k α h Q c lam) (hf : f.1 = [(1, i), (-1, i)])
    (hg : g.1 = [(-1, i), (1, i)]) (s : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    let one : (U.obj k α h Q c lam ⟶ U.obj k α h Q c lam) → ℤ →
        (FormalSums.of (Shifted.mk (U.obj k α h Q c lam)) ⟶
          FormalSums.of (Shifted.mk (U.obj k α h Q c lam))) :=
      fun x t => Shifted.oneSum (Shifted.shift x t)
    Nonempty (one f s ≅ one g s ⊞ ⨁ fun t : Fin d =>
      one (𝟙 _) (s + (C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ)))) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have h₁ : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam := by
    simp [QuantumGroup.Udot.wtDiv]
  have h₂ : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam := by
    simp [QuantumGroup.Udot.wtDiv]
  have h₀ : lam + QuantumGroup.Udot.wtDiv α [] = lam := by simp [QuantumGroup.Udot.wtDiv]
  obtain ⟨σ, ψ, p, q, hσ, hψ, hp, hq, e₁, e₂, e₃⟩ :=
    U.exists_retracts_E_F k α h c Q C hα hQ0 hQ i lam d hd h₁ h₂ h₀
  obtain rfl : f = U.word k α h Q c [(1, i, 1), (-1, i, 1)] lam lam h₁ := Subtype.ext hf
  obtain rfl : g = U.word k α h Q c [(-1, i, 1), (1, i, 1)] lam lam h₂ := Subtype.ext hg
  exact nonempty_iso_oneSum_of_retracts _ _ _ _ σ ψ p q hσ hψ hp hq e₁ e₂ e₃ s

/-- At a weight `λ` with `⟨h_i, λ⟩ = -d ≤ 0` the composite `F_i E_i` is the sum of `E_i F_i` and of
`d` shifted identities. -/
theorem nonempty_iso_F_E (i : I) (lam : X) (d : ℕ) (hd : h i lam = -d)
    (f g : U.obj k α h Q c lam ⟶ U.obj k α h Q c lam) (hf : f.1 = [(-1, i), (1, i)])
    (hg : g.1 = [(1, i), (-1, i)]) (s : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    let one : (U.obj k α h Q c lam ⟶ U.obj k α h Q c lam) → ℤ →
        (FormalSums.of (Shifted.mk (U.obj k α h Q c lam)) ⟶
          FormalSums.of (Shifted.mk (U.obj k α h Q c lam))) :=
      fun x t => Shifted.oneSum (Shifted.shift x t)
    Nonempty (one f s ≅ one g s ⊞ ⨁ fun t : Fin d =>
      one (𝟙 _) (s + (C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ)))) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have h₁ : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam := by
    simp [QuantumGroup.Udot.wtDiv]
  have h₂ : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam := by
    simp [QuantumGroup.Udot.wtDiv]
  have h₀ : lam + QuantumGroup.Udot.wtDiv α [] = lam := by simp [QuantumGroup.Udot.wtDiv]
  obtain ⟨σ, ψ, p, q, hσ, hψ, hp, hq, e₁, e₂, e₃⟩ :=
    U.exists_retracts_F_E k α h c Q C hα hQ0 hQ i lam d hd h₁ h₂ h₀
  obtain rfl : f = U.word k α h Q c [(-1, i, 1), (1, i, 1)] lam lam h₂ := Subtype.ext hf
  obtain rfl : g = U.word k α h Q c [(1, i, 1), (-1, i, 1)] lam lam h₁ := Subtype.ext hg
  exact nonempty_iso_oneSum_of_retracts _ _ _ _ σ ψ p q hσ hψ hp hq e₁ e₂ e₃ s

end FurtherTheory
