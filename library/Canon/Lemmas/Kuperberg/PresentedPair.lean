/-
The second framing of the mean which a framed Heegaard diagram presents.
-/
import Canon.Kuperberg.Presentation
import Canon.Lemmas.Kuperberg.RightPartner
import Canon.Lemmas.Kuperberg.SingularBall

/-!
# The second framing of a presented mean exists

A framed Heegaard diagram presents the mean of two framings (`Kuperberg.IsPresentedFraming`). For
the first one the position is prescribed by `Kuperberg.Integrals.IsFramedValue.IsPresented`, and
every framing in this position has a second one.

## Main results

* `Kuperberg.isPresentedFraming_of_isPartner`: a framed diagram presents the mean of a framing in
  this position and its partner.
* `Kuperberg.isPresentedFraming_iff`: the second framing of a presented mean exists.
-/

open scoped Manifold ContDiff

namespace Kuperberg

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}

/-- A diagram framed by a framing in the position of
`Kuperberg.IsPresentedFraming.IsPresentedIn` presents its mean with every partner. -/
theorem isPresentedFraming_of_isPartner
    {G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {χ : EuclideanSpace ℝ (Fin 3) → M} {c : ℕ} {lower upper : Fin g → ℝ × List (Fin c)}
    {n t : Fin c → ℤ} (hc : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t)
    (hF : IsPresentedFraming.IsPresentedIn o F H₁ H₂ α β χ)
    (hG : IsPresentedFraming.IsPartner o F G χ) : IsPresentedFraming o F G H₁ H₂ α β :=
  ⟨hc.1, hG.1, ⟨c, lower, upper, n, t, hc⟩, χ, isSingularBall_of_isPresentedIn hc hF, hF, hG⟩

/-- A framing is the first one of a presented mean if and only if it frames the diagram and is in
the position of `Kuperberg.Integrals.IsFramedValue.IsPresented`. -/
theorem isPresentedFraming_iff :
    (∃ G, IsPresentedFraming o F G H₁ H₂ α β) ↔
      (∃ (c : ℕ) (lower upper : Fin g → ℝ × List (Fin c)) (n t : Fin c → ℤ),
        IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) ∧
      Integrals.IsFramedValue.IsPresented o F H₁ H₂ α β := by
  constructor
  · rintro ⟨G, -, -, hc, χ, -, hχ, -⟩
    exact ⟨hc, χ, hχ⟩
  · rintro ⟨⟨c, lower, upper, n, t, hc⟩, χ, hχ⟩
    obtain ⟨G, hG⟩ := exists_rightPartner hc.1 hχ.1 hχ.2.1 hχ.2.2.1 hχ.2.2.2.2.2.1
    exact ⟨G, isPresentedFraming_of_isPartner hc hχ hG⟩

end Kuperberg
