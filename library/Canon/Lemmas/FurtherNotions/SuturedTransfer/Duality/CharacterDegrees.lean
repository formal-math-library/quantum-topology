/-
The numbers of a character of the maps to the circle.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Difference.Laws
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.Degrees

/-!
# The numbers of a character

A character of the maps from `M/∂M` to the circle with values in `{1, -1}` is, on a balanced
diagram of `(M, γ)`, the sign that one number for each lower circle gives to the jumps of the domain
of the map.

## Main results

* `FurtherNotions.SuturedTransfer.exists_characterDegrees`: the numbers.
-/

open scoped Manifold ContDiff
open Set Sutured Manifold3 FloerAnalysis

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **The numbers of a character**, one for each lower circle. -/
theorem exists_characterDegrees (D : BalancedDiagram γ)
    (f : C(OnePoint ((𝓡∂ 3).interior M), Circle) →* ℤˣ) :
    ∃ n : Fin D.size → ℤ, ∀ η P (a : Fin D.size → ℤ), IsMapDomain D η P →
      (∀ i s, D.lower i (Circle.exp s) ∉ circleSet D.upper → HasJump P (D.lower i) s (a i)) →
      f η = (-1) ^ (∑ i, n i * a i) := by
  suffices h : ∃ n : Fin D.size → ℤ, ∀ a ε, (a, ε) ∈ {t : (Fin D.size → ℤ) × ℤˣ |
      ∃ η P, IsMapDomain D η P ∧ (∀ i s, D.lower i (Circle.exp s) ∉ circleSet D.upper →
        HasJump P (D.lower i) s (t.1 i)) ∧ t.2 = f η} → ε = (-1) ^ (∑ i, n i * a i) by
    obtain ⟨n, hn⟩ := h
    exact ⟨n, fun η P a hP ha => hn a _ ⟨η, P, hP, ha, rfl⟩⟩
  refine exists_sign_coefficients ⟨1, 0, ⟨1, fun _ _ => rfl, fun q => by simp, isDualDomain_one⟩,
    fun i s _ => hasJump_const 0, (map_one f).symm⟩ ?_ ?_
  · rintro v s w t ⟨η, P, hP, hv, hs⟩ ⟨ζ, Q, hQ, hw, ht⟩
    exact ⟨η * ζ, P + Q, hP.mul hQ, fun i s h => (hv i s h).add (hw i s h),
      (congrArg₂ (· * ·) hs ht).trans (map_mul f η ζ).symm⟩
  · rintro v s ⟨η, P, hP, hv, hs⟩ hev
    obtain ⟨θ, -, -, hPθ⟩ := id hP
    have heven : ∀ z ∉ circleSet D.lower ∪ circleSet D.upper, Even (P z) := fun z hz =>
      hPθ.even_of_even_jumps (fun i s h => ⟨_, hev i, hv i s h⟩) hz
    obtain ⟨ζ, hζ⟩ := exists_isMapDomain_of_isPeriodicDomain (hPθ.isPeriodicDomain_half heven)
    refine hs.trans ((hP.apply_eq (hζ.mul hζ) (fun z hz => ?_) f).trans
      ((map_mul f ζ ζ).trans (Int.units_mul_self _)))
    have := Int.ediv_two_mul_two_of_even (heven z hz)
    simp only [Pi.add_apply]
    omega

end FurtherNotions.SuturedTransfer

end
