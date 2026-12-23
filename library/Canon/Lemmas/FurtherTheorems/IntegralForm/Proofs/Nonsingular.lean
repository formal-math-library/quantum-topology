/-
The pairing of 3-manifolds with banded tangles is nonsingular.
-/
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.Pairing

/-!
# The pairing of 3-manifolds is nonsingular

The space of a surface with banded points is divided by the combinations of 3-manifolds that no
test manifold tells from zero.  Every test manifold is a 3-manifold with boundary the surface and
the opposite orientation, so no vector but zero pairs to zero with all others.

## Main results

* `FurtherTheorems.IntegralForm.mkLinear_eq_zero_of_pairWith`: the pairing is nonsingular.
-/

open BordismB WRT WRT.PointStateSpace
open WRT.PointFilling (Test testValue testEval)

noncomputable section

namespace FurtherTheorems.IntegralForm

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}

/-- Every test is a 3-manifold with the opposite orientation. -/
theorem reversedTest_surjective : Function.Surjective (reversedTest (P := P)) := by
  rintro ⟨E, N, K, hK⟩
  obtain ⟨M, rfl⟩ : ∃ M : ExtendedBordismB E.1 S, M.reverse = N := by
    refine ⟨N.reverse, ?_⟩
    obtain ⟨W, n⟩ := N
    exact congrArg₂ ExtendedBordismB.mk W.reverse_reverse (neg_neg n)
  exact ⟨⟨E, M, K, hK⟩, rfl⟩

/-- **The pairing of 3-manifolds is nonsingular.**  A combination of 3-manifolds has the vector zero
when it pairs to zero with all combinations that pair to zero with the turnbacks. -/
theorem mkLinear_eq_zero_of_pairWith (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hsymm : ∀ F G : PointFilling P, testValue p A (reversedTest G) F =
      starRingEnd ℂ (testValue p A (reversedTest F) G))
    (hlift : ∀ G : PointFilling P, ∃ a ∈ lifts p A P, mkLinear p A P a = mk p A G)
    {x : PointFilling P →₀ ℂ} (hx : ∀ a ∈ lifts p A P, pairWith p A a x = 0) :
    mkLinear p A P x = 0 := by
  obtain ⟨b, hb, hbx⟩ := exists_lift hlift (mkLinear p A P x)
  have hab : ∀ a ∈ lifts p A P, pairWith p A a b = 0 := fun a ha => by
    obtain ⟨Y, hY⟩ := exists_descent ha
    rw [← hY, hbx, hY, hx a ha]
  rw [← hbx]
  refine mkLinear_eq_zero_of_testEval hp hA fun t => ?_
  obtain ⟨G, rfl⟩ := reversedTest_surjective t
  obtain ⟨a, ha, haG⟩ := hlift G
  obtain ⟨Y, hY⟩ := exists_descent hb
  have h : pairWith p A b (Finsupp.single G 1) = 0 := by
    rw [← hY, mkLinear_single, one_smul, ← haG, hY, ← conj_pairWith hsymm, hab a ha, map_zero]
  rw [← conj_pairWith hsymm, map_eq_zero] at h
  simpa [pairWith] using h

end FurtherTheorems.IntegralForm

end
