/-
The Hermitian form of the SO(3) theory is integral on the lattice.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointFreeness
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.Pairing
import Canon.Lemmas.WRT.OddLevelRoots

/-!
# Integral values of the Hermitian form

The invariant of a connected closed 3-manifold is an integral multiple of that of the 3-sphere.  So
if the vectors of connected 3-manifolds are the vectors of integral combinations of connected ones
that pair to zero with the turnbacks, the Hermitian form is integral on the lattice which they
span.

## Main results

* `FurtherTheorems.IntegralForm.IsHermitianForm.apply_mem_integralRing`: the values on the lattice.
-/

open BordismB WRT WRT.PointStateSpace

noncomputable section

namespace FurtherTheorems.IntegralForm

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}

/-- The values of the form on combinations that pair to zero with all turnbacks. -/
private theorem IsHermitianForm.apply_mkLinear (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {B : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P →ₛₗ[starRingEnd ℂ] ℂ}
    (hB : IsHermitianForm p A P B) {a : PointFilling P →₀ ℂ} (ha : a ∈ lifts p A P)
    (x : PointFilling P →₀ ℂ) :
    B (mkLinear p A P x) (mkLinear p A P a) = sphereInv p A * pairWith p A a x := by
  obtain ⟨B₀, hB₀, rfl⟩ := hB
  have h₀ : B₀ (mkLinear p A P x) (mkLinear p A P a) = pairWith p A a x := by
    refine LinearMap.congr_fun (f := (B₀.flip (mkLinear p A P a)).comp (mkLinear p A P))
      (g := pairWith p A a) (Finsupp.lhom_ext fun F c => ?_) x
    have h := hB₀.2.2 a ((mem_lifts_iff hp hA).1 ha) F _ ((isPairingValue_iff hp hA F a _).2 rfl)
    rw [sum_smul_mk] at h
    rw [LinearMap.comp_apply, LinearMap.flip_apply, mkLinear_single, map_smul,
      LinearMap.smul_apply, h, pairWith_single, pairWith_single]
    simp only [smul_eq_mul]
    ring
  rw [LinearMap.smul_apply, LinearMap.smul_apply, h₀, smul_eq_mul]

/-- **The Hermitian form is integral on the lattice** if the vectors of connected 3-manifolds are
those of integral combinations of connected 3-manifolds that pair to zero with the turnbacks. -/
theorem IsHermitianForm.apply_mem_integralRing [Fact p.Prime] (hp2 : p ≠ 2)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) [Nonempty S.surface.carrier]
    (hconj : ∀ z ∈ integralRing p A, starRingEnd ℂ z ∈ integralRing p A)
    (hlift : ∀ G : PointFilling P, ConnectedSpace G.2.1.toBordismB.carrier →
      ∃ a ∈ lifts p A P, mkLinear p A P a = mk p A G ∧ ∀ F ∈ a.support,
        a F ∈ integralRing p A ∧ ConnectedSpace F.2.1.toBordismB.carrier)
    {B : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P →ₛₗ[starRingEnd ℂ] ℂ}
    (hB : IsHermitianForm p A P B) {x y : PointStateSpace p A P}
    (hx : x ∈ connectedLattice p A P) (hy : y ∈ connectedLattice p A P) :
    B x y ∈ integralRing p A := by
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hη : eta p A ≠ 0 := (eta_ne_zero_and_kappa_ne_zero
    ((Fact.out : p.Prime).odd_of_ne_two hp2) hp3 A (.inl hA)).1
  refine Submodule.span_induction (p := fun y _ => B x y ∈ integralRing p A) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨G, hG, rfl⟩
    obtain ⟨a, ha, haG, haF⟩ := hlift G hG
    refine Submodule.span_induction (p := fun x _ => B x (mk p A G) ∈ integralRing p A)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨F, hF, rfl⟩
      rw [← haG, show mk p A F = mkLinear p A P (Finsupp.single F 1) by
        rw [mkLinear_single, one_smul], hB.apply_mkLinear hp3 hA ha, sphereInv, pairWith_single,
        one_mul, Finsupp.sum, Finset.mul_sum]
      refine Subring.sum_mem _ fun F' hF' => ?_
      obtain ⟨h1, h2⟩ := haF F' hF'
      obtain ⟨o, ho, h⟩ := F.exists_testValue_eq_eta_mul hp2 hA hF (reversedTest F') h2
      rw [h, mul_left_comm (starRingEnd ℂ _), inv_mul_cancel_left₀ hη]
      exact mul_mem (hconj _ h1) ho
    · rw [map_zero, LinearMap.zero_apply]
      exact zero_mem _
    · intro x x' _ _ h h'
      rw [map_add, LinearMap.add_apply]
      exact add_mem h h'
    · intro c x _ h
      rw [show c • x = (c : ℂ) • x from rfl, map_smul, LinearMap.smul_apply]
      exact mul_mem c.2 h
  · rw [map_zero]
    exact zero_mem _
  · intro y y' _ _ h h'
    rw [map_add]
    exact add_mem h h'
  · intro c y _ h
    rw [show c • y = (c : ℂ) • y from rfl, map_smulₛₗ]
    exact mul_mem (hconj _ c.2) h

end FurtherTheorems.IntegralForm

end
