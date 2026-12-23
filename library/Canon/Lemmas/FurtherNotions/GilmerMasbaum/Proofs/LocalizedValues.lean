/-
The invariants of closed 3-manifolds are integers with the prime inverted.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.EmptyLattice
import Canon.FurtherNotions.GilmerMasbaum.OddColours

/-!
# The values of the `SO(3)` theory lie in `O_p[1/p]`

The prime `p` is the product of the numbers `1 - μ` over the primitive `p`-th roots of unity `μ`, so
`h = 1 - ζ` is a unit of `O_p[1/p]`.  The invariant of a closed 3-manifold is a product of powers of
the unit `κ` of `O_p` and of multiples in `O_p` of `η`, and `η` is a unit of `O_p` over a power of
`h`.

## Main results

* `FurtherNotions.GilmerMasbaum.mem_localizedRing_of_isExtendedValue`.
-/

open scoped Manifold ContDiff
open BordismB WRT Polynomial

noncomputable section

namespace FurtherNotions.GilmerMasbaum

variable {p : ℕ} {A : ℂˣ} [hp : Fact p.Prime]

omit hp in
/-- The ring `O_p` lies in `O_p[1/p]`. -/
theorem integralRing_le_localizedRing : integralRing p A ≤ localizedRing p A := fun _ hx =>
  Subring.subset_closure (Set.mem_insert_of_mem _ hx)

/-- The number `h = 1 - ζ` is a unit of `O_p[1/p]`. -/
theorem inv_one_sub_sq_mem_localizedRing (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    (1 - (A : ℂ) ^ 2)⁻¹ ∈ localizedRing p A := by
  have hq : IsPrimitiveRoot ((A : ℂ) ^ 2) p := hA.pow (by have := hp.out.pos; omega) rfl
  have h1 : (p : ℂ) = ∏ μ ∈ primitiveRoots p ℂ, (1 - μ) := by
    rw [← eval_one_cyclotomic_prime (R := ℂ) (p := p), cyclotomic_eq_prod_X_sub_primitiveRoots hq,
      eval_prod]
    simp
  have hmem : (A : ℂ) ^ 2 ∈ primitiveRoots p ℂ := (mem_primitiveRoots hp.out.pos).2 hq
  rw [← Finset.mul_prod_erase _ _ hmem] at h1
  have h2 : (1 - (A : ℂ) ^ 2)⁻¹ =
      (∏ μ ∈ (primitiveRoots p ℂ).erase ((A : ℂ) ^ 2), (1 - μ)) * (p : ℂ)⁻¹ := by
    have h0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    rw [h1] at h0 ⊢
    rw [mul_inv_rev, mul_inv_cancel_left₀ (right_ne_zero_of_mul h0)]
  rw [h2]
  refine mul_mem (prod_mem fun μ hμ => sub_mem (one_mem _) (integralRing_le_localizedRing ?_))
    (Subring.subset_closure (Set.mem_insert _ _))
  obtain ⟨i, -, rfl⟩ := hq.eq_pow_of_pow_eq_one
    ((mem_primitiveRoots hp.out.pos).1 (Finset.mem_of_mem_erase hμ)).pow_eq_one
  exact pow_mem (sq_mem_integralRing hA) i

/-- **The invariants of closed 3-manifolds lie in `O_p[1/p]`.** -/
theorem mem_localizedRing_of_isExtendedValue (hp2 : p ≠ 2) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {E E' : ExtendedSurface} {M : ExtendedBordismB E E'}
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier} {z : ℂ}
    (hz : IsExtendedValue p A M L z) : z ∈ localizedRing p A := by
  have hAO := coe_mem_integralRing hp2 hA
  have hI : p % 4 = 1 → Complex.I ∈ integralRing p A := I_mem_integralRing
  have hO : ∀ x ∈ integralRing p A, x ∈ localizedRing p A := fun x hx =>
    integralRing_le_localizedRing hx
  obtain ⟨κ, hκ⟩ := KirbyColour.exists_unit_eq_kappa hp2 hA hAO hI
  obtain ⟨u, hu⟩ := KirbyColour.exists_unit_eq_eta_mul hp2 hA hAO hI
  have hη : eta p A ∈ localizedRing p A := by
    have hne : (1 - (A : ℂ) ^ 2) ^ ((p - 3) / 2) ≠ 0 := pow_ne_zero _ (sub_ne_zero.2
      ((hA.pow (by have := hp.out.pos; omega) rfl).ne_one hp.out.one_lt).symm)
    rw [eq_div_iff hne |>.2 hu.symm, div_eq_mul_inv, ← inv_pow]
    exact mul_mem (hO _ (u : integralRing p A).2) (pow_mem (inv_one_sub_sq_mem_localizedRing hA) _)
  obtain ⟨-, -, n, U, v, -, -, -, hval, rfl⟩ := hz
  refine mul_mem (hO _ (kappa_zpow_mem_integralRing hp2 hA _)) (prod_mem fun i _ => ?_)
  obtain ⟨oU, Λ, -, -, D, o, f, c, -, hv⟩ := hval i
  obtain ⟨x, hx, hxv⟩ := KirbyColour.exists_pairDiagramValue_eq_eta_mul hA hp2 hAO hI o f c
  rw [hv, hxv]
  exact mul_mem hη (hO _ hx)

end FurtherNotions.GilmerMasbaum
