import Canon.Lemmas.KhovanovRozansky.Rasmussen.KoszulIdentities

/-!
# Koszul factorizations of the potential zero, by exterior degree

On the exterior algebra on a finite ordered set over a commutative ring, written by coefficients,
the contraction with a covector `b` lowers the exterior degree by one and the exterior
multiplication by a vector `a` raises it by one. When the pairing of `a` and `b` vanishes their
sum squares to zero: it is the differential of the Koszul factorization of the potential zero.
An induction on the lowest exterior degree of a cycle shows that a submodule in which the
contraction is acyclic is acyclic for the sum.

## Main definitions

* `KhovanovRozansky.Rasmussen.cardPart`: the part of an exterior degree.

## Main results

* `KhovanovRozansky.Rasmussen.contract_cardPart`, `KhovanovRozansky.Rasmussen.wedge_cardPart`:
  the contraction lowers the exterior degree and the exterior multiplication raises it.
* `KhovanovRozansky.Rasmussen.exists_contract_add_wedge_eq`: a cycle of the sum in a submodule
  that is acyclic for the contraction is the image under the sum of an element of the submodule.
-/

namespace KhovanovRozansky
namespace Rasmussen

section CardPart

variable {ι : Type*} {A : Type*} [CommRing A]

/-- The part of exterior degree `c` of a family of coefficients on the subsets of `ι`: the
coefficients at the sets of `c` elements, and zero at the other sets. -/
def cardPart (c : ℕ) : (Finset ι → A) →ₗ[A] (Finset ι → A) :=
  LinearMap.pi fun J => if J.card = c then LinearMap.proj J else 0

/-- The coefficients of the part of exterior degree `c`. -/
theorem cardPart_apply (c : ℕ) (z : Finset ι → A) (J : Finset ι) :
    cardPart c z J = if J.card = c then z J else 0 := by
  unfold cardPart
  rw [LinearMap.pi_apply]
  split_ifs <;> rfl

/-- The part of exterior degree `c` of a family in the kernel of the projection lies in the
kernel. -/
theorem cardPart_mem_kerProj {S : Finset ι} {I : Ideal A} (c : ℕ) {z : Finset ι → A}
    (hz : z ∈ kerProj S I) : cardPart c z ∈ kerProj S I := by
  intro J hJ
  rw [cardPart_apply]
  split_ifs
  · exact hz J hJ
  · exact I.zero_mem

variable [LinearOrder ι]

/-- The exterior multiplication by a vector preserves the kernel of the projection. -/
theorem wedge_mem_kerProj (a : ι → A) {S : Finset ι} {I : Ideal A} {z : Finset ι → A}
    (hz : z ∈ kerProj S I) : wedge a z ∈ kerProj S I := by
  intro J hJ
  rw [wedge_apply]
  refine I.sum_mem fun r _ => I.mul_mem_left _ (hz _ ?_)
  exact Finset.disjoint_of_subset_left (Finset.erase_subset r J) hJ

/-- The exterior multiplication by a vector raises the exterior degree by one. -/
theorem wedge_cardPart (a : ι → A) (c : ℕ) (z : Finset ι → A) :
    wedge a (cardPart c z) = cardPart (c + 1) (wedge a z) := by
  funext J
  rw [wedge_apply, cardPart_apply]
  by_cases hJ : J.card = c + 1
  · rw [if_pos hJ, wedge_apply]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [cardPart_apply, if_pos (by rw [Finset.card_erase_of_mem hr, hJ]; rfl)]
  · rw [if_neg hJ]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [cardPart_apply, if_neg, mul_zero]
    intro h
    rw [Finset.card_erase_of_mem hr] at h
    have := Finset.card_pos.2 ⟨r, hr⟩
    omega

variable [Fintype ι]

/-- The contraction with a covector lowers the exterior degree by one. -/
theorem contract_cardPart (b : ι → A) (c : ℕ) (z : Finset ι → A) :
    contract b (cardPart (c + 1) z) = cardPart c (contract b z) := by
  funext J
  rw [contract_coeff, cardPart_apply]
  by_cases hJ : J.card = c
  · rw [if_pos hJ, contract_coeff]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [cardPart_apply, if_pos
      (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hr), hJ])]
  · rw [if_neg hJ]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [cardPart_apply, if_neg, mul_zero]
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hr)]
    omega

/-- The contraction with a covector vanishes on the part of exterior degree `0`. -/
theorem contract_cardPart_zero (b : ι → A) (z : Finset ι → A) :
    contract b (cardPart 0 z) = 0 := by
  funext J
  rw [contract_coeff]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [cardPart_apply, if_neg, mul_zero]
  rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hr)]
  omega

/-- **A Koszul factorization of the potential zero is acyclic where its contraction is.** Let
`a` and `b` be a vector and a covector whose pairing vanishes, so that the sum of the
contraction with `b` and of the exterior multiplication by `a` squares to zero, and let `K` be
a submodule of the exterior algebra that contains the parts of every exterior degree of its
elements, is preserved by the exterior multiplication by `a`, and in which every cycle of the
contraction with `b` is the contraction of an element of `K`. Then every cycle in `K` of the
sum is the image under the sum of an element of `K`. -/
theorem exists_contract_add_wedge_eq (a b : ι → A) (hab : ∑ r, a r * b r = 0)
    (K : Submodule A (Finset ι → A)) (hK : ∀ c, ∀ z ∈ K, cardPart c z ∈ K)
    (hwK : ∀ z ∈ K, wedge a z ∈ K)
    (hacyc : ∀ z ∈ K, contract b z = 0 → ∃ u ∈ K, contract b u = z)
    {z : Finset ι → A} (hz : z ∈ K) (hd : contract b z + wedge a z = 0) :
    ∃ u ∈ K, contract b u + wedge a u = z := by
  have hsq : ∀ u : Finset ι → A,
      contract b (contract b u + wedge a u) + wedge a (contract b u + wedge a u) = 0 := by
    intro u
    have h1 := LinearMap.congr_fun (contract_comp_wedge_add a b) u
    have h2 := LinearMap.congr_fun (wedge_comp_wedge a) u
    rw [hab, zero_smul] at h1
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2
    rw [map_add, map_add, contract_contract, h2, zero_add, add_zero]
    exact h1
  have key : ∀ k c : ℕ, c + k = Fintype.card ι + 1 → ∀ z ∈ K,
      (∀ J : Finset ι, J.card < c → z J = 0) → contract b z + wedge a z = 0 →
        ∃ u ∈ K, contract b u + wedge a u = z := by
    intro k
    induction k with
    | zero =>
      intro c hc z _ hvan _
      refine ⟨0, K.zero_mem, ?_⟩
      rw [map_zero, map_zero, add_zero]
      funext J
      have := Finset.card_le_univ J
      rw [hvan J (by omega), Pi.zero_apply]
    | succ k ih =>
      intro c hc z hz hvan hd
      have hw0 : ∀ J : Finset ι, J.card ≤ c → wedge a z J = 0 := by
        intro J hJ
        rw [wedge_apply]
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [hvan _ (by
          rw [Finset.card_erase_of_mem hr]
          have := Finset.card_pos.2 ⟨r, hr⟩
          omega), mul_zero]
      have hcyc : contract b (cardPart c z) = 0 := by
        cases c with
        | zero => exact contract_cardPart_zero b z
        | succ c =>
          rw [contract_cardPart]
          funext J
          rw [cardPart_apply, Pi.zero_apply]
          split_ifs with hJ
          · have h := congrFun hd J
            rw [Pi.add_apply, hw0 J (by omega), add_zero] at h
            exact h
          · rfl
      obtain ⟨u₀, hu₀, hu₀d⟩ := hacyc _ (hK c z hz) hcyc
      have hu : cardPart (c + 1) u₀ ∈ K := hK _ _ hu₀
      have hud : contract b (cardPart (c + 1) u₀) = cardPart c z := by
        rw [contract_cardPart, hu₀d]
        funext J
        rw [cardPart_apply, cardPart_apply]
        split_ifs <;> rfl
      have hz' : z - (contract b (cardPart (c + 1) u₀) + wedge a (cardPart (c + 1) u₀)) ∈ K :=
        K.sub_mem hz (K.add_mem (hud ▸ hK c z hz) (hwK _ hu))
      obtain ⟨u', hu', hu'd⟩ := ih (c + 1) (by omega) _ hz' (by
        intro J hJ
        have h2 : cardPart (c + 1 + 1) (wedge a u₀) J = 0 := by
          rw [cardPart_apply, if_neg (by omega)]
        rw [Pi.sub_apply, Pi.add_apply, hud, wedge_cardPart, h2, add_zero, cardPart_apply]
        split_ifs with h
        · exact sub_self _
        · rw [sub_zero]
          exact hvan J (by omega)) (by
        rw [map_sub, map_sub, sub_add_sub_comm, hd, hsq, sub_zero])
      exact ⟨cardPart (c + 1) u₀ + u', K.add_mem hu hu', by
        rw [map_add, map_add, add_add_add_comm, hu'd, add_sub_cancel]⟩
  exact key (Fintype.card ι + 1) 0 (by omega) z hz (fun J hJ => absurd hJ (Nat.not_lt_zero _)) hd

end CardPart

end Rasmussen
end KhovanovRozansky
