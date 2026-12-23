import Canon.Lemmas.KhovanovRozansky.Rasmussen.KoszulProjection
import Mathlib.Tactic.LinearCombination

/-!
# Koszul identities on the exterior algebra, by coefficients

The exterior multiplication `wedge a` by a vector and the contraction `contract b` with a
covector, on the families of coefficients indexed by the subsets of a finite ordered set.

## Main results

* `KhovanovRozansky.Rasmussen.wedge_comp_wedge`: the exterior multiplication squares to zero.
* `KhovanovRozansky.Rasmussen.contract_comp_contract`: the contraction squares to zero.
* `KhovanovRozansky.Rasmussen.contract_comp_wedge_add`: the anticommutator of the contraction
  with `b` and the exterior multiplication by `a` is the multiplication by `∑ r, a r * b r`.
-/

namespace KhovanovRozansky
namespace Rasmussen

section KoszulIdentities

variable {ι : Type*} [LinearOrder ι] {A : Type*} [CommRing A]

/-- The coefficients of a wedge product. -/
theorem wedge_apply (a : ι → A) (z : Finset ι → A) (I : Finset ι) :
    wedge a z I = ∑ r ∈ I, koszulSign r I * a r * z (I.erase r) := by
  simp [wedge]

/-- Removing an element that precedes `r` changes the sign of `r`. -/
theorem koszulSign_erase_of_lt {r s : ι} {I : Finset ι} (hs : s ∈ I) (h : s < r) :
    (koszulSign r (I.erase s) : A) = -koszulSign r I := by
  unfold koszulSign
  have hmem : s ∈ I.filter (· < r) := Finset.mem_filter.2 ⟨hs, h⟩
  rw [Finset.filter_erase, ← Finset.card_erase_add_one hmem, pow_succ]
  ring

/-- Removing an element that does not precede `r` keeps the sign of `r`. -/
theorem koszulSign_erase_of_not_lt {r s : ι} {I : Finset ι} (h : ¬ s < r) :
    (koszulSign r (I.erase s) : A) = koszulSign r I := by
  unfold koszulSign
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
  exact fun hmem => h (Finset.mem_filter.1 hmem).2

/-- Adding a new element that precedes `r` changes the sign of `r`. -/
theorem koszulSign_insert_of_lt {r s : ι} {I : Finset ι} (hs : s ∉ I) (h : s < r) :
    (koszulSign r (insert s I) : A) = -koszulSign r I := by
  unfold koszulSign
  have hmem : s ∉ I.filter (· < r) := fun hm => hs (Finset.mem_filter.1 hm).1
  rw [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem hmem, pow_succ]
  ring

/-- Adding an element that does not precede `r` keeps the sign of `r`. -/
theorem koszulSign_insert_of_not_lt {r s : ι} {I : Finset ι} (h : ¬ s < r) :
    (koszulSign r (insert s I) : A) = koszulSign r I := by
  unfold koszulSign
  rw [Finset.filter_insert, if_neg h]

/-- Two elements of a set can be removed in either order, with opposite signs. -/
theorem koszulSign_erase_erase {r s : ι} {I : Finset ι} (hr : r ∈ I) (hs : s ∈ I) (h : r ≠ s) :
    (koszulSign r I * koszulSign s (I.erase r) + koszulSign s I * koszulSign r (I.erase s) : A)
      = 0 := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [koszulSign_erase_of_lt hr h', koszulSign_erase_of_not_lt (not_lt.2 h'.le)]
    ring
  · rw [koszulSign_erase_of_not_lt (not_lt.2 h'.le), koszulSign_erase_of_lt hs h']
    ring

/-- Two new elements can be added to a set in either order, with opposite signs. -/
theorem koszulSign_insert_insert {r s : ι} {I : Finset ι} (hr : r ∉ I) (hs : s ∉ I)
    (h : r ≠ s) :
    (koszulSign r I * koszulSign s (insert r I) + koszulSign s I * koszulSign r (insert s I) : A)
      = 0 := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [koszulSign_insert_of_lt hr h', koszulSign_insert_of_not_lt (not_lt.2 h'.le)]
    ring
  · rw [koszulSign_insert_of_not_lt (not_lt.2 h'.le), koszulSign_insert_of_lt hs h']
    ring

/-- Adding a new element and removing an old one can be done in either order, with opposite
signs. -/
theorem koszulSign_insert_erase {r s : ι} {I : Finset ι} (hr : r ∉ I) (hs : s ∈ I) :
    (koszulSign r I * koszulSign s (insert r I) + koszulSign s I * koszulSign r (I.erase s) : A)
      = 0 := by
  have h : r ≠ s := fun h => hr (h ▸ hs)
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [koszulSign_insert_of_lt hr h', koszulSign_erase_of_not_lt (not_lt.2 h'.le)]
    ring
  · rw [koszulSign_insert_of_not_lt (not_lt.2 h'.le), koszulSign_erase_of_lt hs h']
    ring

/-- A double sum over the ordered pairs of distinct elements of a finite set vanishes when the
terms of the two orders of every pair cancel. -/
theorem sum_sum_erase_eq_zero (I : Finset ι) (T : ι → ι → A)
    (h : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → T r s + T s r = 0) :
    ∑ r ∈ I, ∑ s ∈ I.erase r, T r s = 0 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨r, s⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    exact h r hx.1 s hx.2.2 (Ne.symm hx.2.1)
  · rintro ⟨r, s⟩ hx _ heq
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    exact hx.2.1 heq.1
  · rintro ⟨r, s⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx ⊢
    exact ⟨hx.2.2, Ne.symm hx.2.1, hx.1⟩
  · rintro ⟨r, s⟩ _
    rfl

/-- Exterior multiplication by a vector squares to zero. -/
theorem wedge_comp_wedge (a : ι → A) : wedge a ∘ₗ wedge a = 0 := by
  refine LinearMap.ext fun z => funext fun I => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, wedge_apply,
    Finset.mul_sum]
  refine sum_sum_erase_eq_zero I _ fun r hr s hs hrs => ?_
  have h1 := koszulSign_erase_erase (A := A) hr hs hrs
  rw [Finset.erase_right_comm (a := s) (b := r)]
  linear_combination a r * a s * z ((I.erase r).erase s) * h1

/-- Contraction with a covector squares to zero. -/
theorem contract_comp_contract [Fintype ι] (b : ι → A) : contract b ∘ₗ contract b = 0 := by
  refine LinearMap.ext fun z => funext fun I => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, contract_coeff,
    Finset.mul_sum, Finset.compl_insert]
  refine sum_sum_erase_eq_zero Iᶜ _ fun r hr s hs hrs => ?_
  have h1 := koszulSign_insert_insert (A := A) (Finset.mem_compl.1 hr) (Finset.mem_compl.1 hs)
    hrs
  rw [Finset.insert_comm s r I]
  linear_combination b r * b s * z (insert r (insert s I)) * h1

/-- Contraction with a covector is an antiderivation of the exterior product: its
anticommutator with exterior multiplication by a vector is multiplication by the pairing of the
covector with the vector. -/
theorem contract_comp_wedge_add [Fintype ι] (a b : ι → A) :
    contract b ∘ₗ wedge a + wedge a ∘ₗ contract b = (∑ r, a r * b r) • LinearMap.id := by
  refine LinearMap.ext fun z => funext fun I => ?_
  have key1 : ∀ r ∈ Iᶜ, wedge a z (insert r I) = koszulSign r I * a r * z I +
      ∑ s ∈ I, koszulSign s (insert r I) * a s * z (insert r (I.erase s)) := by
    intro r hr
    have hr' : r ∉ I := Finset.mem_compl.1 hr
    rw [wedge_apply, Finset.sum_insert hr', koszulSign_insert_of_not_lt (lt_irrefl r),
      Finset.erase_insert hr']
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.erase_insert_of_ne (by rintro rfl; exact hr' hs)]
  have key2 : ∀ s ∈ I, contract b z (I.erase s) = koszulSign s I * b s * z I +
      ∑ r ∈ Iᶜ, koszulSign r (I.erase s) * b r * z (insert r (I.erase s)) := by
    intro s hs
    have hs' : s ∉ Iᶜ := fun h => Finset.mem_compl.1 h hs
    rw [contract_coeff, Finset.compl_erase, Finset.sum_insert hs',
      koszulSign_erase_of_not_lt (lt_irrefl s), Finset.insert_erase hs]
  have hA : ∑ r ∈ Iᶜ, koszulSign r I * b r * (koszulSign r I * a r * z I) =
      (∑ r ∈ Iᶜ, a r * b r) * z I := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    linear_combination (a r * b r * z I) * koszulSign_sq (A := A) r I
  have hB : ∑ s ∈ I, koszulSign s I * a s * (koszulSign s I * b s * z I) =
      (∑ s ∈ I, a s * b s) * z I := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    linear_combination (a s * b s * z I) * koszulSign_sq (A := A) s I
  have hC : ∑ r ∈ Iᶜ, koszulSign r I * b r *
        ∑ s ∈ I, koszulSign s (insert r I) * a s * z (insert r (I.erase s)) +
      ∑ s ∈ I, koszulSign s I * a s *
        ∑ r ∈ Iᶜ, koszulSign r (I.erase s) * b r * z (insert r (I.erase s)) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := I) (t := Iᶜ), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s hs => ?_
    have h1 := koszulSign_insert_erase (A := A) (Finset.mem_compl.1 hr) hs
    linear_combination a s * b r * z (insert r (I.erase s)) * h1
  have hsum : (∑ r ∈ Iᶜ, a r * b r) + ∑ s ∈ I, a s * b s = ∑ r, a r * b r :=
    Finset.sum_compl_add_sum I fun r => a r * b r
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
  have e1 : contract b (wedge a z) I = ∑ r ∈ Iᶜ, koszulSign r I * b r *
      (koszulSign r I * a r * z I +
        ∑ s ∈ I, koszulSign s (insert r I) * a s * z (insert r (I.erase s))) := by
    rw [contract_coeff]
    exact Finset.sum_congr rfl fun r hr => by rw [key1 r hr]
  have e2 : wedge a (contract b z) I = ∑ s ∈ I, koszulSign s I * a s *
      (koszulSign s I * b s * z I +
        ∑ r ∈ Iᶜ, koszulSign r (I.erase s) * b r * z (insert r (I.erase s))) := by
    rw [wedge_apply]
    exact Finset.sum_congr rfl fun s hs => by rw [key2 s hs]
  rw [e1, e2]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hA, hB, ← hsum]
  linear_combination hC

end KoszulIdentities

end Rasmussen
end KhovanovRozansky
