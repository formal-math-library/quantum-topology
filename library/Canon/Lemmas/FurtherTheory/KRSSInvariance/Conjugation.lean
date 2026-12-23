import Canon.Lemmas.FurtherTheory.KRSSInvariance.BaseStrand
import Canon.Lemmas.FurtherTheory.KRSSInvariance.ColouredValue
import Canon.Lemmas.Braid.KnotBraid

/-!
# Conjugation by every braid

The value of a braid whose closure is a knot is the same for all its conjugates. Conjugation by
crossings away from the first strand keeps it by the trace at the base block. For the full twist
of the first two strands a stabilisation makes room to carry the twist round the last strand, so
by the commutation of the element of Jucys and Murphy it is kept too, and the two kinds generate
the braids that fix the first strand; powers of the braid itself reach all others.

## Main results

* `FurtherTheory.braidValue_conj`.
-/

noncomputable section

namespace FurtherTheory

open Soergel KnotsQuivers Braid Braid.BraidGroup FoamCat

variable {K : (l : ℕ) → BimoduleComplex ℚ l} {r n : ℕ}

/-- The braids conjugation by which keeps the value of every braid that closes to a knot. -/
def valueStabiliser (K : (l : ℕ) → BimoduleComplex ℚ l) (r n : ℕ) : Subgroup (BraidGroup n) where
  carrier := {g | ∀ β, IsCyclicBraid β → braidValue K r (g * β * g⁻¹) = braidValue K r β}
  one_mem' β _ := by rw [one_mul, inv_one, mul_one]
  mul_mem' {g g'} hg hg' β hβ := by
    rw [mul_inv_rev, show g * g' * β * (g'⁻¹ * g⁻¹) = g * (g' * β * g'⁻¹) * g⁻¹ by group,
      hg _ (hβ.conj g'), hg' β hβ]
  inv_mem' {g} hg β hβ := by
    have h := hg _ (hβ.conj g⁻¹)
    rw [show g * (g⁻¹ * β * g⁻¹⁻¹) * g⁻¹ = β by group] at h
    exact h.symm

/-- Stabilising a cyclic braid inside the word gives a cyclic braid. -/
theorem isCyclicBraid_stabilisation {m : ℕ} (β γ : BraidGroup (m + 1))
    (h : IsCyclicBraid (β * γ)) :
    IsCyclicBraid (inclSucc (m + 1) β * σNat (m + 2) m * inclSucc (m + 1) γ) := by
  have h' : IsCyclicBraid (γ * β) := by simpa [mul_assoc] using h.conj γ
  obtain ⟨h₁, h₂, h₃⟩ := toPerm_inclSucc_mul_adjSwap (γ * β) (Fin.last m) rfl
  have hs : IsCyclicBraid (inclSucc (m + 1) (γ * β) * σNat (m + 2) m) := by
    rw [IsCyclicBraid, map_mul, σNat_of_lt (show m < m + 2 - 1 by omega), toPerm_σ]
    exact (Equiv.Perm.forall_sameCycle_iff_of_insert_last h₁ h₂ h₃).mpr h'
  have := hs.conj (inclSucc (m + 1) γ)⁻¹
  rwa [map_mul, show (inclSucc (m + 1) γ)⁻¹ *
      (inclSucc (m + 1) γ * inclSucc (m + 1) β * σNat (m + 2) m) * (inclSucc (m + 1) γ)⁻¹⁻¹ =
        inclSucc (m + 1) β * σNat (m + 2) m * inclSucc (m + 1) γ by group] at this

/-- Conjugating by crossings away from the first strand keeps the values. -/
theorem braidValue_conj_of_mem_awaySubgroup (hK : IsSymmetrizerFamily K) (hr : 1 ≤ r)
    {g : BraidGroup n} (hg : g ∈ awaySubgroup n) : g ∈ valueStabiliser K r n := by
  suffices h : awaySubgroup n ≤ valueStabiliser K r n from h hg
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨i, hi, rfl⟩
  rcases lt_or_ge i (n - 1) with hin | hin
  · intro β _
    obtain ⟨w, rfl⟩ := exists_mk_mk β
    set v : List (Fin (n - 1) × Bool) := [(⟨i, hin⟩, true)]
    have hv : σNat n i = mk n (FreeGroup.mk v) := σNat_of_lt hin
    rw [hv, ← map_inv, FreeGroup.inv_mk, ← map_mul, ← map_mul, FreeGroup.mul_mk, FreeGroup.mul_mk]
    refine (braidValue_mk K r _).trans (Eq.trans ?_ (braidValue_mk K r _).symm)
    refine finsum_congr fun x => ?_
    obtain ⟨e⟩ := reducedBlockHomology_equiv_of_conj hr hK v w
      (fun y hy => by rw [List.mem_singleton.1 hy]; exact hi) x.1 x.2.1 x.2.2
    have hexp : exponentSum n (mk n (FreeGroup.mk (v ++ w ++ FreeGroup.invRev v))) =
        exponentSum n (mk n (FreeGroup.mk w)) := by
      simp only [← FreeGroup.mul_mk, map_mul, ← FreeGroup.inv_mk, map_inv]
      exact mul_inv_cancel_comm _ _
    rw [e.finrank_eq, hexp]
  · rw [σNat_of_le hin]
    exact one_mem _

/-- The value is kept under conjugation by the full twist of the first two strands. -/
theorem σNat_zero_sq_mem_valueStabiliser (hK : IsSymmetrizerFamily K) (hr : 1 ≤ r) :
    σNat n 0 ^ 2 ∈ valueStabiliser K r n := by
  rcases lt_or_ge 0 (n - 1) with hn | hn
  swap
  · rw [σNat_of_le hn, one_pow]
    exact one_mem _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨c, hc, L, hL, hdec⟩ := exists_murphy_eq (n := m + 2) m
  have hH := fun {g : BraidGroup (m + 2)} (hg : g ∈ awaySubgroup (m + 2)) =>
    braidValue_conj_of_mem_awaySubgroup hK hr hg
  set A := c * σNat (m + 2) 0 ^ 2 * c⁻¹ with hA
  suffices h : A⁻¹ ∈ valueStabiliser K r (m + 2) by
    have := mul_mem (mul_mem (inv_mem (hH hc)) (inv_mem h)) (hH hc)
    rwa [show c⁻¹ * A⁻¹⁻¹ * c = σNat (m + 2) 0 ^ 2 by rw [hA]; group] at this
  intro w hw
  set ι := inclSucc (m + 2)
  set S := σNat (m + 3) (m + 1)
  have hS : S ∈ awaySubgroup (m + 3) := σNat_mem_awaySubgroup (Nat.succ_pos m)
  have hL' : S * ι L * S ∈ valueStabiliser K r (m + 3) :=
    braidValue_conj_of_mem_awaySubgroup hK hr
      (mul_mem (mul_mem hS (inclSucc_mem_awaySubgroup hL)) hS)
  set J' := murphy (m + 2) (m + 1)
  set J := murphy (m + 3) (m + 2)
  have hJ : J = S * ι J' * S := by
    show S * murphy (m + 3) (m + 1) * S = _
    rw [inclSucc_murphy (n := m + 2) (by omega)]
  have hcomm := murphy_mul_inclSucc (n := m + 2)
  have hstab := fun β γ (h : IsCyclicBraid (β * γ)) =>
    braidValue_stabilisation (m := m + 1) hK hr β γ h true
  simp only [if_true] at hstab
  rw [inv_inv]
  have hcyc : IsCyclicBraid (A⁻¹ * w * A) := by simpa using hw.conj A⁻¹
  rw [← hstab (A⁻¹ * w) A hcyc]
  have hbig : IsCyclicBraid (J' * (J'⁻¹ * w)) := by rwa [mul_inv_cancel_left]
  refine Eq.trans ?_ ((hstab J' (J'⁻¹ * w) hbig).trans (by rw [mul_inv_cancel_left]))
  have hdecS : J = S * ι A * S⁻¹ * (S * ι L * S) := by
    rw [hJ, show J' = A * L from hdec, map_mul]
    group
  have hJw : J * ι w = ι w * J := hcomm w
  have hJJ : J * ι J' = ι J' * J := hcomm J'
  have hswap : J⁻¹ * S * J = ι J' * S * (ι J')⁻¹ := by
    have hsq : ι J' * S * ι J' * S = S * ι J' * S * ι J' := by
      rw [hJ] at hJJ
      simpa only [mul_assoc] using hJJ.symm
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    refine Eq.symm ?_
    calc J * (ι J' * S * (ι J')⁻¹) = S * (ι J' * S * ι J' * S) * (ι J')⁻¹ := by rw [hJ]; group
      _ = S * (S * ι J' * S * ι J') * (ι J')⁻¹ := by rw [hsq]
      _ = S * J := by rw [hJ]; group
  have key : ι (A⁻¹ * w) * S * ι A =
      S⁻¹ * ((S * ι L * S) * (ι J' * S * ι (J'⁻¹ * w)) * (S * ι L * S)⁻¹) * S⁻¹⁻¹ := by
    rw [show ι J' * S * ι (J'⁻¹ * w) = J⁻¹ * S * J * ι w by rw [hswap, map_mul, map_inv]; group]
    rw [mul_assoc (J⁻¹ * S) J, hJw, hdecS, map_mul, map_inv]
    group
  have hSinv : S⁻¹ ∈ valueStabiliser K r (m + 3) :=
    inv_mem (braidValue_conj_of_mem_awaySubgroup hK hr hS)
  have hc' : IsCyclicBraid (ι J' * S * ι (J'⁻¹ * w)) := by
    exact isCyclicBraid_stabilisation J' (J'⁻¹ * w) hbig
  rw [key, hSinv _ (hc'.conj _), hL' _ hc']

/-- **Conjugation by every braid keeps the value.** -/
theorem braidValue_conj (hK : IsSymmetrizerFamily K) (hr : 1 ≤ r) {β : BraidGroup n}
    (hβ : IsCyclicBraid β) (g : BraidGroup n) :
    braidValue K r (g * β * g⁻¹) = braidValue K r β := by
  have hle : baseSubgroup n ≤ valueStabiliser K r n :=
    sup_le (fun _ hx => braidValue_conj_of_mem_awaySubgroup hK hr hx)
      ((Subgroup.closure_le _).2 fun _ hx => by
        rw [Set.mem_singleton_iff.1 hx]
        exact σNat_zero_sq_mem_valueStabiliser hK hr)
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain rfl : g = 1 := by
      obtain ⟨w, rfl⟩ := exists_mk_mk g
      rw [show w = [] from List.eq_nil_iff_forall_not_mem.mpr fun x => x.1.elim0]
      exact map_one _
    rw [one_mul, inv_one, mul_one]
  set p : Fin n := ⟨0, hn⟩
  obtain ⟨t, ht⟩ := (hβ p ((toPerm n g)⁻¹ p)).exists_nat_pow_eq
  have hg : toPerm n (g * β ^ t) p = p := by
    rw [map_mul, map_pow, Equiv.Perm.mul_apply, ht, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  have h := hle (mem_baseSubgroup_of_toPerm rfl hg) β hβ
  rwa [show g * β ^ t * β * (g * β ^ t)⁻¹ = g * β * g⁻¹ by group] at h

end FurtherTheory
