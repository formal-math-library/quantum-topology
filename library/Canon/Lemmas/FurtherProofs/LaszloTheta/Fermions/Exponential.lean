/-
Exponentials of root loops on the forms on frames.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.Module

/-!
# Exponentials of root loops on frames

The powers of a root loop on the forms on frames are sums over the sets of vectors of the frame to
which the loop is applied. So the exponential of the loop evaluates a form on the frame whose
vectors, up to some power, are moved by the transvection.

## Main definitions

* `LaszloTheta.rootMap`: the loop `a sᵖ Eᵢⱼ` on the `r × N` matrices.

## Main results

* `LaszloTheta.frameAction_pow_apply`: the powers of a root loop.
* `LaszloTheta.sum_frameAction_pow`: the exponential of a root loop.
-/

noncomputable section

open Function

namespace LaszloTheta

variable {N r : ℕ}

/-- The loop `a sᵖ Eᵢⱼ` on the `r × N` matrices of Laurent series. -/
def rootMap (r : ℕ) (i j : Fin N) (p : ℤ) (a : ℂ) :
    (Fin r × Fin N → LaurentSeries ℂ) →ₗ[ℂ] (Fin r × Fin N → LaurentSeries ℂ) :=
  rowsMul r (Matrix.single i j (HahnSeries.single p a))

theorem rootMap_apply (i j : Fin N) (p : ℤ) (a : ℂ) (v : Fin r × Fin N → LaurentSeries ℂ)
    (k : Fin r × Fin N) :
    rootMap r i j p a v k = if k.2 = i then HahnSeries.single p a * v (k.1, j) else 0 := by
  rw [rootMap, rowsMul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single j, h, Matrix.single_apply_same]
    · intro l _ hl
      rw [Matrix.single_apply_of_col_ne _ _ hl.symm, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun l _ => by
      rw [Matrix.single_apply_of_row_ne (Ne.symm h), zero_mul]

theorem rootMap_rootMap {i j : Fin N} (hij : i ≠ j) (p : ℤ) (a : ℂ)
    (v : Fin r × Fin N → LaurentSeries ℂ) : rootMap r i j p a (rootMap r i j p a v) = 0 := by
  funext k
  rw [rootMap_apply, rootMap_apply, if_neg hij.symm, mul_zero, ite_self]
  rfl

theorem isLoopMap_rootMap {i j : Fin N} (hij : i ≠ j) (p : ℤ) (a : ℂ) :
    IsLoopMap p.natAbs (rootMap r i j p a) := by
  refine isLoopMap_rowsMul (fun k l m hm => ?_) ?_
  · rw [Matrix.single_apply]
    split_ifs
    · exact HahnSeries.coeff_single_of_ne (by omega)
    · rfl
  · rw [Matrix.trace_single_eq_of_ne _ _ _ hij]
    rfl

/-- The root loop on the standard vectors of the other columns. -/
theorem rootMap_standardFrame_of_ne {i j : Fin N} {p : ℤ} {a : ℂ} {l : ℕ × (Fin r × Fin N)}
    (hl : l.2.2 ≠ j) : rootMap r i j p a (standardFrame l) = 0 := by
  funext k
  rw [rootMap_apply, standardFrame, Pi.single_eq_of_ne fun h => hl (Prod.ext_iff.1 h).2.symm,
    mul_zero, ite_self]
  rfl

/-- The root loop on the standard vectors. -/
theorem rootMap_standardFrame {i j : Fin N} {p : ℤ} {a : ℂ} {k k' : ℕ} (hk : (k' : ℤ) = p + k)
    (d : Fin r) : rootMap r i j p a (standardFrame (k, d, j)) = a • standardFrame (k', d, i) := by
  funext l
  rw [rootMap_apply, standardFrame, Pi.smul_apply, standardFrame, Pi.single_apply, Pi.single_apply]
  by_cases h1 : l.2 = i <;> by_cases h2 : l.1 = d
  · rw [if_pos h1, if_pos (by rw [h2]), if_pos (Prod.ext h2 h1), HahnSeries.single_mul_single, hk,
      mul_one]
    ext m
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  · rw [if_pos h1, if_neg fun h => h2 (Prod.ext_iff.1 h).1, if_neg fun h => h2 (Prod.ext_iff.1 h).1,
      mul_zero, smul_zero]
  · rw [if_neg h1, if_neg fun h => h1 (Prod.ext_iff.1 h).2, smul_zero]
  · rw [if_neg h1, if_neg fun h => h1 (Prod.ext_iff.1 h).2, smul_zero]

/-- Far out a form vanishes when the root loop is applied. -/
theorem piecewise_eq_zero {i j : Fin N} (hij : i ≠ j) {p : ℤ} {a : ℂ}
    (α : (Fin r × Fin N → LaurentSeries ℂ) [⋀^ℕ × (Fin r × Fin N)]→ₗ[ℂ] ℂ)
    {u : ℕ × (Fin r × Fin N) → Fin r × Fin N → LaurentSeries ℂ} {n : ℕ} (hu : IsStandardFrom n u)
    {S : Finset (ℕ × (Fin r × Fin N))} {l : ℕ × (Fin r × Fin N)} (hl : l ∈ S) (hn : n ≤ l.1)
    (hp : n ≤ p + l.1) : α (S.piecewise (fun k => rootMap r i j p a (u k)) u) = 0 := by
  obtain ⟨k, d, c⟩ := l
  have hval : S.piecewise (fun k => rootMap r i j p a (u k)) u (k, d, c) =
      rootMap r i j p a (standardFrame (k, d, c)) := by
    rw [Finset.piecewise_eq_of_mem _ _ _ hl, hu _ hn]
  rcases eq_or_ne c j with rfl | hc
  · obtain ⟨k', hk'⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg n).trans hp)
    rw [rootMap_standardFrame hk'.symm d] at hval
    by_cases hS : (k', d, i) ∈ S
    · refine α.map_coord_zero (k', d, i) ?_
      rw [Finset.piecewise_eq_of_mem _ _ _ hS, hu _ (by simp only at hp ⊢; omega),
        rootMap_standardFrame_of_ne hij]
    · rw [← update_eq_self (k, d, c) (S.piecewise _ _), hval, α.map_update_smul,
        α.map_eq_zero_of_eq _ (i := (k, d, c)) (j := (k', d, i)) ?_ ?_, smul_zero]
      · rw [update_self, update_of_ne fun h => hij (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).2,
          Finset.piecewise_eq_of_notMem _ _ _ hS, hu _ (by simp only at hp ⊢; omega)]
      · exact fun h => hij (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).2.symm
  · exact α.map_coord_zero (k, d, c) (hval.trans (rootMap_standardFrame_of_ne hc))

/-- Adding one element to the subsets with `k` elements gives each subset with one more element
`k + 1` times. -/
theorem sum_powersetCard_insert {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] (I : Finset ι)
    (g : Finset ι → M) (k : ℕ) : ∑ S ∈ I.powersetCard k, ∑ l ∈ I \ S, g (insert l S) =
      (k + 1) • ∑ S ∈ I.powersetCard (k + 1), g S := by
  have h : ∀ S ∈ I.powersetCard (k + 1), (k + 1) • g S = ∑ _l ∈ S, g S := fun S hS => by
    rw [Finset.sum_const, (Finset.mem_powersetCard.1 hS).2]
  rw [Finset.smul_sum, Finset.sum_congr rfl h, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨insert x.2 x.1, x.2⟩) (fun x => ⟨x.1.erase x.2, x.2⟩)
    ?_ ?_ ?_ ?_ fun x _ => rfl
  · rintro ⟨S, l⟩ h
    obtain ⟨hS, hl⟩ := Finset.mem_sigma.1 h
    obtain ⟨hS1, hS2⟩ := Finset.mem_powersetCard.1 hS
    obtain ⟨hl1, hl2⟩ := Finset.mem_sdiff.1 hl
    exact Finset.mem_sigma.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.insert_subset hl1 hS1, by
      rw [Finset.card_insert_of_notMem hl2, hS2]⟩, Finset.mem_insert_self _ _⟩
  · rintro ⟨S, l⟩ h
    obtain ⟨hS, hl⟩ := Finset.mem_sigma.1 h
    obtain ⟨hS1, hS2⟩ := Finset.mem_powersetCard.1 hS
    exact Finset.mem_sigma.2 ⟨Finset.mem_powersetCard.2 ⟨(Finset.erase_subset _ _).trans hS1, by
      rw [Finset.card_erase_of_mem hl, hS2, Nat.add_sub_cancel]⟩,
      Finset.mem_sdiff.2 ⟨hS1 hl, Finset.notMem_erase _ _⟩⟩
  · rintro ⟨S, l⟩ h
    obtain ⟨-, hl⟩ := Finset.mem_sigma.1 h
    simp only [Finset.erase_insert (Finset.mem_sdiff.1 hl).2]
  · rintro ⟨S, l⟩ h
    obtain ⟨-, hl⟩ := Finset.mem_sigma.1 h
    simp only [Finset.insert_erase hl]

/-- The root loop on a frame where it has been applied to some vectors. -/
theorem frameAction_piecewise {i j : Fin N} (hij : i ≠ j) {p : ℤ} {a : ℂ}
    (α : frameForms (Fin r × Fin N))
    {u : ℕ × (Fin r × Fin N) → Fin r × Fin N → LaurentSeries ℂ} {n m : ℕ} (hu : IsStandardFrom n u)
    (hm : n + p.natAbs ≤ m) {S : Finset (ℕ × (Fin r × Fin N))} (hS : S ⊆ window _ m) :
    (frameAction (isLoopMap_rootMap hij p a) α).1
        (S.piecewise (fun k => rootMap r i j p a (u k)) u) =
      ∑ l ∈ window _ m \ S, α.1 ((insert l S).piecewise (fun k => rootMap r i j p a (u k)) u) := by
  have hstd : IsStandardFrom m (S.piecewise (fun k => rootMap r i j p a (u k)) u) := fun k hk => by
    rw [Finset.piecewise_eq_of_notMem _ _ _ fun h => not_lt.2 hk (mem_window.1 (hS h)),
      hu k (by omega)]
  rw [frameAction_apply _ α hstd le_rfl]
  refine (Finset.sum_subset ((Finset.sdiff_subset).trans
    (window_subset (Nat.le_add_right m p.natAbs))) fun l hl hl' => ?_).symm.trans
      (Finset.sum_congr rfl fun l hl => ?_)
  · by_cases hlS : l ∈ S
    · rw [Finset.piecewise_eq_of_mem _ _ _ hlS, rootMap_rootMap hij]
      exact α.1.map_coord_zero l (update_self _ _ _)
    · have hlm : m ≤ l.1 := not_lt.1 fun h => hl' (Finset.mem_sdiff.2 ⟨mem_window.2 h, hlS⟩)
      rw [Finset.piecewise_eq_of_notMem _ _ _ hlS, ← Finset.piecewise_insert S]
      exact piecewise_eq_zero hij α.1 hu (Finset.mem_insert_self l S) (by omega) (by omega)
  · rw [Finset.piecewise_eq_of_notMem _ _ _ (Finset.mem_sdiff.1 hl).2, ← Finset.piecewise_insert S]

/-- **The powers of a root loop** on the forms on frames. -/
theorem frameAction_pow_apply {i j : Fin N} (hij : i ≠ j) {p : ℤ} {a : ℂ}
    (α : frameForms (Fin r × Fin N))
    {u : ℕ × (Fin r × Fin N) → Fin r × Fin N → LaurentSeries ℂ} {n m : ℕ} (hu : IsStandardFrom n u)
    (hm : n + p.natAbs ≤ m) (k : ℕ) :
    ((frameAction (isLoopMap_rootMap hij p a) ^ k) α).1 u = k.factorial *
      ∑ S ∈ (window _ m).powersetCard k,
        α.1 (S.piecewise (fun k => rootMap r i j p a (u k)) u) := by
  induction k generalizing α with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, Finset.sum_congr rfl fun S hS =>
      frameAction_piecewise hij α hu hm (Finset.mem_powersetCard.1 hS).1,
      sum_powersetCard_insert (window _ m)
        (fun S => α.1 (S.piecewise (fun k => rootMap r i j p a (u k)) u)), Nat.factorial_succ,
      nsmul_eq_mul]
    push_cast
    ring

/-- **The exponential of a root loop** evaluates a form on the frame moved by the transvection up
to some power. -/
theorem sum_frameAction_pow {i j : Fin N} (hij : i ≠ j) {p : ℤ} {a : ℂ}
    (α : frameForms (Fin r × Fin N))
    {u : ℕ × (Fin r × Fin N) → Fin r × Fin N → LaurentSeries ℂ} {n m : ℕ} (hu : IsStandardFrom n u)
    (hm : n + p.natAbs ≤ m) {I : ℕ} (hI : (window (Fin r × Fin N) m).card < I) :
    ∑ k ∈ Finset.range I, (k.factorial : ℂ)⁻¹ *
      ((frameAction (isLoopMap_rootMap hij p a) ^ k) α).1 u =
        α.1 ((window _ m).piecewise (fun k => rootMap r i j p a (u k) + u k) u) := by
  refine Eq.trans ?_ (α.1.toMultilinearMap.map_piecewise_add
    (fun k => rootMap r i j p a (u k)) u (window _ m)).symm
  rw [Finset.sum_powerset]
  refine (Finset.sum_subset (Finset.range_mono hI) fun k _ hk => ?_).symm.trans
    (Finset.sum_congr rfl fun k _ => ?_)
  · rw [frameAction_pow_apply hij α hu hm, Finset.powersetCard_eq_empty.2 (by
      have := not_lt.1 fun h => hk (Finset.mem_range.2 h)
      omega), Finset.sum_empty, mul_zero, mul_zero]
  · rw [frameAction_pow_apply hij α hu hm, inv_mul_cancel_left₀
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))]
    rfl

end LaszloTheta

end
