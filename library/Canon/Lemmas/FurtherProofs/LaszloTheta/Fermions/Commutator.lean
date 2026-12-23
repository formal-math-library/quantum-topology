/-
The commutator of two linear maps on the forms on frames.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.Action

/-!
# The central charge of the forms on frames

The commutator of the actions of two linear maps on the forms on frames is the action of their
commutator, up to a scalar which comes from the place where the frame becomes standard.

## Main results

* `LaszloTheta.frameAction_commutator`: the commutator of two actions.
-/

noncomputable section

open Function

namespace LaszloTheta

variable {b : Type*} [Fintype b] [DecidableEq b] {q : ℕ}
  {X Y : (b → LaurentSeries ℂ) →ₗ[ℂ] (b → LaurentSeries ℂ)}

/-- The scalar of two linear maps, from the pairs of places on the two sides of the power `m`. -/
def windowCocycle (X Y : (b → LaurentSeries ℂ) →ₗ[ℂ] (b → LaurentSeries ℂ)) (m m' : ℕ) : ℂ :=
  ∑ k ∈ window b m, ∑ l ∈ window b m' \ window b m,
    coordinate k (X (standardFrame l)) * coordinate l (Y (standardFrame k))

/-- A form on a frame with one vector replaced before, and one after the power `m`. -/
theorem update_update_eq (hX : IsLoopMap q X) (hY : IsLoopMap q Y)
    {α : (b → LaurentSeries ℂ) [⋀^ℕ × b]→ₗ[ℂ] ℂ} (hα : α ∈ frameForms b)
    {u : ℕ × b → b → LaurentSeries ℂ} {n m : ℕ} (hu : IsStandardFrom n u) (hm : n + 2 * q ≤ m)
    {k l : ℕ × b} (hk : k.1 < m) (hl : m ≤ l.1) :
    α (update (update u k (Y (u k))) l (X (u l))) =
      coordinate l (X (standardFrame l)) * α (update u k (Y (u k))) -
        coordinate k (X (standardFrame l)) * coordinate l (Y (standardFrame k)) * α u := by
  have hlk : l ≠ k := by rintro rfl; omega
  have hv := hX.map_mem _ _ (standardFrame_mem (le_refl (l.1 : ℤ)))
  rw [hu l (by omega)]
  set v := X (standardFrame l)
  have hv' : ∀ l', coordinate l' v ≠ 0 → l.1 ≤ l'.1 + q := fun l' h => by
    by_contra h'
    exact h (hv _ _ (by omega))
  let L := α.toMultilinearMap.toLinearMap (update u k (Y (u k))) l
  have h1 : L (v - coordinate k v • standardFrame k) =
      coordinate l v * α (update u k (Y (u k))) := by
    have hc : ∀ l', coordinate l' (v - coordinate k v • standardFrame k) =
        if l' = k then 0 else coordinate l' v := fun l' => by
      rw [map_sub, map_smul, coordinate_standardFrame]
      split_ifs with h
      · rw [h, smul_eq_mul, mul_one, sub_self]
      · rw [smul_zero, sub_zero]
    refine (frameForms_update hα (v := v - coordinate k v • standardFrame k)
      ((hu.mono (by omega : n ≤ m)).update hk _) ((regularSeries b 0).sub_mem
        (fun i j hj => hv i j (by omega)) (Submodule.smul_mem _ _ (standardFrame_mem (by omega)))) l
        fun l' h => ?_).trans ?_
    · rw [hc] at h
      split_ifs at h with hl'
      · exact absurd rfl h
      · have := hv' l' h
        rw [update_of_ne hl', hu l' (by omega)]
    · rw [hc, if_neg hlk]
  have h2 : coordinate k v * L (standardFrame k) =
      -(coordinate k v * coordinate l (Y (standardFrame k)) * α u) := by
    rcases eq_or_ne (coordinate k v) 0 with h | h
    · rw [h, zero_mul, zero_mul, zero_mul, neg_zero]
    have hk' := hv' k h
    have hswap : update (update u k (Y (u k))) l (standardFrame k) =
        update u l (Y (standardFrame k)) ∘ Equiv.swap k l := by
      funext i
      rcases eq_or_ne i k with rfl | hik
      · rw [comp_apply, Equiv.swap_apply_left, update_self, update_of_ne hlk.symm, update_self,
          hu i (by omega)]
      · rcases eq_or_ne i l with rfl | hil
        · rw [comp_apply, Equiv.swap_apply_right, update_self, update_of_ne hlk.symm,
            hu k (by omega)]
        · rw [comp_apply, Equiv.swap_apply_of_ne_of_ne hik hil, update_of_ne hil, update_of_ne hik,
            update_of_ne hil]
    change coordinate k v * α (update (update u k (Y (u k))) l (standardFrame k)) = _
    rw [hswap, α.map_swap _ hlk.symm, frameForms_update_of_mem hα hu (fun i j hj =>
      hY.map_mem _ _ (standardFrame_mem (le_refl (k.1 : ℤ))) i j (by omega)) l]
    ring
  change L v = _
  rw [← sub_add_cancel v (coordinate k v • standardFrame k), map_add, h1, map_smul, smul_eq_mul, h2,
    sub_add_cancel]
  ring

omit [DecidableEq b] in
theorem window_subset {m m' : ℕ} (h : m ≤ m') : window b m ⊆ window b m' := fun _ hk =>
  mem_window.2 ((mem_window.1 hk).trans_le h)

/-- The trace of a linear map between two powers vanishes. -/
theorem sum_sdiff_eq_zero (hX : IsLoopMap q X) {m m' : ℕ} (h : m ≤ m') :
    ∑ l ∈ window b m' \ window b m, coordinate l (X (standardFrame l)) = 0 := by
  have key : ∀ m, ∑ l ∈ window b m, coordinate l (X (standardFrame l)) = 0 := fun m => by
    rw [window, Finset.sum_product]
    exact Finset.sum_eq_zero fun j _ => hX.sum_eq_zero j
  have h' := Finset.sum_sdiff (f := fun l => coordinate l (X (standardFrame l)))
    (window_subset (b := b) h)
  rwa [key, key, add_zero] at h'

/-- The composite of two actions. -/
theorem frameAction_frameAction_apply (hX : IsLoopMap q X) (hY : IsLoopMap q Y) (α : frameForms b)
    {u : ℕ × b → b → LaurentSeries ℂ} {n m : ℕ} (hu : IsStandardFrom n u) (hm : n + 2 * q ≤ m) :
    (frameAction hY (frameAction hX α)).1 u = ∑ k ∈ window b m, α.1 (update u k (X (Y (u k)))) +
      ∑ k ∈ window b m, ∑ l ∈ (window b m).erase k,
        α.1 (update (update u k (Y (u k))) l (X (u l))) -
      windowCocycle X Y m (m + q) * α.1 u := by
  rw [frameAction_apply hY _ hu (by omega : n + q ≤ m), windowCocycle, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm := mem_window.1 hk
  have hsub := window_subset (b := b) (Nat.le_add_right m q)
  rw [frameAction_apply hX α ((hu.mono (by omega : n ≤ m)).update hkm _) le_rfl,
    ← Finset.sum_sdiff hsub, ← Finset.add_sum_erase _ _ hk, update_idem, update_self, add_comm,
    sub_eq_add_neg]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun l hl => ?_)) ?_
  · rw [update_of_ne (Finset.ne_of_mem_erase hl)]
  · have key : ∀ l ∈ window b (m + q) \ window b m,
        α.1 (update (update u k (Y (u k))) l (X (update u k (Y (u k)) l))) =
          coordinate l (X (standardFrame l)) * α.1 (update u k (Y (u k))) -
            coordinate k (X (standardFrame l)) * coordinate l (Y (standardFrame k)) * α.1 u := by
      intro l hl
      have hlm : m ≤ l.1 := not_lt.1 fun h => (Finset.mem_sdiff.1 hl).2 (mem_window.2 h)
      rw [update_of_ne (by rintro rfl; omega), update_update_eq hX hY α.2 hu hm hkm hlm]
    rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_sdiff_eq_zero hX (Nat.le_add_right m q), zero_mul, zero_sub, ← Finset.sum_mul]

/-- **The commutator of two actions** is the action of the commutator, up to a scalar. -/
theorem frameAction_commutator (hX : IsLoopMap q X) (hY : IsLoopMap q Y) {p : ℕ}
    (hZ : IsLoopMap p (X ∘ₗ Y - Y ∘ₗ X)) (α : frameForms b)
    {u : ℕ × b → b → LaurentSeries ℂ} {n m : ℕ} (hu : IsStandardFrom n u) (hm : n + 2 * q ≤ m)
    (hm' : n + p ≤ m) :
    (frameAction hY (frameAction hX α)).1 u - (frameAction hX (frameAction hY α)).1 u =
      (frameAction hZ α).1 u +
        (windowCocycle Y X m (m + q) - windowCocycle X Y m (m + q)) * α.1 u := by
  have hsymm : ∑ k ∈ window b m, ∑ l ∈ (window b m).erase k,
        α.1 (update (update u k (Y (u k))) l (X (u l))) =
      ∑ k ∈ window b m, ∑ l ∈ (window b m).erase k,
        α.1 (update (update u k (X (u k))) l (Y (u l))) := by
    rw [Finset.sum_comm' (t' := window b m) (s' := fun l => (window b m).erase l) (by
      intro k l
      simp only [Finset.mem_erase, ne_eq]
      tauto)]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l hl => ?_
    rw [update_comm (Finset.ne_of_mem_erase hl)]
  have hsum : (frameAction hZ α).1 u = ∑ k ∈ window b m, α.1 (update u k (X (Y (u k)))) -
      ∑ k ∈ window b m, α.1 (update u k (Y (X (u k)))) := by
    rw [frameAction_apply hZ α hu hm', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => α.1.map_update_sub _ _ _ _
  rw [frameAction_frameAction_apply hX hY α hu hm, frameAction_frameAction_apply hY hX α hu hm,
    hsymm, hsum]
  ring

end LaszloTheta

end
