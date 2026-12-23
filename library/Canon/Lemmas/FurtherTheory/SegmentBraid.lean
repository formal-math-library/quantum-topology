import Canon.Anyon.MeasurementOnly.Layout
import Canon.Braid.ArtinRepresentation
import Canon.Braid.Geometric
import Canon.Lemmas.Braid.ArtinEndomorphism
import Canon.Lemmas.Braid.Band
import Canon.Lemmas.Braid.MirrorHom
import Canon.Lemmas.Braid.Perm

/-!
# The braids of the segments between points on a convex arc

The braid `Anyon.segmentBraid N i j` in Artin's action, as a permutation, as a geometric braid, and
next to the band generators of Birman, Ko and Lee.

## Main results

* `FurtherTheory.segmentBraid_succ`: the recursion in the far end.
* `FurtherTheory.artinRepresentation_segmentBraid`: its values in Artin's action.
* `FurtherTheory.exists_word_segmentBraid`: in its geometric braid the strand at the far end
  stays above all others.
* `FurtherTheory.mirror_band`: its half twist is the inverse mirror image of a band generator.
-/

namespace FurtherTheory

open Braid Braid.BraidGroup Anyon

variable {N i j : ℕ}

/-- A segment braid in the family of generators indexed by the natural numbers. -/
theorem segmentBraid_eq_prod (hij : i < j) (hj : j < N) :
    segmentBraid N i j = (((List.range' (i + 1) (j - (i + 1))).map (σNat N)).prod)⁻¹ := by
  rw [segmentBraid, dif_pos ⟨hij, hj⟩]
  congr 2
  refine List.ext_getElem (by simp) fun m h₁ h₂ => ?_
  simp only [List.length_map, List.length_range'] at h₂
  simp [σNat_of_lt (show i + 1 + m < N - 1 by omega)]

/-- A segment between neighbours needs no braid. -/
theorem segmentBraid_adjacent (N i : ℕ) : segmentBraid N i (i + 1) = 1 := by
  simp [segmentBraid]

/-- To reach one place further, the moved point passes above the next one. -/
theorem segmentBraid_succ (hij : i < j) (hj : j + 1 < N) :
    segmentBraid N i (j + 1) = (σ ⟨j, by omega⟩)⁻¹ * segmentBraid N i j := by
  have e : j + 1 - (i + 1) = j - (i + 1) + 1 := by omega
  rw [segmentBraid_eq_prod (by omega) hj, segmentBraid_eq_prod hij (by omega), e, List.range'_concat,
    List.map_append, List.prod_append, mul_inv_rev, List.map_singleton, List.prod_singleton,
    ← σNat_of_lt (n := N) (k := j) (by omega)]
  rw [show i + 1 + 1 * (j - (i + 1)) = j by omega]

/-- The values of an inverse generator in Artin's action. -/
theorem artinRepresentation_σ_inv (k : Fin (N - 1)) (x : FreeGroup (Fin N)) :
    artinRepresentation N (σ k)⁻¹ x =
      FreeGroup.artinInvHom (⟨k.val, by omega⟩ : Fin N) ⟨k.val + 1, by omega⟩ x := by
  rw [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, artinRepresentation, lift_σ,
    FreeGroup.artinEquiv_apply]
  exact (DFunLike.congr_fun (FreeGroup.artinHom_comp_artinInvHom
    (Fin.ne_of_val_ne (by simp))) x).symm

/-- In Artin's action the segment braid fixes the loops of the points outside, takes that of the
point `i + 1` to that of `j`, and conjugates those of the points between by the loop of `j`. -/
theorem artinRepresentation_segmentBraid : ∀ (j : ℕ), i < j → ∀ (hj : j < N) (k : Fin N),
    artinRepresentation N (segmentBraid N i j) (FreeGroup.of k) =
      if k.val ≤ i ∨ j < k.val then FreeGroup.of k
      else if k.val = i + 1 then FreeGroup.of ⟨j, hj⟩
      else (FreeGroup.of (⟨j, hj⟩ : Fin N))⁻¹ * FreeGroup.of ⟨k.val - 1, by omega⟩ *
        FreeGroup.of ⟨j, hj⟩ := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base =>
    intro hj k
    rw [segmentBraid_adjacent, map_one, MulAut.one_apply]
    split_ifs with h h'
    · rfl
    · exact congrArg _ (Fin.ext h')
    · omega
  | succ j hij ih =>
    intro hj k
    rw [segmentBraid_succ (by omega) hj, map_mul, MulAut.mul_apply, ih (by omega) k]
    have hne : (⟨j, by omega⟩ : Fin N) ≠ ⟨j + 1, by omega⟩ := Fin.ne_of_val_ne (by simp)
    have hL : FreeGroup.artinInvHom (⟨j, by omega⟩ : Fin N) ⟨j + 1, by omega⟩
        (FreeGroup.of ⟨j, by omega⟩) = FreeGroup.of ⟨j + 1, by omega⟩ :=
      FreeGroup.artinInvHom_of_left
    have hR := FreeGroup.artinInvHom_of_right hne
    have hN : ∀ m : Fin N, m.val ≠ j → m.val ≠ j + 1 →
        FreeGroup.artinInvHom (⟨j, by omega⟩ : Fin N) ⟨j + 1, by omega⟩ (FreeGroup.of m) =
          FreeGroup.of m :=
      fun m h₁ h₂ => FreeGroup.artinInvHom_of_ne (Fin.ne_of_val_ne h₁) (Fin.ne_of_val_ne h₂)
    rw [artinRepresentation_σ_inv]
    simp only
    by_cases hk : k.val = j + 1
    · obtain rfl : k = ⟨j + 1, by omega⟩ := Fin.ext hk
      rw [if_pos (Or.inr (by simp)), if_neg (by simp; omega), if_neg (by simp; omega), hR]
      simp
    · by_cases h₁ : k.val ≤ i ∨ j < k.val
      · rw [if_pos h₁, if_pos (by omega), hN k (by omega) hk]
      · rw [if_neg h₁, if_neg (c := k.val ≤ i ∨ j + 1 < k.val) (by omega)]
        by_cases h₂ : k.val = i + 1
        · rw [if_pos h₂, if_pos h₂, hL]
        · rw [if_neg h₂, if_neg h₂, map_mul, map_mul, map_inv, hL,
            hN ⟨k.val - 1, by omega⟩ (by simp; omega) (by simp; omega)]

/-- The permutation of a segment braid: the point at `i + 1` goes to `j` and those between one
step back. -/
theorem toPerm_segmentBraid : ∀ (j : ℕ), i < j → j < N → ∀ k : Fin N,
    (toPerm N (segmentBraid N i j) k).val =
      if k.val ≤ i ∨ j < k.val then k.val else if k.val = i + 1 then j else k.val - 1 := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base =>
    intro hj k
    rw [segmentBraid_adjacent, map_one, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ j hij ih =>
    intro hj k
    rw [segmentBraid_succ (by omega) hj, map_mul, Equiv.Perm.mul_apply, map_inv,
      toPerm_σ_eq_swap, Equiv.swap_inv, Equiv.swap_apply_def]
    have h := ih (by omega) k
    simp only [Fin.ext_iff]
    split_ifs at h ⊢ <;> simp_all <;> omega

/-- The half turn of an inverse generator keeps the point from the right above and that from the
left below. -/
theorem im_halfTurn_false {n : ℕ} (k : Fin (n - 1)) (m : Fin n) (s : ℝ) :
    (m.val ≠ k.val + 1 → (halfTurn (k, false) m s).im ≤ 0) ∧
      (m.val = k.val + 1 → 0 ≤ (halfTurn (k, false) m s).im) := by
  have hθ : turnAngle false s = Real.pi * Real.smoothTransition s := rfl
  have h0 : 0 ≤ Real.sin (turnAngle false s) := by
    rw [hθ]
    refine Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg s)) ?_
    exact mul_le_of_le_one_right Real.pi_pos.le (Real.smoothTransition.le_one s)
  simp only [halfTurn]
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> split_ifs
  all_goals first
    | (exfalso; omega)
    | (simp [Complex.exp_ofReal_mul_I_im]; exact h0)
    | simp

/-- A half turn of an inverse generator starts with the point at its place and ends with the
point from the right at the left place. -/
theorem halfTurn_false_one {n : ℕ} (k : Fin (n - 1)) (m : Fin n) (h : m.val = k.val + 1) :
    halfTurn (k, false) m 1 = (k.val : ℂ) := by
  simp only [halfTurn]
  rw [if_neg (by omega), if_pos h, show turnAngle false 1 = Real.pi by
    simp [turnAngle, Real.smoothTransition.one_of_one_le le_rfl]]
  rw [Complex.exp_pi_mul_I]
  ring

/-- The braid of a segment as a motion of the points: the strand at the far end `j` comes down to
`i + 1` above all others, which stay on the line or below. -/
theorem exists_word_segmentBraid : ∀ (j : ℕ), i < j → ∀ hj : j < N,
    ∃ w : List (Fin (N - 1) × Bool), w.length = j - (i + 1) ∧
      mk N (FreeGroup.mk w) = segmentBraid N i j ∧
      (∀ t, 0 ≤ (strand w ⟨j, hj⟩ t).im) ∧
      (∀ k : Fin N, k.val ≠ j → ∀ t, (strand w k t).im ≤ 0) ∧
      strand w ⟨j, hj⟩ w.length = ((i + 1 : ℕ) : ℂ) := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base =>
    intro hj
    exact ⟨[], by simp, by rw [segmentBraid_adjacent, ← FreeGroup.one_eq_mk, map_one],
      fun t => by simp [strand],
      fun k _ t => by simp [strand], by simp [strand]⟩
  | succ j hij ih =>
    intro hj
    obtain ⟨w, hw, hmk, habove, hbelow, hend⟩ := ih (by omega)
    set a : Fin (N - 1) := ⟨j, by omega⟩
    refine ⟨(a, false) :: w, by simp [hw]; omega, ?_, fun t => ?_, fun k hk t => ?_, ?_⟩
    · rw [segmentBraid_succ (by omega) hj,
        show FreeGroup.mk ((a, false) :: w) = FreeGroup.mk [(a, false)] * FreeGroup.mk w by
          rw [FreeGroup.mul_mk]; rfl, map_mul, hmk]
      rfl
    · rw [strand]
      split_ifs
      · exact (im_halfTurn_false a _ t).2 rfl
      · rw [show adjSwap N a ⟨j + 1, hj⟩ = ⟨j, by omega⟩ from Equiv.swap_apply_right _ _]
        exact habove _
    · rw [strand]
      split_ifs
      · exact (im_halfTurn_false a k t).1 hk
      · refine hbelow _ ?_ _
        simp only [adjSwap, Equiv.swap_apply_def, Fin.ext_iff, a]
        split_ifs <;> simp_all
    · rw [strand]
      split_ifs with h
      · have hw0 : w = [] := by
          rcases w with _ | ⟨b, w⟩
          · rfl
          · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
            linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)]
        subst hw0
        have hji : j = i + 1 := by simp at hw; omega
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.cast_one]
        rw [halfTurn_false_one a ⟨j + 1, hj⟩ rfl, ← hji]
      · rw [show adjSwap N a ⟨j + 1, hj⟩ = ⟨j, by omega⟩ from Equiv.swap_apply_right _ _]
        simpa using hend

/-- The mirror image of a band generator is the inverse of the half twist of the segment of the
same points that passes above those between. -/
theorem mirror_band {s t : Fin N} (hst : s < t) :
    (mirror N (band t s))⁻¹ = segmentBraid N s.val t.val *
      σ ⟨s.val, by have := t.isLt; have := Fin.lt_def.1 hst; omega⟩ *
        (segmentBraid N s.val t.val)⁻¹ := by
  have hst' := Fin.lt_def.1 hst
  have ht := t.isLt
  have hm : ∀ (l : List ℕ), (∀ k ∈ l, k < N - 1) →
      mirror N ((l.reverse.map (σNat N)).prod) = ((l.map (σNat N)).prod)⁻¹ := by
    intro l hl
    induction l with
    | nil => simp
    | cons k l ih =>
      rw [List.reverse_cons, List.map_append, List.prod_append, map_mul,
        ih fun m hm => hl m (List.mem_cons_of_mem _ hm), List.map_singleton, List.prod_singleton,
        σNat_of_lt (hl k (List.mem_cons_self ..)), mirror_σ, List.map_cons, List.prod_cons,
        mul_inv_rev, σNat_of_lt (hl k (List.mem_cons_self ..))]
  have hd : t.val - s.val = t.val - (s.val + 1) + 1 := by omega
  rw [band, min_eq_left hst'.le, max_eq_right hst'.le,
    descendingSegment_eq_prod_range' (by omega), descendingSegment_eq_prod_range' (by omega),
    map_mul, map_inv, hm _ (fun k hk => by simp [List.mem_range'_1] at hk; omega),
    hm _ (fun k hk => by simp [List.mem_range'_1] at hk; omega), hd, List.range'_succ,
    List.map_cons, List.prod_cons, σNat_of_lt (show s.val < N - 1 by omega),
    segmentBraid_eq_prod hst' ht]
  group

/-- In a counterclockwise triangle of places the half twists of the sides `ik`, `kj`, `ij`
satisfy `a b = b c = c a`. -/
theorem halfTwist_triangle {i k j : Fin N} (hik : i < k) (hkj : k < j) :
    let a := (mirror N (band k i))⁻¹
    let b := (mirror N (band j k))⁻¹
    let c := (mirror N (band j i))⁻¹
    a * b = b * c ∧ b * c = c * a := by
  intro a b c
  have h₁ := congrArg (fun x => (mirror N x)⁻¹) (band_mul_band hik hkj)
  have h₂ := congrArg (fun x => (mirror N x)⁻¹) (band_mul_band' hik hkj)
  simp only [map_mul, mul_inv_rev] at h₁ h₂
  exact ⟨h₁, h₂⟩

end FurtherTheory
