/-
The congruences for a strand crossing a bundle.
-/
import Canon.Lemmas.LMOV.Cable.Moves
import Canon.Lemmas.LMOV.Congruence.Juxtaposition
import Canon.Lemmas.LMOV.Congruence.KinkExpectation
import Canon.Lemmas.LMOV.Congruence.ThetaHooks

/-!
# A strand over a bundle minus the strand under it

With `D` the crossing of one strand with `n` strands and `A` that of `n` strands with one, the
product `D A` is the loop of the last strand round the others, and `D A - 1` is `z` times the
Casimir sum over the permutations of the first `n` strands of one element `g`, as the Casimir sums
on `n - 1` strands take the value `1`.  A functional with the invariance of a strand next to a
bundle therefore turns the difference at an element `X` of the bundle into its value at an element
built from the Casimir sum of `X`, which is divisible by `e ^ 2` for the power sum element.

## Main results

* `LMOV.Congruence.exists_loop_sub_one`: `D A - 1` as a Casimir sum.
* `LMOV.Congruence.exists_arcRight`, `LMOV.Congruence.exists_arcLeft`: the two congruences.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Congruence

open Finset HeckeAlgebraB HeckeAlgebraB.ContentRep Garside.Perm
open Braid
open Braid.BraidGroup (σNat σNat_rel σNat_of_lt)

variable {R : Type*} [CommRing R] (s : Rˣ)

/-- The crossing of the strands `j` and `j + 1`. -/
def crossAt (N j : ℕ) : (Hk s N)ˣ := crossHom s N (σNat N j)

/-- The crossing of two strands squares to `1` plus `z` times itself. -/
theorem crossAt_mul_self {N j : ℕ} (hj : j < N - 1) :
    (crossAt s N j : Hk s N) * crossAt s N j = 1 + skeinZ s • (crossAt s N j : Hk s N) := by
  have h : (crossHom s N (σNat N j) : Hk s N) * ((crossHom s N (σNat N j))⁻¹ : (Hk s N)ˣ) = 1 :=
    Units.mul_inv _
  rw [crossHom_σNat_inv s hj, mul_sub, mul_smul_comm, mul_one, sub_eq_iff_eq_add] at h
  exact h

/-- Far crossings commute. -/
theorem commute_crossAt {N i j : ℕ} (hi : i < N - 1) (hj : j < N - 1) (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    Commute (crossAt s N i : Hk s N) (crossAt s N j : Hk s N) :=
  (((σNat_rel N).commute (i := i) (j := j) hi hj h).map (crossHom s N)).units_val

/-- Neighbouring crossings satisfy the braid relation. -/
theorem crossAt_braid {N i : ℕ} (hi : i + 1 < N - 1) :
    (crossAt s N i : Hk s N) * crossAt s N (i + 1) * crossAt s N i =
      (crossAt s N (i + 1) : Hk s N) * crossAt s N i * crossAt s N (i + 1) := by
  simp only [crossAt, ← Units.val_mul, ← map_mul, (σNat_rel N).braid i hi]

/-- An ascending product begins with its first factor. -/
theorem ascProd_succ_left {M : Type*} [Monoid M] (u : ℕ → M) :
    ∀ d, Garside.ascProd u (d + 1) = u 0 * Garside.ascProd (fun i => u (1 + i)) d
  | 0 => by simp [Garside.ascProd_succ, Garside.ascProd_zero]
  | d + 1 => by
    rw [Garside.ascProd_succ, ascProd_succ_left u d, Garside.ascProd_succ, mul_assoc,
      Nat.add_comm 1 d]

/-- The product of the blocks of one member is the ascending product. -/
theorem blockProd_one_right {G : Type*} [Group G] (u : ℕ → G) :
    ∀ a, ArtinFamily.blockProd u a 1 = Garside.ascProd u a
  | 0 => rfl
  | a + 1 => by
    rw [ArtinFamily.blockProd_succ_left, blockProd_one_right u a, Garside.ascProd_succ,
      ArtinFamily.descProd_succ, ArtinFamily.descProd_zero, mul_one, ArtinFamily.shift_apply,
      Nat.add_zero]

variable {k : ℕ}

/-- The crossing along a permutation of the first `k + 2` of `k + 3` strands. -/
def firstPerm (w : Equiv.Perm (Fin (k + 2))) : Hk s (k + 3) :=
  slot _ _ (k + 3) 0 (permCross s w)

/-- The part of the Casimir sum of `g` on the permutations that send the last point to `j`. -/
def casimirPart (g : Hk s (k + 3)) (j : ℕ) : Hk s (k + 3) :=
  ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin (k + 2)) => (w (Fin.last (k + 1)) : ℕ) = j),
    firstPerm s w * g * firstPerm s w⁻¹

/-- An adjacent transposition gives a crossing. -/
theorem firstPerm_adjSwap (i : Fin (k + 1)) :
    firstPerm s (adjSwap i) = (crossAt s (k + 3) i : Hk s (k + 3)) := by
  rw [firstPerm, slot_permCross_adjSwap s (N := k + 2) (by omega), ← crossUnit_val, crossAt,
    σNat_of_lt (show (i : ℕ) < k + 3 - 1 by omega), crossHom, BraidGroup.lift_σ]
  congr 2
  exact Fin.ext (Nat.zero_add _)

/-- The parts at neighbouring points differ by a conjugation. -/
theorem casimirPart_castSucc (g : Hk s (k + 3)) (i : Fin (k + 1)) :
    casimirPart s g i = (crossAt s (k + 3) i : Hk s (k + 3)) * casimirPart s g (i + 1) *
      crossAt s (k + 3) i := by
  have h₀ : 0 + (k + 2) ≤ k + 3 := by omega
  rw [casimirPart, casimirPart, mul_sum, sum_mul, ← firstPerm_adjSwap]
  refine sum_nbij' (fun w => adjSwap i * w) (fun w => adjSwap i * w) ?_ ?_
    (fun w _ => adjSwap_mul_cancel_left i w) (fun w _ => adjSwap_mul_cancel_left i w) ?_
  · intro w hw
    have e : w (Fin.last (k + 1)) = i.castSucc := Fin.ext (by simpa using hw)
    simp [e]
  · intro w hw
    have e : w (Fin.last (k + 1)) = i.succ := Fin.ext (by simpa using hw)
    simp [e]
  · intro w hw
    have e : w (Fin.last (k + 1)) = i.castSucc := Fin.ext (by simpa using hw)
    obtain ⟨v, rfl⟩ : ∃ v, w = adjSwap i * v :=
      ⟨adjSwap i * w, (adjSwap_mul_cancel_left i w).symm⟩
    have ev : v⁻¹ i.succ = Fin.last (k + 1) := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      rw [Equiv.Perm.mul_apply] at e
      have := congrArg (adjSwap i) e
      rw [← Equiv.Perm.mul_apply, adjSwap_mul_self, Equiv.Perm.one_apply, adjSwap_castSucc] at this
      exact this.symm
    have hlt : v⁻¹ i.castSucc < v⁻¹ i.succ := by
      rw [ev]
      refine lt_of_le_of_ne (Fin.le_last _) fun h => ?_
      exact (Fin.castSucc_lt_succ (i := i)).ne (v⁻¹.injective (h.trans ev.symm))
    have e1 : firstPerm s (adjSwap i * v) = firstPerm s (adjSwap i) * firstPerm s v := by
      rw [firstPerm, ← permCross_adjSwap_mul_of_lt s hlt, slot_mul s h₀]
      rfl
    have e2 : firstPerm s (adjSwap i * v)⁻¹ = firstPerm s v⁻¹ * firstPerm s (adjSwap i) := by
      rw [mul_inv_rev, adjSwap_inv, firstPerm, ← permCross_mul_adjSwap_of_lt s hlt, slot_mul s h₀]
      rfl
    simp only [adjSwap_mul_cancel_left, e1, e2, mul_assoc]

/-- The part at the last point of the element of the crossing of the top strand. -/
theorem casimirPart_last {h : Hk s (k + 1)} (hh : casimir s h = 1) :
    casimirPart s (slot _ _ (k + 3) 0 h * (crossAt s (k + 3) (k + 1) : Hk s (k + 3))) (k + 1) =
      (crossAt s (k + 3) (k + 1) : Hk s (k + 3)) := by
  have h₀ : 0 + (k + 1) ≤ k + 3 := by omega
  have hset : (univ.filter fun w : Equiv.Perm (Fin (k + 2)) =>
      (w (Fin.last (k + 1)) : ℕ) = k + 1) =
      colourStab (fun i : Fin (k + 1 + 0 + 1) => decide (i.val < k + 1)) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_colourStab, decide_eq_decide]
    constructor
    · intro e a
      have h1 : w (Fin.last (k + 1)) = Fin.last (k + 1) := Fin.ext e
      have ha := a.isLt
      have hb := (w a).isLt
      by_cases hl : a = Fin.last (k + 1)
      · subst hl
        simp [e]
      · have h2 : w a ≠ Fin.last (k + 1) := fun h2 => hl (w.injective (h2.trans h1.symm))
        have h3 : (a : ℕ) ≠ k + 1 := fun h3 => hl (Fin.ext h3)
        have h4 : ((w a : Fin _) : ℕ) ≠ k + 1 := fun h4 => h2 (Fin.ext h4)
        omega
    · intro e
      have := e (Fin.last (k + 1))
      have h1 := (w (Fin.last (k + 1))).isLt
      simp only [Fin.val_last] at this
      omega
  have hcomm : ∀ x : Hk s (k + 1), Commute (crossAt s (k + 3) (k + 1) : Hk s (k + 3))
      (slot _ _ (k + 3) 0 x) := fun x =>
    Cable.crossHom_mul_slot s _ h₀ h₀ (fun j hj => ((σNat_rel (k + 3)).commute
      (show 0 + j < k + 3 - 1 by omega) (show k + 1 < k + 3 - 1 by omega)
      (Or.inl (by omega))).eq) x
  have hP : ∀ u : Equiv.Perm (Fin (k + 1)), firstPerm s (k := k)
      (juxt u (1 : Equiv.Perm (Fin (0 + 1)))) =
      slot _ _ (k + 3) 0 (permCross s u) := fun u => by
    rw [firstPerm, ← slot_mul_slot_permCross, permCross_one,
      slot_one s (p := k + 1) (l := 0 + 1) le_rfl, mul_one]
    exact Configuration.Flip.slot_slot _ _ (show 0 + (k + 2) ≤ k + 3 by omega)
      (show 0 + (k + 1) ≤ k + 2 by omega) _
  rw [casimirPart, hset]
  refine (sum_colourStab_juxt (a := k) (b := 0) _).trans ?_
  rw [Fintype.sum_prod_type]
  have : Subsingleton (Equiv.Perm (Fin (0 + 1))) :=
    ⟨fun a b => Equiv.ext fun x => Fin.ext (by omega)⟩
  simp only [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin (0 + 1))), juxt_inv]
  refine (sum_congr rfl fun u _ => ?_).trans
    (show ∑ u : Equiv.Perm (Fin (k + 1)),
        slot _ _ (k + 3) 0 (permCross s u * h * permCross s u⁻¹) *
          (crossAt s (k + 3) (k + 1) : Hk s (k + 3)) = _ by
      rw [← sum_mul, ← slot_sum s h₀, ← casimir, hh, slot_one s h₀, one_mul])
  rw [inv_one, hP u, hP u⁻¹, slot_mul s h₀, slot_mul s h₀]
  simp only [mul_assoc, (hcomm (permCross s u⁻¹)).eq]

/-- **The loop of the last strand minus `1` is a Casimir sum.** -/
theorem exists_loop_sub_one {h : Hk s (k + 1)} (hh : casimir s h = 1) :
    ∃ g : Hk s (k + 3),
      (bundleCross s (k + 3) 1 (k + 2) : Hk s (k + 3)) * bundleCross s (k + 3) (k + 2) 1 - 1 =
        skeinZ s • ∑ w : Equiv.Perm (Fin (k + 2)), firstPerm s w * g * firstPerm s w⁻¹ := by
  obtain ⟨g, hg⟩ : ∃ g, g = slot _ _ (k + 3) 0 h * (crossAt s (k + 3) (k + 1) : Hk s (k + 3)) :=
    ⟨_, rfl⟩
  refine ⟨g, ?_⟩
  let u : ℕ → Hk s (k + 3) := fun j => crossAt s (k + 3) j
  let D : ℕ → ℕ → Hk s (k + 3) := fun j d =>
    (crossHom s (k + 3) (ArtinFamily.descProd (ArtinFamily.shift j (σNat (k + 3))) d) :
      Hk s (k + 3))
  let A : ℕ → ℕ → Hk s (k + 3) := fun j d =>
    (crossHom s (k + 3) (Garside.ascProd (ArtinFamily.shift j (σNat (k + 3))) d) : Hk s (k + 3))
  have hD : ∀ j d, D j (d + 1) = D (j + 1) d * u j := fun j d => by
    simp only [D, u, crossAt, ← Units.val_mul, ← map_mul, ArtinFamily.descProd_succ_eq,
      ArtinFamily.shift_shift, ArtinFamily.shift_apply, Nat.add_zero]
  have hA : ∀ j d, A j (d + 1) = u j * A (j + 1) d := fun j d => by
    have e : (fun i => ArtinFamily.shift j (σNat (k + 3)) (1 + i)) =
        ArtinFamily.shift (j + 1) (σNat (k + 3)) := funext fun i => by
      simp [ArtinFamily.shift_apply, Nat.add_assoc]
    simp only [A, u, crossAt, ← Units.val_mul, ← map_mul]
    rw [ascProd_succ_left, e]
    rfl
  have hcD : ∀ i d j, i + 2 ≤ j → j + d ≤ k + 2 → Commute (u i) (D j d) := by
    intro i d
    induction d with
    | zero => intro j _ _; simp [D]
    | succ d ih =>
      intro j h1 h2
      rw [hD]
      exact (ih (j + 1) (by omega) (by omega)).mul_right
        (commute_crossAt s (by omega) (by omega) (Or.inl h1))
  have hcA : ∀ i d j, i + 2 ≤ j → j + d ≤ k + 2 → Commute (u i) (A j d) := by
    intro i d
    induction d with
    | zero => intro j _ _; simp [A, Garside.ascProd_zero]
    | succ d ih =>
      intro j h1 h2
      rw [hA]
      exact (commute_crossAt s (by omega) (by omega) (Or.inl h1)).mul_right
        (ih (j + 1) (by omega) (by omega))
  have key : ∀ d j, j + d = k + 1 →
      D (j + 1) d * u j * A (j + 1) d = casimirPart s g j ∧
        D (j + 1) d * A (j + 1) d =
          1 + skeinZ s • ∑ e ∈ Finset.Ico (j + 1) (k + 2), casimirPart s g e := by
    intro d
    induction d with
    | zero =>
      intro j hj
      obtain rfl : j = k + 1 := by omega
      simp only [D, A, u, ArtinFamily.descProd_zero, Garside.ascProd_zero, map_one, Units.val_one,
        one_mul, mul_one, Finset.Ico_self, sum_empty, smul_zero, add_zero, and_true]
      rw [hg, casimirPart_last s hh]
    | succ d ih =>
      intro j hj
      obtain ⟨i1, i2⟩ := ih (j + 1) (by omega)
      refine ⟨?_, ?_⟩
      · calc D (j + 1) (d + 1) * u j * A (j + 1) (d + 1)
            = D (j + 1 + 1) d * (u (j + 1) * u j * u (j + 1)) * A (j + 1 + 1) d := by
              rw [hD, hA]; simp only [mul_assoc]
          _ = D (j + 1 + 1) d * (u j * u (j + 1) * u j) * A (j + 1 + 1) d := by
              rw [show u j * u (j + 1) * u j = u (j + 1) * u j * u (j + 1) from
                crossAt_braid s (by omega)]
          _ = u j * (D (j + 1 + 1) d * u (j + 1) * A (j + 1 + 1) d) * u j := by
              simp only [mul_assoc]
              rw [← mul_assoc (D (j + 1 + 1) d), ← (hcD j d (j + 1 + 1) le_rfl (by omega)).eq,
                (hcA j d (j + 1 + 1) le_rfl (by omega)).eq]
              simp only [mul_assoc]
          _ = casimirPart s g j := by
              rw [i1]
              exact (casimirPart_castSucc s g ⟨j, by omega⟩).symm
      · rw [hD, hA, mul_assoc, ← mul_assoc (u (j + 1)),
          show u (j + 1) * u (j + 1) = _ from crossAt_mul_self s (by omega), add_mul, one_mul,
          smul_mul_assoc, mul_add, mul_smul_comm, ← mul_assoc, i1, i2,
          Finset.sum_eq_sum_Ico_succ_bot (show j + 1 < k + 2 by omega), smul_add]
        abel
  obtain ⟨k1, k2⟩ := key (k + 1) 0 (Nat.zero_add _)
  have e1 : (bundleCross s (k + 3) 1 (k + 2) : Hk s (k + 3)) = D 0 (k + 1 + 1) := by
    simp only [D, bundleCross, ArtinFamily.blockProd_succ_left, ArtinFamily.blockProd_zero_left,
      one_mul]
  have e2 : (bundleCross s (k + 3) (k + 2) 1 : Hk s (k + 3)) = A 0 (k + 1 + 1) := by
    simp only [A, bundleCross, blockProd_one_right, ArtinFamily.shift_zero]
  rw [e1, e2, hD, hA, mul_assoc, ← mul_assoc (u 0),
    show u 0 * u 0 = _ from crossAt_mul_self s (by omega), add_mul, one_mul, smul_mul_assoc,
    mul_add, mul_smul_comm, ← mul_assoc, k1, k2, add_assoc, add_sub_cancel_left, ← smul_add,
    ← sum_fiberwise_of_maps_to
      (g := fun w : Equiv.Perm (Fin (k + 2)) => (w (Fin.last (k + 1)) : ℕ)) (t := range (k + 2))
      fun w _ => mem_range.2 (Fin.isLt _),
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (k + 1))]
  exact congrArg _ (add_comm _ _)

section Congruences

variable {s} {K : Type*} [Field K] [CharZero K] {f : R →+* K}
  (hf : Function.Injective f) {ht : Admissible (Units.map (f : R →* K) (s ^ 2))}
  {n : ℕ} {ε : R} (hp : IsRootParam s n ε) {X : Hk s n} (hX : IsPowerSumElt s f ht n X)

include hf hp hX

/-- **The congruence of a strand over a bundle**, for functionals that move the bundle one place
to the right. -/
theorem exists_arcRight : ∃ ya : Hk s (n + 1), ∀ τ : Hk s (n + 1) →ₗ[R] R,
    (∀ (a : Hk s n) g, τ (slot _ _ (n + 1) 0 a * g) = τ (g * slot _ _ (n + 1) 1 a)) →
    τ (slot _ _ (n + 1) 0 (skeinZ s • X) *
        ((bundleCross s (n + 1) 1 n : Hk s (n + 1)) -
          ((bundleCross s (n + 1) n 1)⁻¹ : (Hk s (n + 1))ˣ))) = skeinE s n ^ 2 * τ ya := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by have := hp.two_le; omega⟩
  obtain ⟨h, hh⟩ := exists_casimir_eq_one s f ht hf hp (a := k) (by omega)
  obtain ⟨g, hg⟩ := exists_loop_sub_one s hh
  obtain ⟨Y, hY⟩ := IsPowerSumElt.exists_casimir_eq (m := k + 1) hf hp hX
  have h₀ : 0 + (k + 2) ≤ k + 3 := by omega
  have h₁ : 1 + (k + 2) ≤ k + 3 := by omega
  set A := bundleCross s (k + 3) (k + 2) 1
  set D := bundleCross s (k + 3) 1 (k + 2)
  have hA : ∀ x : Hk s (k + 2), slot _ _ (k + 3) 0 x * (A⁻¹ : (Hk s (k + 3))ˣ).val =
      (A⁻¹ : (Hk s (k + 3))ˣ).val * slot _ _ (k + 3) 1 x := fun x => by
    rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq]
    exact Cable.crossHom_mul_slot s _ h₁ h₀ (fun j hj => by
      rw [Nat.zero_add, Nat.add_comm 1 j]
      have := (σNat_rel (k + 3)).mul_blockProd (m := k + 2) (n := 1) hj (by omega)
      rwa [Nat.add_comm 1 j] at this) x
  refine ⟨skeinZ s ^ 2 • (slot _ _ (k + 3) 0 Y * g * (A⁻¹ : (Hk s (k + 3))ˣ).val),
    fun τ hτ => ?_⟩
  have hQ : (D : Hk s (k + 3)) - (A⁻¹ : (Hk s (k + 3))ˣ).val =
      ((D : Hk s (k + 3)) * A - 1) * (A⁻¹ : (Hk s (k + 3))ˣ).val := by
    rw [sub_mul, one_mul, Units.mul_inv_cancel_right]
  have hterm : ∀ w : Equiv.Perm (Fin (k + 2)),
      τ (slot _ _ (k + 3) 0 X * firstPerm s w * g * firstPerm s w⁻¹ *
          (A⁻¹ : (Hk s (k + 3))ˣ).val) =
        τ (slot _ _ (k + 3) 0 (permCross s w⁻¹ * X * permCross s w) * g *
          (A⁻¹ : (Hk s (k + 3))ˣ).val) := fun w => by
    calc _ = τ (slot _ _ (k + 3) 0 X * firstPerm s w * g * (A⁻¹ : (Hk s (k + 3))ˣ).val *
          slot _ _ (k + 3) 1 (permCross s w⁻¹)) := by
            simp only [mul_assoc, firstPerm, hA]
      _ = _ := by
            rw [← hτ, slot_mul s h₀, slot_mul s h₀]
            simp only [mul_assoc, firstPerm]
  have hsum : ∑ w : Equiv.Perm (Fin (k + 2)), permCross s w⁻¹ * X * permCross s w =
      skeinE s (k + 2) ^ 2 • Y := by
    rw [← hY, casimir]
    exact Fintype.sum_equiv (Equiv.inv _) _ _ fun w => by simp
  rw [hQ, hg, LMOV.Congruence.slot_smul (by omega), smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, map_smul, sum_mul, mul_sum, map_sum]
  simp only [← mul_assoc (slot _ _ (k + 3) 0 X)]
  rw [sum_congr rfl fun w _ => hterm w, ← map_sum, ← sum_mul, ← sum_mul, ← slot_sum s h₀, hsum,
    LMOV.Congruence.slot_smul h₀, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- **The congruence of a strand over a bundle**, for functionals that move the bundle one place
to the left. -/
theorem exists_arcLeft : ∃ ya' : Hk s (n + 1), ∀ τ : Hk s (n + 1) →ₗ[R] R,
    (∀ (a : Hk s n) g, τ (slot _ _ (n + 1) 1 a * g) = τ (g * slot _ _ (n + 1) 0 a)) →
    τ (slot _ _ (n + 1) 1 (skeinZ s • X) *
        ((bundleCross s (n + 1) n 1 : Hk s (n + 1)) -
          ((bundleCross s (n + 1) 1 n)⁻¹ : (Hk s (n + 1))ˣ))) = skeinE s n ^ 2 * τ ya' := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by have := hp.two_le; omega⟩
  obtain ⟨h, hh⟩ := exists_casimir_eq_one s f ht hf hp (a := k) (by omega)
  obtain ⟨g, hg⟩ := exists_loop_sub_one s hh
  obtain ⟨Y, hY⟩ := IsPowerSumElt.exists_casimir_eq (m := k + 1) hf hp hX
  have h₀ : 0 + (k + 2) ≤ k + 3 := by omega
  have h₁ : 1 + (k + 2) ≤ k + 3 := by omega
  set A := bundleCross s (k + 3) (k + 2) 1
  set D := bundleCross s (k + 3) 1 (k + 2)
  have hA : ∀ x : Hk s (k + 2), slot _ _ (k + 3) 1 x * (A : Hk s (k + 3)) =
      (A : Hk s (k + 3)) * slot _ _ (k + 3) 0 x := fun x =>
    (Cable.crossHom_mul_slot s _ h₁ h₀ (fun j hj => by
      rw [Nat.zero_add, Nat.add_comm 1 j]
      have := (σNat_rel (k + 3)).mul_blockProd (m := k + 2) (n := 1) hj (by omega)
      rwa [Nat.add_comm 1 j] at this) x).symm
  have hD : ∀ x : Hk s (k + 2), (D : Hk s (k + 3)) * slot _ _ (k + 3) 1 x =
      slot _ _ (k + 3) 0 x * (D : Hk s (k + 3)) := fun x =>
    Cable.crossHom_mul_slot s _ h₀ h₁ (fun j hj => by
      rw [Nat.zero_add]
      exact (σNat_rel (k + 3)).mul_blockProd' (m := 1) (n := k + 2) hj (by omega)) x
  have hL : ∀ x : Hk s (k + 2),
      slot _ _ (k + 3) 0 x * ((D * A)⁻¹ : (Hk s (k + 3))ˣ).val =
        ((D * A)⁻¹ : (Hk s (k + 3))ˣ).val * slot _ _ (k + 3) 0 x := fun x => by
    have hc : Commute ((D * A : (Hk s (k + 3))ˣ) : Hk s (k + 3)) (slot _ _ (k + 3) 0 x) := by
      rw [Commute, SemiconjBy, Units.val_mul, mul_assoc, ← hA, ← mul_assoc, hD, mul_assoc]
    exact hc.units_inv_left.eq.symm
  refine ⟨skeinZ s ^ 2 • ((A : Hk s (k + 3)) * slot _ _ (k + 3) 0 Y * g *
    ((D * A)⁻¹ : (Hk s (k + 3))ˣ).val), fun τ hτ => ?_⟩
  have hQ : (A : Hk s (k + 3)) - (D⁻¹ : (Hk s (k + 3))ˣ).val =
      (A : Hk s (k + 3)) * ((D : Hk s (k + 3)) * A - 1) *
        ((D * A)⁻¹ : (Hk s (k + 3))ˣ).val := by
    rw [mul_sub, mul_one, sub_mul, ← Units.val_mul D, mul_assoc, Units.mul_inv, mul_one,
      mul_inv_rev, Units.val_mul, ← mul_assoc (A : Hk s (k + 3)), Units.mul_inv, one_mul]
  have hterm : ∀ w : Equiv.Perm (Fin (k + 2)),
      τ (slot _ _ (k + 3) 1 X * ((A : Hk s (k + 3)) * (firstPerm s w * g * firstPerm s w⁻¹) *
          ((D * A)⁻¹ : (Hk s (k + 3))ˣ).val)) =
        τ ((A : Hk s (k + 3)) * slot _ _ (k + 3) 0 (permCross s w⁻¹ * X * permCross s w) * g *
          ((D * A)⁻¹ : (Hk s (k + 3))ˣ).val) := fun w => by
    calc _ = τ ((A : Hk s (k + 3)) * slot _ _ (k + 3) 0 X * firstPerm s w * g *
          ((D * A)⁻¹ : (Hk s (k + 3))ˣ).val * slot _ _ (k + 3) 0 (permCross s w⁻¹)) := by
            simp only [← mul_assoc, hA]
            simp only [mul_assoc, firstPerm, hL]
      _ = _ := by
            rw [← hτ, slot_mul s h₀, slot_mul s h₀]
            simp only [← mul_assoc, hA, firstPerm]
  have hsum : ∑ w : Equiv.Perm (Fin (k + 2)), permCross s w⁻¹ * X * permCross s w =
      skeinE s (k + 2) ^ 2 • Y := by
    rw [← hY, casimir]
    exact Fintype.sum_equiv (Equiv.inv _) _ _ fun w => by simp
  rw [hQ, hg, LMOV.Congruence.slot_smul (by omega), smul_mul_assoc, mul_smul_comm (skeinZ s),
    smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, mul_sum, sum_mul, mul_sum, map_sum,
    sum_congr rfl fun w _ => hterm w, ← map_sum, ← sum_mul, ← sum_mul, ← mul_sum,
    ← slot_sum s h₀, hsum, LMOV.Congruence.slot_smul h₀, mul_smul_comm, smul_mul_assoc,
    smul_mul_assoc, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

end Congruences

end LMOV.Congruence
