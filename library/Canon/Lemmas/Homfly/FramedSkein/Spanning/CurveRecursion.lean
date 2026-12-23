/-
The closed curves winding round the annulus are polynomials in the power sums.
-/
import Canon.Homfly.TorusSkein
import Canon.Lemmas.Homfly.FramedSkein.Spanning.ClosureSkein
import Canon.Lemmas.Homfly.FramedSkein.Spanning.Decoration
import Canon.Lemmas.Homfly.FramedSkein.Spanning.SideBySide

/-!
# The closed curves `A_(i,j)` and the power sums

The skein relation at the crossing which distinguishes `A_(i+1,j)` from `A_(i,j+1)` gives
`A_(i+1,j) - A_(i,j+1) = z A_(i,0) A_(0,j)`.  So all the curves of one winding number agree
modulo those of smaller ones, and a subalgebra which holds their sums holds each of them as soon
as the winding numbers are invertible.  The decorations by power sums then generate the skein
algebra of the torus.

## Main results

* `Homfly.FramedAnnulus.closure_crossingWord_succ_sub`: the recursion.
* `Homfly.FramedAnnulus.closure_crossingWord_mem`: the curves lie in a subalgebra with the sums.
* `Homfly.TorusAlgebra.eq_top_of_isSlopePowerSum_mem`: the elements `P_x` generate.
-/

noncomputable section

namespace Homfly.FramedAnnulus

open Braid

/-- The list of slots and signs of the letters determines a word. -/
theorem word_ext {n : ℕ} {w w' : List (Fin (n - 1) × Bool)}
    (h : w.map (fun a => (a.1.val, a.2)) = w'.map fun a => (a.1.val, a.2)) : w = w' :=
  (List.map_injective_iff (f := fun a : Fin (n - 1) × Bool => (a.1.val, a.2))).2
    (fun _ _ e => Prod.ext (Fin.ext (congrArg Prod.fst e :))
    (congrArg Prod.snd e :)) h

/-- The word of `A_(i,j+1)` and that of `A_(i+1,j)` differ at one letter, the other letters
being the words of `A_(i,0)` and `A_(0,j)` side by side. -/
theorem crossingWord_eq_switch (i j : ℕ) (b : Bool) :
    crossingWord (i + 1 + (j + 1)) (if b then i + 1 else i) =
      (crossingWord (i + 1) i).map (shiftLetter 0 (by omega)) ++
        ((⟨i, by omega⟩ : Fin (i + 1 + (j + 1) - 1)), b) ::
          (crossingWord (j + 1) 0).map (shiftLetter (i + 1) le_rfl) := by
  refine word_ext (List.ext_getElem ?_ fun l h₁ h₂ => ?_)
  · simp [crossingWord]; omega
  simp only [List.getElem_map, List.getElem_append, List.getElem_cons, crossingWord,
    List.getElem_ofFn, List.length_map, List.length_ofFn, Nat.add_sub_cancel, List.map_append,
    List.map_cons, shiftLetter]
  split_ifs <;> simp only [Prod.mk.injEq, decide_eq_decide] <;>
    cases b <;> simp_all <;> omega

variable {R : Type*} [CommRing R] (a z δ : R)

/-- **The recursion between the curves of one winding number.** -/
theorem closure_crossingWord_succ_sub (i j : ℕ) :
    closure a z δ (crossingWord (i + 1 + (j + 1)) (i + 1)) -
        closure a z δ (crossingWord (i + 1 + (j + 1)) i) =
      z • (closure a z δ (crossingWord (i + 1) i) * closure a z δ (crossingWord (j + 1) 0)) := by
  rw [← closure_sideBySide]
  have ht := crossingWord_eq_switch i j true
  have hf := crossingWord_eq_switch i j false
  simp only [if_true, Bool.false_eq_true, if_false] at ht hf
  rw [ht, hf, closure_sub_closure]
  rfl

variable {a z δ}

/-- **A subalgebra which holds the sums of the curves of each winding number holds the curves**,
if the winding numbers are invertible. -/
theorem closure_crossingWord_mem
    {S : Subalgebra R (FramedSkeinAlgebra Skein.annulusOrientation a z δ)}
    (hk : ∀ k : ℕ, 0 < k → IsUnit (k : R))
    (hS : ∀ k, 0 < k → ∑ i ∈ Finset.range k, closure a z δ (crossingWord k i) ∈ S) :
    ∀ k i, i < k → closure a z δ (crossingWord k i) ∈ S := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hi
    have hdiff : ∀ i, i < k →
        closure a z δ (crossingWord k i) - closure a z δ (crossingWord k 0) ∈ S := by
      intro i hi
      induction i with
      | zero => rw [sub_self]; exact zero_mem S
      | succ i hrec =>
        obtain ⟨j, rfl⟩ : ∃ j, k = i + 1 + (j + 1) := ⟨k - i - 2, by omega⟩
        have h := closure_crossingWord_succ_sub a z δ i j
        have hm : z • (closure a z δ (crossingWord (i + 1) i) *
            closure a z δ (crossingWord (j + 1) 0)) ∈ S :=
          Subalgebra.smul_mem _ (mul_mem (ih _ (by omega) i (by omega))
            (ih _ (by omega) 0 (by omega))) z
        rw [← h] at hm
        simpa using add_mem hm (hrec (by omega))
    have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
    have hsum : (k : R) • closure a z δ (crossingWord k 0) ∈ S := by
      have h := sub_mem (hS k hk0)
        (sum_mem (t := Finset.range k) fun i hi => hdiff i (Finset.mem_range.1 hi))
      rwa [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ => sub_sub_cancel _ _),
        Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul R] at h
    obtain ⟨c, hc⟩ := hk k hk0
    have h0 : closure a z δ (crossingWord k 0) ∈ S := by
      have h := Subalgebra.smul_mem S hsum ↑c⁻¹
      rwa [smul_smul, ← hc, Units.inv_mul, one_smul] at h
    simpa using add_mem (hdiff i hi) h0

/-- The quantum integer `[k]` is not zero unless `s ^ (2 * k) = 1`. -/
theorem qInt_ne_zero_of_pow_ne_one {K : Type*} [Field K] {s : Kˣ} {k : ℕ} (hk : 0 < k)
    (hs : (s : K) ^ (2 * k) ≠ 1) : QuantumGroup.qInt s (k : ℤ) ≠ 0 := by
  have e : QuantumGroup.qInt s (k : ℤ) =
      (s : K) ^ ((k : ℤ) - 1) * ∑ j ∈ Finset.range k, (((s : K) ^ 2)⁻¹) ^ j := by
    rw [QuantumGroup.qInt, Int.sign_eq_one_of_pos (by exact_mod_cast hk), Int.natAbs_natCast,
      Int.cast_one, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Units.val_zpow_eq_zpow_val, sub_eq_add_neg, zpow_add₀ s.ne_zero, ← neg_mul,
      zpow_mul, zpow_neg, zpow_natCast, zpow_ofNat]
  rw [e]
  refine mul_ne_zero (zpow_ne_zero _ s.ne_zero) fun h => hs ?_
  have h' := geom_sum_mul (((s : K) ^ 2)⁻¹) k
  rw [h, zero_mul, eq_comm, sub_eq_zero, inv_pow, inv_eq_one, ← pow_mul] at h'
  exact h'

/-- Over a field of characteristic zero a subalgebra which holds the power sums `P_k` holds the
curves `A_(i,j)`, for a generic `s`. -/
theorem closure_crossingWord_mem_of_powerSum {K : Type*} [Field K] [CharZero K] {v s : Kˣ}
    (hs : ∀ k : ℕ, 0 < k → (s : K) ^ (2 * k) ≠ 1)
    {S : Subalgebra K (AnnulusAlgebra v s)} (hS : ∀ k, 0 < k → powerSum v s k ∈ S) :
    ∀ k i, i < k → closure _ _ _ (crossingWord k i) ∈ S := by
  refine closure_crossingWord_mem
    (fun k hk => isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hk.ne')) fun k hk => ?_
  have h := Subalgebra.smul_mem S (hS k hk) (QuantumGroup.qInt s (k : ℤ))
  rwa [powerSum, smul_smul, mul_inv_cancel₀ (qInt_ne_zero_of_pow_ne_one hk (hs k hk)),
      one_smul] at h

end Homfly.FramedAnnulus

namespace Homfly.TorusAlgebra

open Matrix FramedAnnulus

/-- **The elements `P_x` generate the skein algebra of the torus**, over a field of
characteristic zero, for a generic `s`. -/
theorem eq_top_of_isSlopePowerSum_mem {K : Type*} [Field K] [CharZero K] {v s : Kˣ}
    (hs : ∀ k : ℕ, 0 < k → (s : K) ^ (2 * k) ≠ 1)
    {A : Subalgebra K (TorusAlgebra v s)}
    (hA : ∀ x P, IsSlopePowerSum v s x P → P ∈ A) : A = ⊤ := by
  refine eq_top_of_decorate_ascending_mem (v⁻¹).isUnit fun γ m => ?_
  have h := closure_crossingWord_mem_of_powerSum hs (S := A.comap (decorateAlgHom γ))
    (fun k hk => hA _ _ ⟨fun j hj _ => hs j hj, γ, k, hk, rfl, rfl⟩) (m + 1) m (Nat.lt_succ_self m)
  have e : crossingWord (m + 1) m = Braid.ascendingWord m := by
    simp only [crossingWord, Braid.ascendingWord]
    exact congrArg List.ofFn (funext fun l => Prod.ext rfl (decide_eq_true (by omega)))
  rwa [Subalgebra.mem_comap, e] at h

end Homfly.TorusAlgebra
