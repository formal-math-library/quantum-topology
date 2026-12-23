/-
The value of a word of any framing coloured by columns.
-/
import Canon.Lemmas.Hecke.Seminormal.SignSpecht
import Canon.Lemmas.LMOV.Assembly.ColouredUnique
import Canon.Lemmas.LMOV.Cable.Evaluation
import Canon.Lemmas.RootSystem.TypeAForm

/-!
# Words of any framing coloured by columns

For a column with `μ` cells the Casimir number of `sl_N` plus `μ ^ 2` is `N (μ N - μ (μ - 1))`.
So the value of a word whose closure is the link with framings `φ c`, its components coloured by
columns with `μ c` cells, is `∏ c, (a ^ μ c q ^ (-μ c (μ c - 1))) ^ φ c` times the coloured
invariant of the link.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.ColumnColoured.scaledCasimir_column`: the Casimir number of a column.
* `Homfly.ColumnColoured.colouredValue_column`: the value of the word.
-/

noncomputable section

namespace Homfly.ColumnColoured

open Braid QuantumGroup QuantumInvariant HeckeAlgebraB.ContentRep YoungDiagram
open LMOV.Cable (colouredValue colouredBundled natWord natLab rankParam)
open scoped Manifold

/-- The rows of a column have one cell each. -/
theorem rowLen_column (r i : ℕ) :
    (Std.column r).shape.rowLen i = if i < r then 1 else 0 := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, Std.mem_shape_column]
  split_ifs with h <;> omega

/-- The length of a column. -/
theorem colLen_column (r : ℕ) : (Std.column r).shape.colLen 0 = r := by
  refine eq_of_forall_lt_iff fun i => ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, Std.mem_shape_column]
  simp

/-- **The Casimir number of a column**, with the square of its length. -/
theorem scaledCasimir_column {n r : ℕ} (h : r ≤ n + 1) :
    IsKnotValue.scaledCasimir (CartanDatum.typeA n) (fun i : Fin n =>
        ((Std.column r).shape.rowLen i : ℤ) - (Std.column r).shape.rowLen ((i : ℕ) + 1)) +
      (r : ℤ) ^ 2 = ((n : ℤ) + 1) * (((n : ℤ) + 1) * r - (r : ℤ) * ((r : ℤ) - 1)) := by
  set c : Fin (n + 1) → ℤ := fun i => if (i : ℕ) < r then 1 else 0 with hc
  have hw : CartanDatum.typeAWeight n c = fun i : Fin n =>
      ((Std.column r).shape.rowLen i : ℤ) - (Std.column r).shape.rowLen ((i : ℕ) + 1) := by
    funext i
    simp only [CartanDatum.typeAWeight_apply, hc, rowLen_column, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have h1 : ∀ g : ℕ → ℤ, ∑ i : Fin (n + 1), c i * g i = ∑ i ∈ Finset.range r, g i := fun g => by
    simp only [hc, ite_mul, one_mul, zero_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < r then g i else 0) (n + 1), ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hsum : ∑ i : Fin (n + 1), c i = r := by simpa using h1 fun _ => 1
  have hκ : ∑ i : Fin (n + 1), c i * (c i - 1 - 2 * (i : ℕ)) = -((r : ℤ) * ((r : ℤ) - 1)) := by
    have e : ∀ i : Fin (n + 1), c i * (c i - 1 - 2 * (i : ℕ)) = c i * (-2 * ((i : ℕ) : ℤ)) :=
      fun i => by simp only [hc]; split_ifs <;> ring
    have key : ∀ k : ℕ, ∑ i ∈ Finset.range k, -2 * (i : ℤ) = -((k : ℤ) * ((k : ℤ) - 1)) := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [Finset.sum_congr rfl fun i _ => e i, h1 fun i => -2 * (i : ℤ), key]
  rw [IsKnotValue.scaledCasimir, ← hw, CartanDatum.scaledWeightForm_typeAWeight_casimir, hκ, hsum]
  ring

variable {k m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
  {w : List (Fin (m - 1) × Bool)} {e : Fin k → ReshetikhinTuraev.Component w}
  {lab : Fin m → Fin k} {φ : Fin k → ℤ}

/-- **The value of a word of any framing coloured by columns.** -/
theorem colouredValue_column (hfc : IsFramedClosure w ⟨L.toSphere, φ⟩ e)
    (hlab : ∀ x, lab (strandPerm w x) = lab x)
    (he : ∀ x, e (lab x) = ReshetikhinTuraev.Component.mk w x) (hsurj : ∀ c, ∃ x, lab x = c)
    (hcyc : ∀ x y, lab x = lab y → (strandPerm w).SameCycle x y)
    {W : (Fin k → YoungDiagram) → AQField} (hW : IsColouredHomfly L W) (μ : Fin k → ℕ) :
    colouredValue m (natWord w) (natLab lab) (fun c => (Std.column (μ c)).shape) =
      ((AQField.a ^ (∑ c, φ c * μ c) *
          AQField.q ^ (-∑ c, φ c * ((μ c : ℤ) * ((μ c : ℤ) - 1))) : AQFieldˣ) : AQField) *
        W fun c => (Std.column (μ c)).shape := by
  classical
  set A : Fin k → YoungDiagram := fun c => (Std.column (μ c)).shape with hA
  refine SymColour.eq_of_forall_exists_specialises (L := RatFunc ℚ) fun B => ?_
  obtain ⟨n, ⟨y, hy, hval⟩, hn⟩ :=
    ((hW A).and (Filter.eventually_ge_atTop (B + ∑ c, μ c))).exists
  have htr : @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra _) (rankParam : RatFunc ℚ) :=
    SymColour.transcendental_t.1
  have ht : Admissible ((hS rankParam n : (RatFunc ℚ)ˣ) ^ 2) :=
    pow_two (hS rankParam n : (RatFunc ℚ)ˣ) ▸ (admissible_and_injective_eval₂
      ((transcendental_int_unit_pow htr).1 (n + 1) n.succ_pos)).1
  have hμ : ∀ c, μ c ≤ n + 1 := fun c => by
    have := Finset.single_le_sum (f := μ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    omega
  have hy' := hy.of_framing φ
  have h1 := LMOV.Cable.zpow_mul_linkValue_eq_value hfc hlab he hsurj hcyc A
    (fun c => (colLen_column (μ c)).trans_le (hμ c)) hy' ht
  have h2 := LMOV.Cable.specialises_colouredValue m (natWord w) (natLab lab) A n ht
  rw [← h1, LMOV.Cable.braidExp_wordBraid_colouredBundled hfc he A le_rfl] at h2
  refine ⟨_, _, _, ?_, ?_, h2, ?_⟩
  · rw [Units.val_pow_eq_pow_val]
    exact SymColour.transcendental_t.2.pow n.succ_pos
  · simp only [Int.natAbs_natCast]
    omega
  have h3 := (SymColour.specialises_zpow_mul (rankParam ^ (n + 1)) ((n + 1 : ℕ) : ℤ)
      (∑ c, φ c * μ c) (-∑ c, φ c * ((μ c : ℤ) * ((μ c : ℤ) - 1)))).mul
    (LMOV.Assembly.specialises_of_hasValueAtRank hval)
  refine (congrArg (SymColour.Specialises _ _) ?_).mp h3
  have hcard : ∀ c, ((A c).card : ℤ) = μ c := fun c => congrArg Nat.cast (Std.card_shape _)
  have hexp : ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) * ∑ c, φ c * μ c +
        -∑ c, φ c * ((μ c : ℤ) * ((μ c : ℤ) - 1))) + linkingCorrection L A =
      (linkingCorrection L A + ∑ c, φ c * ((A c).card : ℤ) ^ 2) +
        ∑ c, IsKnotValue.scaledCasimir (CartanDatum.typeA n) (fun i : Fin n =>
          ((A c).rowLen i : ℤ) - (A c).rowLen ((i : ℕ) + 1)) * φ c := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    rw [add_assoc, ← Finset.sum_add_distrib, add_comm]
    refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
    have := scaledCasimir_column (hμ c)
    rw [hcard c]
    simp only [hA] at this ⊢
    push_cast
    linear_combination (-φ c) * this
  rw [← mul_assoc, ← mul_assoc]
  refine congrArg (· * y) ?_
  change _ * (rankParam : RatFunc ℚ) ^ _ = (rankParam : RatFunc ℚ) ^ _ *
    ((∏ c, (rankParam ^ IsKnotValue.scaledCasimir (CartanDatum.typeA n) fun i : Fin n =>
      ((A c).rowLen i : ℤ) - (A c).rowLen ((i : ℕ) + 1)) ^ (φ c - 0) : (RatFunc ℚ)ˣ) : RatFunc ℚ)
  rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul,
    ← Units.val_mul]
  refine congrArg Units.val ?_
  simp only [sub_zero, ← zpow_mul]
  have hprod : ∀ f : Fin k → ℤ, ∏ c, rankParam ^ f c = rankParam ^ ∑ c, f c := fun f => by
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, zpow_add, ih]
  rw [← zpow_natCast, ← zpow_mul, ← zpow_add, hprod, ← zpow_add, hexp]

end Homfly.ColumnColoured
