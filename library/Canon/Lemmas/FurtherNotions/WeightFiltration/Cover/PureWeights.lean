/-
Semi-invariant polynomials without common zeros.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Semi-invariant polynomials without common zeros

A torus acts on an affine space.  For each of its factors a block of coordinates is given, on which
this factor acts with positive weights and the later factors do not act.  After a change of the
torus there are, for each factor, polynomials without common zeros on the points at which no block
vanishes, on which this factor acts with one weight and the others do not act.

## Main results

* `FurtherNotions.WeightFiltration.exists_pureWeights`
-/

open MvPolynomial Function

namespace FurtherNotions.WeightFiltration

variable {ι : Type} {r : ℕ}

/-- An automorphism of the torus that lowers the weights of the factors before `k` by multiples of
the weight of the factor `k`. -/
theorem exists_torusAct_shear (ψ : ι → Fin r → ℤ) (k : Fin r) (N : ℤ) :
    ∃ g : (Fin r → ℂˣ) → Fin r → ℂˣ, Surjective g ∧ (∀ t j, j ≠ k → g t j = t j) ∧
      ∀ t, torusAct (fun i j => if j < k then ψ i j - N * ψ i k else ψ i j) t =
        torusAct ψ (g t) := by
  let P : (Fin r → ℂˣ) → ℂˣ := fun t => ∏ j with j < k, t j ^ (-N)
  have hP : ∀ t c, P (update t k c) = P t := fun t c => Finset.prod_congr rfl fun j hj => by
    rw [update_of_ne (Finset.mem_filter.1 hj).2.ne]
  refine ⟨fun t => update t k (t k * P t), fun s => ⟨update s k (s k * (P s)⁻¹), ?_⟩,
    fun t j hj => update_of_ne hj _ _, fun t => funext fun y => funext fun i => ?_⟩
  · beta_reduce
    rw [hP, update_idem, update_self, inv_mul_cancel_right, update_eq_self]
  · have h1 : ∏ j, t j ^ (if j < k then ψ i j - N * ψ i k else ψ i j) =
        (∏ j, t j ^ ψ i j) * P t ^ ψ i k := by
      rw [← Finset.prod_zpow, Finset.prod_filter, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs
      · rw [sub_eq_add_neg, zpow_add, ← neg_mul, zpow_mul]
      · rw [mul_one]
    have h2 : ∏ j, update t k (t k * P t) j ^ ψ i j = (∏ j, t j ^ ψ i j) * P t ^ ψ i k := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), update_self, mul_zpow, mul_right_comm,
        ← Finset.mul_prod_erase _ (fun j => t j ^ ψ i j) (Finset.mem_univ k)]
      congr 2
      exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [torusAct, torusAct, h1, h2]

/-- The first `b` factors of the torus of `exists_pureWeights`. -/
theorem exists_pureWeights_below [Fintype ι] {ψ : ι → Fin r → ℤ} {B : Fin r → Set ι}
    (hpos : ∀ j, ∀ i ∈ B j, 0 < ψ i j) (hzero : ∀ j, ∀ i ∈ B j, ∀ j', j < j' → ψ i j' = 0)
    (b : ℕ) (hb : b ≤ r) :
    ∃ (ψ' : ι → Fin r → ℤ) (f : (Fin r → ℂˣ) → Fin r → ℂˣ), Surjective f ∧
      (∀ t, torusAct ψ' t = torusAct ψ (f t)) ∧
      (∀ j : Fin r, b ≤ j → ∀ i ∈ B j, 0 < ψ' i j ∧ ∀ j', j < j' → ψ' i j' = 0) ∧
      ∃ D : ℕ, D ≠ 0 ∧ ∀ j : Fin r, j < b → ∀ y, (∀ j, ∃ i ∈ B j, y i ≠ 0) →
        ∃ q : MvPolynomial ι ℂ, ((∀ t x, eval (torusAct ψ' t x) q = (t j : ℂ) ^ D * eval x q) ∧
          ∀ x, eval x q ≠ 0 → ∃ i ∈ B j, x i ≠ 0) ∧ eval y q ≠ 0 := by
  classical
  induction b with
  | zero => exact ⟨ψ, id, surjective_id, fun _ => rfl, fun j _ i hi => ⟨hpos j i hi, hzero j i hi⟩,
      1, one_ne_zero, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ b ih =>
    obtain ⟨ψ₁, f, hf, hψ₁, htri, D, hD, hq⟩ := ih (Nat.le_of_succ_le hb)
    let k : Fin r := ⟨b, hb⟩
    -- the weights of the block become negative for the earlier factors
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i j, ψ₁ i j ≤ N := by
      obtain ⟨M, hM⟩ := (Set.finite_range fun p : ι × Fin r => (ψ₁ p.1 p.2).toNat).bddAbove
      exact ⟨M, fun i j => Int.toNat_le.1 (hM ⟨(i, j), rfl⟩)⟩
    obtain ⟨g, hg, hgk, hψ₂⟩ := exists_torusAct_shear ψ₁ k N
    let M : ℕ := ∏ i, if i ∈ B k then (ψ₁ i k).toNat else 1
    have hM : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
      split_ifs with h
      · exact (Int.pos_iff_toNat_pos.1 (htri k le_rfl i h).1).ne'
      · exact one_ne_zero
    have hgq : ∀ j : Fin r, j < k → ∀ y, (∀ j, ∃ i ∈ B j, y i ≠ 0) → ∃ q : MvPolynomial ι ℂ,
        ((∀ t x, eval (torusAct (fun i j => if j < k then ψ₁ i j - N * ψ₁ i k else ψ₁ i j) t x) q =
          (t j : ℂ) ^ D * eval x q) ∧ ∀ x, eval x q ≠ 0 → ∃ i ∈ B j, x i ≠ 0) ∧ eval y q ≠ 0 :=
      fun j hj y hy => by
        obtain ⟨q, ⟨hq, hqB⟩, hqy⟩ := hq j hj y hy
        exact ⟨q, ⟨fun t x => by rw [hψ₂, hq, hgk t j hj.ne], hqB⟩, hqy⟩
    refine ⟨_, f ∘ g, hf.comp hg, fun t => (hψ₂ t).trans (hψ₁ (g t)), fun j hj i hi => ?_,
      D * M, mul_ne_zero hD hM, fun j hj y hy => ?_⟩
    · have hkj : ∀ j', j ≤ j' → ¬ j' < k := fun j' h => not_lt.2 ((Nat.le_of_succ_le hj).trans h)
      have h := htri j (Nat.le_of_succ_le hj) i hi
      exact ⟨by rw [if_neg (hkj j le_rfl)]; exact h.1, fun j' hj' => by
        rw [if_neg (hkj j' hj'.le)]; exact h.2 j' hj'⟩
    obtain hjk | rfl := (Nat.lt_succ_iff_lt_or_eq.1 hj).imp_right fun h => (Fin.ext h : j = k)
    · obtain ⟨q, ⟨hq, hqB⟩, hqy⟩ := hgq j hjk y hy
      refine ⟨q ^ M, ⟨fun t x => by rw [map_pow, map_pow, hq, mul_pow, pow_mul], fun x hx => ?_⟩, by
        rw [map_pow]; exact pow_ne_zero _ hqy⟩
      rw [map_pow] at hx
      exact hqB x (ne_zero_pow hM hx)
    · obtain ⟨i, hi, hyi⟩ := hy k
      choose! q hq' hqy using fun j (hj : j < k) => hgq j hj y hy
      obtain ⟨hik, hik'⟩ := htri k le_rfl i hi
      obtain ⟨m, hm⟩ : (ψ₁ i k).toNat ∣ M := by
        simpa [hi] using Finset.dvd_prod_of_mem
          (fun i => if i ∈ B k then (ψ₁ i k).toNat else 1) (Finset.mem_univ i)
      have hm' : (M : ℤ) = ψ₁ i k * m := by
        rw [hm, Nat.cast_mul, Int.toNat_of_nonneg hik.le]
      have hm0 : D * m ≠ 0 := mul_ne_zero hD fun h => hM (by rw [hm, h, mul_zero])
      refine ⟨X i ^ (D * m) * ∏ j with j < k, q j ^ (m * (N * ψ₁ i k - ψ₁ i j).toNat),
        ⟨fun t x => ?_, fun x hx => ⟨i, hi, ?_⟩⟩, ?_⟩
      · have hu : (∏ j, t j ^ (if j < k then ψ₁ i j - N * ψ₁ i k else ψ₁ i j)) ^ (D * m) *
            ∏ j with j < k, t j ^ (D * (m * (N * ψ₁ i k - ψ₁ i j).toNat)) = t k ^ (D * M) := by
          have h1 : ∏ j ∈ Finset.univ.erase k,
              t j ^ (if j < k then ψ₁ i j - N * ψ₁ i k else ψ₁ i j) =
                ∏ j with j < k, t j ^ (ψ₁ i j - N * ψ₁ i k) := by
            refine (Finset.prod_subset_one_on_sdiff (fun j hj => ?_) (fun j hj => ?_)
              fun j hj => ?_).symm
            · exact Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hj).2.ne, Finset.mem_univ j⟩
            · simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
                and_true, true_and, not_lt] at hj
              rw [if_neg hj.2.not_gt, hik' j (hj.2.lt_of_ne' hj.1), zpow_zero]
            · rw [if_pos (Finset.mem_filter.1 hj).2]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), if_neg (lt_irrefl k), h1, mul_pow,
            ← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one, mul_one]
          · rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, Nat.cast_mul, Nat.cast_mul, hm']
            congr 1
            ring
          · intro j hj
            have hneg : ((N * ψ₁ i k - ψ₁ i j).toNat : ℤ) = N * ψ₁ i k - ψ₁ i j := by
              refine Int.toNat_of_nonneg (sub_nonneg.2 ((hN i j).trans ?_))
              exact le_mul_of_one_le_right (Nat.cast_nonneg N) hik
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_mul, hneg]
            convert zpow_zero (t j) using 2
            ring
        have hq'' : ∀ j ∈ Finset.univ.filter (· < k), eval (torusAct (fun i j =>
            if j < k then ψ₁ i j - N * ψ₁ i k else ψ₁ i j) t x) (q j) =
              (t j : ℂ) ^ D * eval x (q j) :=
          fun j hj => (hq' j (Finset.mem_filter.1 hj).2).1 t x
        have hu' := congrArg Units.val hu
        rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
          Units.coe_prod _ (Finset.univ.filter (· < k))] at hu'
        rw [map_mul, map_pow, eval_X, map_prod, Finset.prod_congr rfl fun j hj => by
          rw [map_pow, hq'' j hj, mul_pow, ← pow_mul], Finset.prod_mul_distrib, ← hu', map_mul,
          map_pow, eval_X, map_prod, torusAct, mul_pow]
        simp only [map_pow, Units.val_pow_eq_pow_val]
        ring
      · rw [map_mul, map_pow, eval_X] at hx
        exact ne_zero_pow hm0 (left_ne_zero_of_mul hx)
      · rw [map_mul, map_pow, eval_X, map_prod]
        refine mul_ne_zero (pow_ne_zero _ hyi) (Finset.prod_ne_zero_iff.2 fun j hj => ?_)
        rw [map_pow]
        exact pow_ne_zero _ (hqy j (Finset.mem_filter.1 hj).2)

/-- A set of polynomials without common zeros on `Y` has a finite subset with this property. -/
theorem exists_finset_eval_ne_zero [Finite ι] (S : Set (MvPolynomial ι ℂ)) :
    ∃ T : Finset (MvPolynomial ι ℂ), ↑T ⊆ S ∧
      ∀ y, (∃ q ∈ S, eval y q ≠ 0) → ∃ q ∈ T, eval y q ≠ 0 := by
  obtain ⟨T, hTS, hT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1
    (IsNoetherian.noetherian (Ideal.span S))
  refine ⟨T, hTS, fun y ⟨q, hq, hqy⟩ => by_contra fun h => hqy ?_⟩
  push Not at h
  have hle : Ideal.span (T : Set (MvPolynomial ι ℂ)) ≤ RingHom.ker (MvPolynomial.eval y) :=
    Ideal.span_le.2 fun p hp => h p hp
  exact hle ((congrArg (q ∈ ·) hT).mp (Ideal.subset_span hq))

/-- **Pure weights.**  After a change of the torus there are for each of its factors finitely many
polynomials, not all zero at any point at which no block vanishes, which this factor multiplies by
one power and the other factors do not change.  They are zero where the block of the factor
vanishes, and no coordinate has the weight of a factor. -/
theorem exists_pureWeights [Fintype ι] {ψ : ι → Fin r → ℤ} {B : Fin r → Set ι}
    (hpos : ∀ j, ∀ i ∈ B j, 0 < ψ i j) (hzero : ∀ j, ∀ i ∈ B j, ∀ j', j < j' → ψ i j' = 0) :
    ∃ (ψ' : ι → Fin r → ℤ) (f : (Fin r → ℂˣ) → Fin r → ℂˣ), Surjective f ∧
      (∀ t, torusAct ψ' t = torusAct ψ (f t)) ∧ (∀ i j, ψ' i ≠ Pi.single j 1) ∧
      ∃ D : ℕ, D ≠ 0 ∧ ∀ j, ∃ Q : Finset (MvPolynomial ι ℂ),
        (∀ q ∈ Q, (∀ t x, eval (torusAct ψ' t x) q = (t j : ℂ) ^ D * eval x q) ∧
          ∀ x, eval x q ≠ 0 → ∃ i ∈ B j, x i ≠ 0) ∧
        ∀ y, (∀ j, ∃ i ∈ B j, y i ≠ 0) → ∃ q ∈ Q, eval y q ≠ 0 := by
  obtain ⟨ψ₁, f, hf, hψ₁, -, D, hD, hq⟩ := exists_pureWeights_below hpos hzero r le_rfl
  have hsq : ∀ t : Fin r → ℂˣ, torusAct (fun i j => 2 * ψ₁ i j) t = torusAct ψ₁ (t ^ 2) :=
    fun t => by
      funext y i
      simp only [torusAct, zpow_mul, Pi.pow_apply, zpow_ofNat]
  refine ⟨fun i j => 2 * ψ₁ i j, fun t => f (t ^ 2), fun s => ?_, fun t => (hsq t).trans (hψ₁ _),
    fun i j h => ?_, 2 * D, mul_ne_zero two_ne_zero hD, fun j => ?_⟩
  · obtain ⟨t, rfl⟩ := hf s
    choose u hu using fun j => IsAlgClosed.exists_pow_nat_eq (t j : ℂ) two_pos
    have hu0 : ∀ j, u j ≠ 0 := fun j h => (t j).ne_zero (by rw [← hu, h, zero_pow two_ne_zero])
    exact ⟨fun j => Units.mk0 (u j) (hu0 j), congrArg f (funext fun j => Units.ext (hu j))⟩
  · have h' : 2 * ψ₁ i j = _ := congrFun h j
    rw [Pi.single_eq_same] at h'
    omega
  · obtain ⟨Q, hQ, hQ'⟩ := exists_finset_eval_ne_zero
      {q : MvPolynomial ι ℂ | (∀ t x, eval (torusAct ψ₁ t x) q = (t j : ℂ) ^ D * eval x q) ∧
        ∀ x, eval x q ≠ 0 → ∃ i ∈ B j, x i ≠ 0}
    refine ⟨Q, fun q hq => ⟨fun t x => ?_, (hQ hq).2⟩, fun y hy => hQ' y (hq j j.2 y hy)⟩
    rw [hsq, (hQ hq).1, Pi.pow_apply, Units.val_pow_eq_pow_val, pow_mul]

end FurtherNotions.WeightFiltration
