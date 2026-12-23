/-
The states of the long figure-eight knot with symmetric colours.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.BraidEntries
import Canon.Lemmas.Homfly.SymmetricColoured.FigureEightEntries

/-!
# The states of the long figure-eight knot

The figure-eight knot is the closure of `σ₀⁻¹ σ₁ σ₀⁻¹ σ₁`.  With the highest monomial on the cut
strand the diagonal entry of this word has a single path.  The file computes it, sums powers of
`q` over the monomials with a given number of boxes of the colour `0`, and turns the resulting
double sum into the cyclotomic sum at `a = v ^ (d + 2)`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.symWord_figureEight_diag`: the entry of the word;
* `Homfly.SymColour.sum_mono_gaussBinom`: the sums over the monomials;
* `Homfly.SymColour.doubleSum_eq_shiftBrc`: the double sum.
-/

noncomputable section

open Finset MelvinMorton QHolonomic

namespace Homfly.SymColour

variable {K : Type*} [Field K] {v : Kˣ}

/-- The word of the figure-eight knot. -/
def figureEightWord : List (Fin (3 - 1) × Bool) :=
  [(0, false), (1, true), (0, false), (1, true)]

/-- A letter on the first two of three strands. -/
theorem symSite_three_zero (v : Kˣ) (f g h : ℕ →₀ ℕ) :
    symSite (k := 3) v (0, false) (Finsupp.single ![f, g, h] 1) =
      Finsupp.mapDomain (fun p => ![p.1, p.2, h]) (symBraidInv v f g) := by
  rw [symSite, Finsupp.linearCombination_single, one_smul]
  have hL : siteLeft ((0 : Fin (3 - 1)), false) = (0 : Fin 3) := rfl
  have hR : siteRight ((0 : Fin (3 - 1)), false) = (1 : Fin 3) := rfl
  simp only [hL, hR, Bool.false_eq_true, if_false]
  congr 1
  funext p j
  fin_cases j <;> rfl

/-- A letter on the last two of three strands. -/
theorem symSite_three_one (v : Kˣ) (f g h : ℕ →₀ ℕ) :
    symSite (k := 3) v (1, true) (Finsupp.single ![f, g, h] 1) =
      Finsupp.mapDomain (fun p => ![f, p.1, p.2]) (symBraid v g h) := by
  rw [symSite, Finsupp.linearCombination_single, one_smul]
  have hL : siteLeft ((1 : Fin (3 - 1)), true) = (1 : Fin 3) := rfl
  have hR : siteRight ((1 : Fin (3 - 1)), true) = (2 : Fin 3) := rfl
  simp only [hL, hR, if_true]
  congr 1
  funext p j
  fin_cases j <;> rfl

/-- The path weight is the sum of the colours of the boxes. -/
theorem pathWeight_eq_sum {L : ℕ} {y : ℕ →₀ ℕ} (hy : ∀ c, L < c → y c = 0) :
    pathWeight y = ∑ c ∈ range (L + 1), y c * c := by
  rw [pathWeight, Finsupp.weight_apply, Finsupp.sum_of_support_subset y (s := range (L + 1))]
  · exact sum_congr rfl fun c _ => by simp
  · intro c hc
    rw [mem_range]
    by_contra h
    exact Finsupp.mem_support_iff.1 hc (hy c (by omega))
  · intro c _
    simp

/-- A monomial of path weight zero is the highest one. -/
theorem eq_top_of_pathWeight_eq_zero {m n : ℕ} {p : Mono m n} (h : pathWeight p.1 = 0) :
    p = Mono.top m n := by
  refine eq_top_of_support fun c hc => mem_singleton.2 ?_
  by_contra hc0
  rw [pathWeight_eq_sum fun c => p.apply_eq_zero, sum_eq_zero_iff] at h
  have hc' : c < m + 1 := by
    by_contra hlt
    exact Finsupp.mem_support_iff.1 hc (p.apply_eq_zero (by omega))
  exact mul_ne_zero (Finsupp.mem_support_iff.1 hc) hc0 (h c (mem_range.2 hc'))

/-- **The entry of the word of the figure-eight knot** at the highest monomial on the cut strand:
the path is unique. -/
theorem symWord_figureEight_diag (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) {m n : ℕ} (x y : Mono m n) :
    symWord (k := 3) v figureEightWord
        (Finsupp.single ![Finsupp.single 0 n, x.1, y.1] 1) ![Finsupp.single 0 n, x.1, y.1] =
      ((v ^ (-2 * ((n : ℤ) * x.1 0)) : Kˣ) : K) *
        (symBraid v (Finsupp.single 0 n) y.1 (Finsupp.single 0 n, y.1) *
          symBraid v x.1 y.1 (x.1, y.1)) := by
  classical
  set t := Finsupp.single 0 n with ht
  have hfirst : symBraidInv v t x.1 =
      Finsupp.single (x.1, t) ((v ^ (-((x.1 0 : ℤ) * n)) : Kˣ) : K) := by
    rw [symBraidInv, if_pos Finsupp.support_single_subset]
    simp [ht]
  let T : (Fin 3 → ℕ →₀ ℕ) → K := fun u =>
    symWord (k := 3) v [(0, false), (1, true)] (Finsupp.single u 1) ![t, x.1, y.1]
  have hT : ∀ p q : ℕ →₀ ℕ, T ![x.1, p, q] = ∑ r ∈ (symBraidInv v x.1 p).support,
      symBraidInv v x.1 p r * if r.1 = t then symBraid v r.2 q (x.1, y.1) else 0 := by
    intro p q
    simp only [T, symWord, LinearMap.comp_apply, LinearMap.id_apply, symSite_three_zero]
    rw [Finsupp.mapDomain, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
    refine sum_congr rfl fun r _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul, symSite_three_one]
    congr 1
    split_ifs with hr
    · rw [hr]
      exact Finsupp.mapDomain_apply (f := fun p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) => ![t, p.1, p.2])
        (fun a b h => Prod.ext (congrFun h 1) (congrFun h 2)) _ (x.1, y.1)
    · rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨u, hu⟩
      exact hr (congrFun hu 0)
  have hmain : T ![x.1, t, y.1] =
      ((v ^ (-((n : ℤ) * x.1 0)) : Kˣ) : K) * symBraid v x.1 y.1 (x.1, y.1) := by
    rw [hT, sum_eq_single (t, x.1)]
    · rw [if_pos rfl, ht, symBraidInv_apply_swap_top hv]
    · intro r hr hne
      rw [if_neg, mul_zero]
      intro h1
      have hc : r.1 + r.2 = x.1 + t := symBraidInv_content x.1 t hr
      rw [h1, add_comm t] at hc
      exact hne (Prod.ext h1 (add_right_cancel hc))
    · intro h
      rw [Finsupp.notMem_support_iff.1 h, zero_mul]
  have hzero : ∀ r ∈ (symBraid v t y.1).support, r ≠ (t, y.1) → T ![x.1, r.1, r.2] = 0 := by
    intro r hr hne
    rw [hT]
    refine sum_eq_zero fun w hw => ?_
    split_ifs with h1
    swap
    · exact mul_zero _
    exfalso
    have hp : r.1 ∈ (range (m + 1)).finsuppAntidiag n :=
      ((Finsupp.mem_supported K _).1 (symBraid_mem v (Mono.top m n) y) hr).1
    have hpw : pathWeight r.1 ≤ pathWeight w.1 := by
      by_contra hlt
      exact Finsupp.mem_support_iff.1 hw (symBraidInv_apply_eq_zero _ _ (not_le.1 hlt))
    rw [h1, ht, pathWeight_single, mul_zero, Nat.le_zero] at hpw
    have htop : r.1 = t :=
      congrArg Subtype.val (eq_top_of_pathWeight_eq_zero (p := (⟨r.1, hp⟩ : Mono m n)) hpw)
    have hc : r.1 + r.2 = t + y.1 := symBraid_content t y.1 hr
    rw [htop] at hc
    exact hne (Prod.ext htop (add_left_cancel hc))
  have hsplit : symWord (k := 3) v figureEightWord (Finsupp.single ![t, x.1, y.1] 1)
      ![t, x.1, y.1] = ((v ^ (-((x.1 0 : ℤ) * n)) : Kˣ) : K) *
        ∑ r ∈ (symBraid v t y.1).support, symBraid v t y.1 r * T ![x.1, r.1, r.2] := by
    rw [figureEightWord, symWord, LinearMap.comp_apply, symSite_three_zero, hfirst,
      Finsupp.mapDomain_single, ← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply,
      smul_eq_mul, symWord, LinearMap.comp_apply, symSite_three_one, Finsupp.mapDomain,
      map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [hsplit, sum_eq_single (t, y.1) (fun r hr hne => by rw [hzero r hr hne, mul_zero])
    (fun h => by rw [Finsupp.notMem_support_iff.1 h, zero_mul]), hmain,
    show -2 * ((n : ℤ) * x.1 0) = -((x.1 0 : ℤ) * n) + -((n : ℤ) * x.1 0) by ring, zpow_add,
    Units.val_mul]
  ring

/-- The monomial with `n - b` boxes of the colour `0` and the others given by `z`. -/
def monoCons (d n b : ℕ) (z : Fin (d + 1) → ℕ) : ℕ →₀ ℕ :=
  content fun c : Fin (d + 2) => (((Fin.cons (n - b) z : Fin (d + 2) → ℕ) c : ℕ) : ℤ)

/-- The entries of `monoCons`. -/
theorem monoCons_apply (d n b : ℕ) (z : Fin (d + 1) → ℕ) (c : Fin (d + 2)) :
    monoCons d n b z c = (Fin.cons (n - b) z : Fin (d + 2) → ℕ) c := by
  rw [monoCons, content_apply_fin, Int.toNat_natCast]

/-- The number of boxes of an index as a sum over the colours. -/
theorem Mono.sum_fin {m n : ℕ} (y : Mono m n) : ∑ c : Fin (m + 1), y.1 (c : ℕ) = n := by
  rw [Fin.sum_univ_eq_sum_range fun c => y.1 c]
  exact (mem_finsuppAntidiag.1 y.2).1

/-- **The sums over the monomials** with a given number of boxes of the colour `0`. -/
theorem sum_mono_gaussBinom (q : K) (d n a : ℕ) (φ : ℕ → K) :
    ∑ y : Mono (d + 1) n, φ (y.1 0) * (q ^ pathWeight y.1 * gaussBinom q (y.1 (d + 1)) a) =
      ∑ b ∈ range (n + 1),
        if a ≤ b then φ (n - b) * (q ^ (b + d * a) * gaussBinom q (d + b) (b - a)) else 0 := by
  classical
  have hpw : ∀ y : Mono (d + 1) n, pathWeight y.1 =
      (∑ i : Fin (d + 1), y.1 ((i : ℕ) + 1)) + ∑ i : Fin (d + 1), (i : ℕ) * y.1 ((i : ℕ) + 1) := by
    intro y
    rw [pathWeight_eq_sum fun c => y.apply_eq_zero, sum_range_succ', mul_zero, add_zero,
      ← Fin.sum_univ_eq_sum_range (fun i => y.1 (i + 1) * (i + 1)), ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have htot : ∀ y : Mono (d + 1) n,
      y.1 0 + ∑ i : Fin (d + 1), y.1 ((i : ℕ) + 1) = n := fun y => by
    have h := y.sum_fin
    rw [Fin.sum_univ_succ] at h
    simpa using h
  have key : ∑ y : Mono (d + 1) n, φ (y.1 0) * (q ^ pathWeight y.1 *
        gaussBinom q (y.1 (d + 1)) a) =
      ∑ b ∈ range (n + 1), φ (n - b) * (q ^ b * ∑ z ∈ Nat.antidiagonalTuple (d + 1) b,
        q ^ (∑ i : Fin (d + 1), (i : ℕ) * z i) * gaussBinom q (z (Fin.last d)) a) := by
    simp only [mul_sum]
    rw [sum_sigma' (range (n + 1))]
    refine sum_bij' (fun y _ => ⟨n - y.1 0, fun i => y.1 ((i : ℕ) + 1)⟩)
      (fun x hx => ⟨monoCons d n x.1 x.2, mem_mono.2 ⟨?_, fun c hc => ?_⟩⟩)
      (fun y _ => ?_) (fun x _ => mem_univ _) (fun y _ => ?_) (fun x hx => ?_) fun y _ => ?_
    · simp only [mem_sigma, mem_range, Nat.mem_antidiagonalTuple] at hx
      rw [Finsupp.sum_of_support_subset _ (s := range (d + 2)) ?_ _ fun _ _ => rfl,
        ← Fin.sum_univ_eq_sum_range fun c => monoCons d n x.1 x.2 c]
      · simp only [monoCons_apply, Fin.sum_univ_succ (n := d + 1), Fin.cons_zero, Fin.cons_succ,
          hx.2]
        omega
      · intro c hc
        rw [mem_range]
        by_contra h
        exact Finsupp.mem_support_iff.1 hc (content_apply_of_le _ (not_lt.1 h))
    · exact content_apply_of_le _ (show d + 2 ≤ c by omega)
    · have := htot y
      simp only [mem_sigma, mem_range, Nat.mem_antidiagonalTuple]
      omega
    · refine Subtype.ext (Finsupp.ext fun c => ?_)
      rcases lt_or_ge c (d + 2) with hc | hc
      · obtain ⟨c, rfl⟩ : ∃ c' : Fin (d + 2), c = c' := ⟨⟨c, hc⟩, rfl⟩
        dsimp only
        rw [monoCons_apply]
        induction c using Fin.cases with
        | zero =>
          have := htot y
          rw [Fin.cons_zero, Fin.val_zero]
          omega
        | succ i => rw [Fin.cons_succ, Fin.val_succ]
      · dsimp only
        rw [monoCons]
        exact (content_apply_of_le _ hc).trans (y.apply_eq_zero (show d + 1 < c by omega)).symm
    · simp only [mem_sigma, mem_range] at hx
      obtain ⟨b, z⟩ := x
      have h0 : monoCons d n b z 0 = n - b := monoCons_apply d n b z 0
      refine Sigma.ext (by dsimp only at hx ⊢; omega) (heq_of_eq (funext fun i => ?_))
      exact (monoCons_apply d n b z i.succ).trans (Fin.cons_succ _ _ _)
    · have := htot y
      dsimp only
      rw [hpw, show n - (n - y.1 0) = y.1 0 by omega, show n - y.1 0 =
        ∑ i : Fin (d + 1), y.1 ((i : ℕ) + 1) by omega, pow_add, Fin.val_last]
      ring
  rw [key]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_antidiagonalTuple_gaussBinom]
  split_ifs with h
  · ring
  · simp

/-- The balanced binomial at `q = v ^ 2`. -/
theorem symBinom_eq_gaussBinom_sq (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (n t : ℕ) :
    ((v ^ ((t : ℤ) * ((n : ℤ) - t)) : Kˣ) : K) * symBinom v n t =
      gaussBinom ((v ^ (2 : ℤ) : Kˣ) : K) n t := by
  rcases lt_or_ge n t with h | h
  · rw [symBinom_eq_zero h, gaussBinom_eq_zero_of_lt _ h, mul_zero]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [symBinom_eq_gaussBinom v hv, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_comm t r,
    gaussBinom_inv (v ^ (2 : ℤ)) r t, sqInv, zpow_neg, ← Units.val_pow_eq_pow_val,
    ← zpow_natCast (v ^ (2 : ℤ)), ← zpow_mul]
  congr 3
  push_cast
  ring

/-- The two products of brackets of the cyclotomic sum at `a = v ^ (d + 2)`. -/
theorem prod_shiftBrc_zpow (v : Kˣ) (d n s : ℕ) :
    ∏ j ∈ range s, shiftBrc (v ^ ((d : ℤ) + 2)) v ((n : ℤ) + j) *
        shiftBrc (v ^ ((d : ℤ) + 2)) v ((j : ℤ) - 1) =
      ((v ^ ((s : ℤ) * (2 * d + 2 + n + s)) : Kˣ) : K) *
        (qPoch (sqInv v) (sqInv v ^ (d + 1)) s *
          qPoch (sqInv v) (sqInv v ^ (d + 1) * sqInv v ^ (n + 1)) s) := by
  induction s with
  | zero => simp [qPoch]
  | succ s ih =>
    have hone : ∀ (t : ℤ) (e : ℕ), (e : ℤ) = (d : ℤ) + 2 + t →
        shiftBrc (v ^ ((d : ℤ) + 2)) v t = ((v ^ (e : ℤ) : Kˣ) : K) * (1 - sqInv v ^ e) := by
      intro t e he
      rw [shiftBrc, mul_sub, mul_one, ← zpow_add, ← he, sqInv, ← Units.val_pow_eq_pow_val,
        ← zpow_natCast (v ^ (-2 : ℤ)), ← Units.val_mul, ← zpow_mul, ← zpow_add, ← zpow_neg]
      congr 3
      ring
    rw [prod_range_succ, ih, qPoch_succ, qPoch_succ, hone _ (d + 2 + n + s) (by push_cast; ring),
      hone _ (d + 1 + s) (by push_cast; ring),
      show (((s + 1 : ℕ) : ℤ)) * (2 * d + 2 + n + ((s + 1 : ℕ) : ℤ)) =
        (s : ℤ) * (2 * d + 2 + n + s) + (((d + 2 + n + s : ℕ) : ℤ) + ((d + 1 + s : ℕ) : ℤ)) by
        push_cast; ring, zpow_add, Units.val_mul, zpow_add, Units.val_mul]
    ring

/-- **The double sum of the states as the cyclotomic sum** at `a = v ^ (d + 2)`. -/
theorem doubleSum_eq_shiftBrc (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (d n : ℕ) :
    ((v ^ (-2 * ((d : ℤ) + 1) * n) : Kˣ) : K) * ∑ b ∈ range (n + 1), ∑ a ∈ range (b + 1),
        ((v ^ (2 : ℤ) : Kˣ) : K) ^ (a * a + a + b + d * a) *
          (gaussBinom ((v ^ (2 : ℤ) : Kˣ) : K) (d + a) a *
            gaussBinom ((v ^ (2 : ℤ) : Kˣ) : K) (d + b) (b - a)) *
          (gammaProd (sqInv v) b (n - b) * gammaProd (sqInv v) (b - a) (n - b)) =
      ∑ s ∈ range (n + 1), qFact v n / (qFact v s * qFact v ((n - s : ℕ) : ℤ)) *
        ∏ j ∈ range s, shiftBrc (v ^ ((d : ℤ) + 2)) v ((n : ℤ) + j) *
          shiftBrc (v ^ ((d : ℤ) + 2)) v ((j : ℤ) - 1) := by
  set q : K := ((v ^ (2 : ℤ) : Kˣ) : K) with hq
  set Q : K := sqInv v with hQ
  set B : K := Q ^ (d + 1) with hB
  have hQ0 : Q ≠ 0 := Units.ne_zero _
  have hqQ : q = Q⁻¹ := by rw [hq, hQ, sqInv, zpow_neg, Units.val_inv_eq_inv_val, inv_inv]
  have hpre : ((v ^ (-2 * ((d : ℤ) + 1) * n) : Kˣ) : K) = B ^ n := by
    rw [hB, hQ, sqInv, ← pow_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast (v ^ (-2 : ℤ)),
      ← zpow_mul]
    congr 2
    push_cast
    ring
  have hinner : ∀ b ∈ range (n + 1), ∀ a ∈ range (b + 1),
      B ^ n * (q ^ (a * a + a + b + d * a) *
        (gaussBinom q (d + a) a * gaussBinom q (d + b) (b - a)) *
        (gammaProd Q b (n - b) * gammaProd Q (b - a) (n - b))) =
      B ^ (n - b) * (B ^ a * Q ^ (a * b))⁻¹ * gaussBinom Q n b * qPoch Q B b * gaussBinom Q b a *
        gammaProd Q (b - a) (n - b) := by
    intro b hb a ha
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 ha))
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hb))
    have htri := gaussBinom_mul_gaussBinom q d a k
    rw [show gaussBinom q (a + k) k = gaussBinom q (a + k) a from (gaussBinom_symm q a k).symm]
      at htri
    have hab := gaussBinom_inv (v ^ (2 : ℤ)) d (a + k)
    have hba := gaussBinom_inv (v ^ (2 : ℤ)) k a
    have hγ := gaussBinom_mul_gammaProd_zero Q (a + k) e
    have hγ' := gaussBinom_mul_gammaProd_zero Q (a + k) d
    rw [add_comm (a + k) d, gaussBinom_symm Q d (a + k)] at hγ'
    rw [← gaussBinom_symm Q (a + k) e] at hγ
    rw [Nat.add_sub_cancel_left a k, Nat.add_sub_cancel_left (a + k) e]
    rw [show ((((v ^ (2 : ℤ) : Kˣ))⁻¹ : Kˣ) : K) = Q by rw [hQ, sqInv, zpow_neg], ← hq] at hab hba
    rw [show k + a = a + k by omega] at hba
    calc _ = B ^ (a + k + e) * q ^ (a * a + a + (a + k) + d * a) *
          (gaussBinom q (d + a) a * gaussBinom q (d + (a + k)) k) *
          (gammaProd Q (a + k) e * gammaProd Q k e) := by ring
      _ = B ^ (a + k + e) * q ^ (a * a + a + (a + k) + d * a) *
          (gaussBinom q (d + (a + k)) (a + k) * gaussBinom q (a + k) a) *
          (gammaProd Q (a + k) e * gammaProd Q k e) := by rw [← add_assoc d a k, htri]
      _ = B ^ (a + k + e) * q ^ (a * a + a + (a + k) + d * a + d * (a + k) + k * a) *
          gaussBinom Q (a + k + e) (a + k) *
          (gaussBinom Q (d + (a + k)) (a + k) * gammaProd Q (a + k) 0) *
          gaussBinom Q (a + k) a * gammaProd Q k e := by
            rw [hab, hba, ← hγ]
            ring
      _ = _ := by
            rw [show gaussBinom Q (d + (a + k)) (a + k) * gammaProd Q (a + k) 0 =
              qPoch Q B (a + k) by
              rw [hB, qPoch_pow_succ, ← hγ'], hqQ, hB]
            simp only [← pow_mul, inv_pow]
            field_simp
            ring
  rw [hpre, mul_sum, sum_congr rfl fun b hb => (mul_sum _ _ _).trans (sum_congr rfl (hinner b hb)),
    sum_figureEight_eq (pow_ne_zero _ hQ0) hQ0]
  refine sum_congr rfl fun s hs => ?_
  have hsn : s ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hs)
  have hfac : qFact v n / (qFact v s * qFact v ((n - s : ℕ) : ℤ)) = symBinom v n s := by
    rw [symBinom_eq, ← Nat.cast_sub hsn, qFactInv_of_nonneg v (Nat.cast_nonneg _),
      qFactInv_of_nonneg v (Nat.cast_nonneg _), div_eq_mul_inv, mul_inv, mul_assoc]
  rw [hfac, symBinom_eq_gaussBinom v hv, prod_shiftBrc_zpow, ← hQ, ← hB]
  have hscal : ((v ^ ((s : ℤ) * ((n : ℤ) - s)) : Kˣ) : K) *
      ((v ^ ((s : ℤ) * (2 * d + 2 + n + s)) : Kˣ) : K) = ((B * Q ^ n) ^ s)⁻¹ := by
    rw [← Units.val_mul, ← zpow_add, hB, ← pow_add, ← pow_mul, hQ, sqInv,
      ← Units.val_pow_eq_pow_val, ← Units.val_inv_eq_inv_val, ← zpow_natCast (v ^ (-2 : ℤ)),
      ← zpow_mul, ← zpow_neg]
    congr 2
    push_cast
    ring
  rw [← hscal]
  ring

end Homfly.SymColour

end
