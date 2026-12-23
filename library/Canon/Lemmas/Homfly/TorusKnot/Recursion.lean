/-
Expansion data are the coefficients of the invariants of the spectral curve of a torus knot.
-/
import Canon.Lemmas.Homfly.TorusKnot.Invariants
import Canon.Lemmas.Homfly.TorusKnot.RecursionLocal
import Canon.Lemmas.TopologicalRecursion.BergmanDiagonal
import Canon.Lemmas.TopologicalRecursion.LoopEquation
import Canon.Lemmas.TopologicalRecursion.TwoPoints

/-!
# The recursion for torus knots

By induction on `2 g + n` the stable invariant with one point and the test functions of
`ζ^(K i)` is `(-1)^(n + 1)` times the function with the coefficients `c g · K`.  In the step the
insertion identity becomes an identity of functions meromorphic on the plane, which at a
ramification point is the quadratic loop equation.

## Main results

* `Homfly.TorusKnot.CurveSetting.hasExpansionFunction`: the invariant as a function.
* `Homfly.TorusKnot.CurveSetting.testInvariant_coordTests_eq`: the coefficients of the
  invariants.
* `Homfly.TorusKnot.RecursionSetting.curve`: the standing hypotheses hold for a torus knot.
-/

noncomputable section

namespace Homfly.TorusKnot

open Filter TopologicalRecursion
open scoped Topology

/-- The test functions of the exponents `K` of `ζ`. -/
def coordTests (f lam : ℂ) {n : ℕ} (K : Fin n → ℕ+) : Fin n → ℂ → ℂ := fun i =>
  coordTest (zetaCoord f lam) (K i)

variable {f lam : ℂ} {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}
  {c ins : ℕ → ℤ → List ℕ+ → ℂ}

/-- The invariant of genus `g` with one point and the test functions of `n` exponents has the
coefficients `c g`. -/
def HasExpansionFunction (f lam : ℂ) (dx dy : ℂ → ℂ) (R : Finset ℂ) (σ : ℂ → ℂ → ℂ)
    (c : ℕ → ℤ → List ℕ+ → ℂ) (g n : ℕ) : Prop :=
  ∀ K : Fin n → ℕ+, ∃ w : ℂ → ℂ, w ∈ loopSubmodule σ R ∧
    (∀ s ∉ R, s ≠ 0 → AnalyticAt ℂ w s) ∧ MeromorphicAt w 0 ∧
    (∀ m : ℤ, zetaCoeff f lam w m = c g m (List.ofFn K)) ∧
    ∀ z ∉ R, z ≠ 0 →
      pointed (testInvariant dx dy R σ) g z
          (coordTests f lam K) =
        (-1) ^ (n + 1) * w z

/-! ### Auxiliary facts -/

/-- The test function of the exponent `0` vanishes. -/
theorem coordTest_zero (ρ : ℂ → ℂ) : coordTest ρ 0 = fun _ => 0 := by
  funext z
  rw [coordTest, principalPart_eq_sum (N := 0) fun k _ => residue_eq_zero_of_analyticAt
    (f := fun s => (ρ s ^ 0)⁻¹ * (s - 0) ^ k) (by simp only [pow_zero]; fun_prop)]
  simp

/-- An analytic germ has no exponents `≤ 0`. -/
theorem zetaCoeff_eq_zero_of_analyticAt {f lam : ℂ} {u U : ℂ → ℂ} (hU : AnalyticAt ℂ U 0)
    (hu : u =ᶠ[𝓝[≠] 0] U) {m : ℤ} (hm : m ≤ 0) : zetaCoeff f lam u m = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
  rw [zetaCoeff_congr hu, zetaCoeff]
  simp only [zpow_neg, inv_inv, zpow_natCast]
  exact residue_eq_zero_of_analyticAt
    ((hU.fun_mul (analyticAt_id.pow k)).fun_mul (analyticAt_vPow _ _))

/-- A sum over an antidiagonal without its ends as a sum over an interval of integers. -/
theorem sum_antidiagonal_eq_sum_Icc (F : ℕ → ℕ → ℂ) (h1 : ∀ j, F 0 j = 0) (h2 : ∀ i, F i 0 = 0)
    (n : ℕ) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, F ij.1 ij.2 =
      ∑ i ∈ Finset.Icc (1 : ℤ) ((n : ℤ) - 1), F i.toNat ((n : ℤ) - i).toNat := by
  refine Finset.sum_bij_ne_zero (fun x _ _ => (x.1 : ℤ)) (fun x hx hne => ?_)
    (fun x hx hne y hy hne' e => ?_) (fun i hi hne => ?_) (fun x hx hne => ?_)
  · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have e1 : x.1 ≠ 0 := fun e => hne (by rw [e, h1])
    have e2 : x.2 ≠ 0 := fun e => hne (by rw [e, h2])
    rw [Finset.mem_Icc]
    omega
  · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
    exact Prod.ext (by omega) (by omega)
  · rw [Finset.mem_Icc] at hi
    exact ⟨(i.toNat, ((n : ℤ) - i).toNat),
      Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega), hne, by simp only; omega⟩
  · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    congr 1
    omega

/-- The indices of a full subset list all exponents. -/
theorem ofFn_orderEmb_univ_perm {α : Type*} {n : ℕ} (K : Fin n → α) {J : Finset (Fin n)}
    (hJ : J = Finset.univ) :
    List.Perm (List.ofFn (K ∘ J.orderEmbOfFin rfl)) (List.ofFn K) := by
  rw [← List.map_ofFn, List.ofFn_eq_map (f := K)]
  refine (List.perm_of_nodup_nodup_toFinset_eq (List.nodup_ofFn.2 (J.orderEmbOfFin rfl).injective)
    (List.nodup_finRange n) ?_).map K
  ext i
  rw [List.mem_toFinset, List.mem_ofFn', Finset.range_orderEmbOfFin, Finset.mem_coe, hJ]
  simp

/-- The exponents of a subset add up to at most all of them. -/
theorem sum_orderEmb_le {n : ℕ} (K : Fin n → ℕ+) (J : Finset (Fin n)) :
    ∑ i, ((K (J.orderEmbOfFin rfl i) : ℕ) : ℤ) ≤ ∑ i, ((K i : ℕ) : ℤ) := by
  rw [← Finset.sum_image (f := fun i => ((K i : ℕ) : ℤ)) (s := Finset.univ)
    (g := J.orderEmbOfFin rfl) (fun x _ y _ h => (J.orderEmbOfFin rfl).injective h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => Nat.cast_nonneg _

/-- The exponents of expansion data are at least minus the sum of the further ones. -/
theorem IsExpansion.eq_zero_of_lt {f lam : ℂ} (hc : IsExpansion f lam c ins) (g : ℕ) {n : ℕ}
    (K : Fin n → ℕ+) {i : ℤ} (hi : i < -∑ j, ((K j : ℕ) : ℤ)) : c g i (List.ofFn K) = 0 := by
  have h0 : (0 : ℤ) ≤ ∑ j, ((K j : ℕ) : ℤ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  by_cases hst : 2 ≤ 2 * g + n
  · exact hc.stable_nonpos g _ (by simpa using hst) i (by omega)
  obtain rfl : g = 0 := by omega
  rcases n with _ | _ | n
  · simpa using hc.one_point_nonpos i (by omega)
  · rw [Fin.sum_univ_one] at hi h0
    simp only [List.ofFn_succ, List.ofFn_zero]
    rw [hc.two_point_nonpos _ i (by omega), if_neg (by omega)]
  · omega

/-- The test functions of exponents are admissible. -/
theorem isAdmissible_coordTests (h0 : (0 : ℂ) ∉ R) (f lam : ℂ) {n : ℕ} (K : Fin n → ℕ+) :
    IsAdmissible R (coordTests f lam K) :=
  fun _ _ hb => analyticAt_coordTest (analyticAt_zetaCoord f lam) _ (ne_of_mem_of_not_mem hb h0)

/-- The test functions of a longer tuple of exponents. -/
theorem coordTests_cons (f lam : ℂ) {n : ℕ} (m : ℕ+) (K : Fin n → ℕ+) :
    coordTests f lam (Fin.cons m K) =
      Fin.cons (coordTest (zetaCoord f lam) m) (coordTests f lam K) := by
  funext i
  cases i using Fin.cases <;> rfl

namespace CurveSetting

variable (S : CurveSetting f lam dx dy R σ c ins)
include S

/-- `0` is no ramification point. -/
theorem zero_notMem : (0 : ℂ) ∉ R := fun h => ((S.mem_iff 0).1 h).1 rfl

/-- `dx` is analytic at the ramification points. -/
theorem analyticAt_dx : ∀ a ∈ R, AnalyticAt ℂ dx a :=
  fun a ha => (S.deck a ha).2.2.2.2.1

/-- A point is regular when it is none of `0`, `1`, `λ⁻¹` and no ramification point. -/
theorem isRegularPoint_iff (s : ℂ) :
    IsRegularPoint f lam s ↔ s ∉ (({0, 1, lam⁻¹} : Finset ℂ) ∪ R) := by
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · intro hs
    refine ⟨⟨hs.1, hs.2.1, fun e => ?_⟩, S.notMem_of_isRegularPoint hs⟩
    rcases eq_or_ne lam 0 with rfl | hl0
    · exact hs.1 (by simpa using e)
    · exact hs.2.2.1 (by rw [e, mul_inv_cancel₀ hl0])
  · rintro ⟨⟨h0, h1, h2⟩, hR⟩
    have h2' : lam * s ≠ 1 := fun e => h2 (eq_inv_of_mul_eq_one_right e)
    exact ⟨h0, h1, h2', fun hk => hR ((S.mem_iff s).2 ⟨h0, h1, h2', hk⟩)⟩

/-- A function with the coefficients of the disc is `log V`. -/
theorem zetaCoeff_vLog_mul (m : ℤ) :
    zetaCoeff f lam
        (fun s => vLog lam s * (kern f lam s / s)) m =
      c 0 m [] := by
  rcases le_or_gt m 0 with hm | hm
  · rw [S.expansion.one_point_nonpos m hm]
    refine zetaCoeff_eq_zero_of_analyticAt
      ((analyticAt_dslope_self (analyticAt_vLog lam)).fun_mul
        (analyticAt_kern (f := f) (lam := lam) (a := 0) (by simp) (by simp))) ?_ hm
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    have h : vLog lam s = s * dslope (vLog lam) 0 s := by
      simpa [vLog_zero] using (sub_smul_dslope (vLog lam) 0 s).symm
    rw [h]
    field_simp
  · have hf : f ≠ 0 := S.ne_zero
    have h := zetaCoeff_vLog f lam m
    rw [if_neg (by omega), sub_zero] at h
    rw [S.expansion.one_point m hm, ← h,
      mul_div_cancel_left₀ _ (mul_ne_zero hf (Int.cast_ne_zero.2 (by omega)))]

/-! ### The term of lower genus -/

/-- The term of lower genus: a function on the diagonal with the coefficients of the insertion
identity, minus half of which is the term at conjugate points. -/
theorem exists_genusTerm {g n : ℕ} (hlevel : 2 ≤ 2 * g + n)
    (IH : ∀ g' n', 1 ≤ 2 * g' + n' → 2 * g' + n' < 2 * g + n →
      HasExpansionFunction f lam dx dy R σ c g' n') (K : Fin n → ℕ+) :
    ∃ D : ℂ → ℂ,
      (∀ s, IsRegularPoint f lam s → AnalyticAt ℂ D s) ∧
      MeromorphicAt D 0 ∧
      (∀ m : ℤ, zetaCoeff f lam
        (fun s => D s * (s / kern f lam s)) m =
        (if g = 0 then 0 else
          ∑ i ∈ Finset.Icc 1 (m - 1), c (g - 1) i ((m - i).toNat.toPNat' :: List.ofFn K)) -
        if g = 1 ∧ List.ofFn K = [] ∧ m = 0 then 1 / 12 else 0) ∧
      ∀ a ∈ R, VanishesAt (fun z =>
        2 * ((-1) ^ n * if g = 0 then 0 else
            pointed (testInvariant dx dy R σ) (g - 1) z
              (Fin.cons (pointTest (σ a z)) (coordTests f lam K))) *
            deriv (σ a) z +
          (D z + D (σ a z) * deriv (σ a) z ^ 2)) a := by
  set ρ := zetaCoord f lam with hρdef
  set T := testInvariant dx dy R σ with hT
  have hρ : AnalyticAt ℂ ρ 0 := analyticAt_zetaCoord f lam
  have hρ1 : deriv ρ 0 ≠ 0 := by rw [hρdef, deriv_zetaCoord_zero]; exact one_ne_zero
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · refine ⟨fun _ => 0, fun _ _ => analyticAt_const, MeromorphicAt.const 0 0, fun m => ?_,
      fun a _ => ?_⟩
    · simp [zetaCoeff, residue_eq_zero_of_analyticAt (f := fun _ : ℂ => (0 : ℂ)) analyticAt_const]
    · simpa using vanishesAt_zero
  simp only [if_neg hg.ne']
  by_cases h11 : g = 1 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := h11
    set q : ℂ → ℂ := fun s => kern f lam s / s with hq
    set F0 : ℂ → ℂ := fun z => -(1 / 6) * schwarzianOf (deriv ρ) z * (ρ z / deriv ρ z) with hF0
    have hF0a : AnalyticAt ℂ F0 0 := by
      have := hρ.deriv
      have := hρ.deriv.deriv
      have := hρ.deriv.deriv.deriv
      simp only [hF0, schwarzianOf]
      fun_prop (disch := simp [hρ1])
    have hqan : ∀ s, IsRegularPoint f lam s → AnalyticAt ℂ q s ∧ q s ≠ 0 := fun s hs =>
      ⟨analyticAt_kern_div hs.1 hs.2.1 hs.2.2.1, div_ne_zero hs.2.2.2 hs.1⟩
    have hDan : ∀ s, IsRegularPoint f lam s →
        AnalyticAt ℂ (fun z => -(1 / 6) * schwarzianOf q z) s := fun s hs => by
      obtain ⟨h1, h2⟩ := hqan s hs
      have := h1.deriv
      have := h1.deriv.deriv
      simp only [schwarzianOf]
      fun_prop (disch := assumption)
    have hqm : MeromorphicAt q 0 := (meromorphicAt_kern f lam 0).fun_div (MeromorphicAt.id 0)
    have hDm : MeromorphicAt (fun z => -(1 / 6) * schwarzianOf q z) 0 := by
      have := hqm.deriv
      have := hqm.deriv.deriv
      simp only [schwarzianOf]
      fun_prop
    refine ⟨_, hDan, hDm, fun m => ?_, fun a ha => ?_⟩
    · have he : (fun s => -(1 / 6) * schwarzianOf q s * (s / kern f lam s)) =ᶠ[𝓝[≠] 0]
          fun s => F0 s - 1 / 12 * q s := by
        have hd : ∀ᶠ s in 𝓝[≠] 0, deriv ρ s = q s * ρ s := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_deriv_zetaCoord f lam),
            self_mem_nhdsWithin] with s h (hs : s ≠ 0)
          rw [hρdef, h, hq, zetaCoord]
          field_simp
        filter_upwards [eventually_eventually_nhds_of_nhdsNE hd, eventually_isRegularPoint f lam 0,
          mem_nhdsWithin_of_mem_nhds hρ.eventually_analyticAt,
          mem_nhdsWithin_of_mem_nhds (eventually_zetaCoord_div_deriv f lam),
          hqm.eventually_analyticAt.and
            (eventually_eventually_nhds_of_nhdsNE hqm.eventually_analyticAt)]
          with s e1 hr hρs e2 hqs
        obtain ⟨hqs, hqn⟩ := hqs
        have hq0 := (hqan s hr).2
        have hρ0 : ρ s ≠ 0 := mul_ne_zero hr.1 (Complex.exp_ne_zero _)
        have d1 : deriv (deriv ρ) =ᶠ[𝓝 s] fun w => (deriv q w + q w * q w) * ρ w := by
          filter_upwards [e1.eventually_nhds, hqn, hρs.eventually_analyticAt] with w hw hqw hρw
          rw [Filter.EventuallyEq.deriv_eq hw, (hqw.differentiableAt.hasDerivAt.fun_mul
            hρw.differentiableAt.hasDerivAt).deriv, hw.self_of_nhds]
          ring
        have d2 : deriv (deriv (deriv ρ)) s =
            (deriv (deriv q) s + 3 * q s * deriv q s + q s ^ 3) * ρ s := by
          rw [d1.deriv_eq, (((hqs.deriv.differentiableAt.hasDerivAt).fun_add
            (hqs.differentiableAt.hasDerivAt.fun_mul hqs.differentiableAt.hasDerivAt)).fun_mul
              hρs.differentiableAt.hasDerivAt).deriv, e1.self_of_nhds]
          ring
        have hk : s / kern f lam s = (q s)⁻¹ := by rw [hq]; simp
        simp only [hF0, schwarzianOf]
        rw [hρdef, e2, ← hρdef, hk, d2, d1.self_of_nhds, e1.self_of_nhds]
        field_simp
        ring
      rw [zetaCoeff_congr he, zetaCoeff_sub hF0a.meromorphicAt
        ((MeromorphicAt.const _ 0).fun_mul hqm), zetaCoeff_const_mul hqm, zetaCoeff_kern_div]
      have hL : List.ofFn K = [] := List.ofFn_zero
      have hz : m ≤ 0 → (∑ i ∈ Finset.Icc 1 (m - 1),
          c (1 - 1) i ((m - i).toNat.toPNat' :: List.ofFn K)) = 0 := fun hm => by
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      congr 1
      swap
      · simp
      rcases le_or_gt m 0 with hm | hm
      · rw [hz hm, zetaCoeff_eq_zero_of_analyticAt hF0a EventuallyEq.rfl hm]
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
      rw [← coordCoeff_zetaCoord, ← hρdef, hF0,
        coordCoeff_schwarzian_eq_sum hρ (zetaCoord_zero f lam) hρ1, hL,
        sum_antidiagonal_eq_sum_Icc (fun i j => coordCoeff ρ (deriv (coordTest ρ j)) i)
          (fun j => ?_)
          (fun i => ?_)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Icc] at hi
        set j : ℕ+ := ((k : ℤ) - i).toNat.toPNat' with hj
        have hjv : (j : ℕ) = ((k : ℤ) - i).toNat := by
          rw [hj, Nat.toPNat'_coe, if_pos (by omega)]
        obtain ⟨-, -, -, hco⟩ := S.exists_annulusFunction j
        rw [← hjv, coordCoeff_zetaCoord, ← hco, Int.toNat_of_nonneg (by omega)]
      · rcases j with _ | j
        · simp [coordCoeff, coordTest_zero, residue_eq_zero_of_analyticAt
            (f := fun _ : ℂ => (0 : ℂ)) analyticAt_const]
        · rw [coordCoeff_zetaCoord, Nat.cast_zero, hρdef, zetaCoeff_deriv_coordTest f lam le_rfl,
            if_neg (by omega)]
      · simp [coordCoeff, coordTest_zero, residue_eq_zero_of_analyticAt
          (f := fun _ : ℂ => (0 : ℂ)) analyticAt_const]
    · obtain ⟨h0, h1, h2, hk, hk', hσ⟩ :=
        S.ramification_facts ha
      refine (vanishesAt_oneOne (q := q) (analyticAt_kern_div h0 h1 h2)
        (by simp [hq, hk]) hk' hσ).congr (Eventually.of_forall fun z => ?_)
      simp only [pointed, Nat.sub_self, and_self, if_true, Fin.sum_univ_succ, Finset.univ_eq_empty,
        Finset.sum_empty, add_zero, Fin.cons_zero,
        deriv_pointTest, pow_zero, one_mul]
      ring
  have hst : 2 ≤ 2 * (g - 1) + (n + 1) := by omega
  have hE := isAdmissible_coordTests S.zero_notMem f lam K
  obtain ⟨N, U, V, hU, hV, hUV, hUm, hkm⟩ :=
    exists_testInvariant_pair_eq S.analyticAt_dx S.analyticAt_dy S.deck hρ S.zero_notMem hst hE
  have hcT : ∀ m b, b ∈ R → AnalyticAt ℂ (coordTest ρ m) b := fun m b hb =>
    analyticAt_coordTest hρ m (ne_of_mem_of_not_mem hb S.zero_notMem)
  have hM : ∀ i j : ℕ, (∑ β, coordCoeff ρ (U β) i * coordCoeff ρ (V β) j) =
      (-1) ^ n * if 1 ≤ j then c (g - 1) i (j.toPNat' :: List.ofFn K) else 0 := by
    intro i j
    rw [← hkm]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [if_neg (by omega), mul_zero]
      exact testInvariant_eq_zero_of_apply_eq_zero S.analyticAt_dx S.analyticAt_dy S.deck
        (g := g - 1) (n := n + 1) hst ((hE.cons (hcT 0)).cons (hcT i)) (Fin.succ 0)
        (by rw [Fin.cons_succ, Fin.cons_zero, coordTest_zero])
    rw [if_pos (show 1 ≤ j from hj)]
    obtain ⟨w, -, -, hwm, hwc, hwp⟩ := IH (g - 1) (n + 1) (by omega) (by omega)
      (Fin.cons j.toPNat' K)
    have hj' : (j.toPNat' : ℕ) = j := by rw [Nat.toPNat'_coe, if_pos hj]
    rw [← (coordCoeff_testInvariant S.analyticAt_dx S.analyticAt_dy S.deck hρ S.zero_notMem
      (g := g - 1) (n := n + 1) hst (hE.cons (hcT j))).2 i, coordCoeff_zetaCoord]
    have hev : ∀ᶠ s in 𝓝[≠] 0, T (g - 1) (n + 1 + 1) (Fin.cons (pointTest s)
        (Fin.cons (coordTest ρ j) (coordTests f lam K))) = (-1) ^ n * w s := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (R.finite_toSet.isClosed.isOpen_compl.mem_nhds S.zero_notMem)] with s (hs : s ≠ 0) hsR
      have h := hwp s hsR hs
      rw [coordTests_cons, hj', pointed, if_neg (by omega)] at h
      exact h.trans (by ring)
    rw [zetaCoeff_congr hev, zetaCoeff_const_mul hwm, hwc, List.ofFn_cons]
  have hnz : ∀ a, ∀ᶠ z in 𝓝[≠] a, z ∉ R ∧ z ≠ 0 := fun a =>
    (eventually_isRegularPoint f lam a).mono fun z hz =>
      ⟨S.notMem_of_isRegularPoint hz, hz.1⟩
  have hlin : ∀ m, (fun z => ∑ β, coordCoeff ρ (V β) m * ((-1) ^ n * U β z)) ∈
      loopSubmodule σ R := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine loopSubmodule_congr S.deck (zero_mem _) fun a _ => ?_
      filter_upwards [hnz a] with z hz
      simp only [Pi.zero_apply, mul_left_comm _ ((-1 : ℂ) ^ n), ← Finset.mul_sum]
      rw [← hUm z hz.1, testInvariant_eq_zero_of_apply_eq_zero S.analyticAt_dx S.analyticAt_dy
        S.deck (g := g - 1) (n := n + 1) hst ((hE.cons (hcT 0)).cons fun b hb =>
          analyticAt_pointTest fun e => hz.1 (by subst e; exact hb)) (Fin.succ 0)
        (by rw [Fin.cons_succ, Fin.cons_zero, coordTest_zero]), mul_zero]
    obtain ⟨w, hw, -, -, -, hwp⟩ := IH (g - 1) (n + 1) (by omega) (by omega)
      (Fin.cons m.toPNat' K)
    refine loopSubmodule_congr S.deck hw fun a _ => ?_
    filter_upwards [hnz a] with z hz
    have h := hwp z hz.1 hz.2
    have hm' : (m.toPNat' : ℕ) = m := by rw [Nat.toPNat'_coe, if_pos hm]
    rw [coordTests_cons, hm', pointed, if_neg (by omega), hUm z hz.1] at h
    simp only [mul_left_comm _ ((-1 : ℂ) ^ n), ← Finset.mul_sum]
    rw [h, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨n + 1, by ring⟩, one_mul]
  have hcU : ∀ β i, coordCoeff ρ (fun z => (-1) ^ n * U β z) i = (-1) ^ n * coordCoeff ρ (U β) i :=
    fun β i => coordCoeff_const_mul hρ (hU β 0 S.zero_notMem) _ i
  have hM' : ∀ i j : ℕ, (∑ β, coordCoeff ρ (fun z => (-1) ^ n * U β z) i * coordCoeff ρ (V β) j) =
      if 1 ≤ j then c (g - 1) i (j.toPNat' :: List.ofFn K) else 0 := by
    intro i j
    simp only [hcU, mul_assoc, ← Finset.mul_sum, hM]
    rw [← mul_assoc, ← mul_pow]
    norm_num
  have hzero : ∀ j : ℕ, 1 ≤ j → c (g - 1) ((0 : ℕ) : ℤ) (j.toPNat' :: List.ofFn K) = 0 :=
    fun j _ => S.expansion.stable_nonpos _ _ (by simp; omega) _ (by simp)
  have hsym : ∀ i j, (∑ β, coordCoeff ρ (fun z => (-1) ^ n * U β z) i * coordCoeff ρ (V β) j) =
      ∑ β, coordCoeff ρ (fun z => (-1) ^ n * U β z) j * coordCoeff ρ (V β) i := by
    intro i j
    rw [hM', hM']
    rcases Nat.eq_zero_or_pos i with rfl | hi <;> rcases Nat.eq_zero_or_pos j with rfl | hj
    · rfl
    · rw [if_pos (show 1 ≤ j from hj), if_neg (by omega), hzero j hj]
    · rw [if_pos (show 1 ≤ i from hi), if_neg (by omega), hzero i hi]
    · rw [if_pos (show 1 ≤ j from hj), if_pos (show 1 ≤ i from hi)]
      have h := S.expansion.swap (g - 1) i.toPNat' j.toPNat' (List.ofFn K)
      rw [Nat.toPNat'_coe, if_pos hi, Nat.toPNat'_coe, if_pos hj] at h
      exact h
  obtain ⟨U', V', hU', hV', hdec⟩ :=
    exists_symmetric_decomposition (U := fun β z => (-1) ^ n * U β z)
    S.deck hρ (zetaCoord_zero f lam) hρ1 S.zero_notMem
    (fun β s hs => analyticAt_const.fun_mul (hU β s hs)) hV hlin hsym
  refine ⟨fun x => ∑ β, (-1) ^ n * U β x * V β x, fun s hs => ?_, ?_, fun m => ?_, fun a ha => ?_⟩
  · have hsR := S.notMem_of_isRegularPoint hs
    exact Finset.analyticAt_fun_sum _ fun β _ =>
      (analyticAt_const.fun_mul (hU β s hsR)).fun_mul (hV β s hsR)
  · exact MeromorphicAt.fun_sum fun β _ => ((MeromorphicAt.const _ 0).fun_mul
      (hU β 0 S.zero_notMem).meromorphicAt).fun_mul (hV β 0 S.zero_notMem).meromorphicAt
  · have hUa : ∀ β, AnalyticAt ℂ (fun z => (-1) ^ n * U β z) 0 := fun β =>
      analyticAt_const.fun_mul (hU β 0 S.zero_notMem)
    have hVa : ∀ β, AnalyticAt ℂ (V β) 0 := fun β => hV β 0 S.zero_notMem
    have hneg : ∀ {u : ℂ → ℂ}, AnalyticAt ℂ u 0 → ∀ i : ℤ, i < -((0 : ℕ) : ℤ) →
        zetaCoeff f lam u i = 0 := fun hu i hi =>
      zetaCoeff_eq_zero_of_analyticAt hu EventuallyEq.rfl (by omega)
    rw [if_neg (show ¬(g = 1 ∧ List.ofFn K = [] ∧ m = 0) from fun h => h11 ⟨h.1, by
      simpa using congrArg List.length h.2.1⟩), sub_zero]
    simp only [Finset.sum_mul]
    rw [zetaCoeff_sum _ fun β _ => ((hUa β).meromorphicAt.fun_mul (hVa β).meromorphicAt).fun_mul
      ((show MeromorphicAt (fun s : ℂ => s) 0 from MeromorphicAt.id 0).fun_div
        (meromorphicAt_kern f lam 0))]
    rw [Finset.sum_congr rfl fun β _ => zetaCoeff_mul (hUa β).meromorphicAt (hVa β).meromorphicAt 0
      (hneg (hUa β)) (hneg (hVa β)) m]
    rw [Finset.sum_comm]
    rcases lt_or_ge m 0 with hm | hm
    · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega), Finset.sum_empty,
        Finset.sum_empty]
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    have hF : ∀ i ∈ Finset.Icc (-((0 : ℕ) : ℤ)) ((k : ℤ) + (0 : ℕ)),
        (∑ β, zetaCoeff f lam (fun z => (-1) ^ n * U β z) i * zetaCoeff f lam (V β) ((k : ℤ) - i)) =
          if 1 ≤ ((k : ℤ) - i).toNat then
            c (g - 1) i (((k : ℤ) - i).toNat.toPNat' :: List.ofFn K) else 0 := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
      rw [← hM' u ((k : ℤ) - u).toNat]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hρdef, coordCoeff_zetaCoord, coordCoeff_zetaCoord, Int.toNat_of_nonneg (by omega)]
    rw [Finset.sum_congr rfl hF]
    refine (Finset.sum_subset (fun i hi => ?_) fun i hi hi' => ?_).symm.trans
      (Finset.sum_congr rfl fun i hi => ?_)
    · rw [Finset.mem_Icc] at hi ⊢
      omega
    · rw [Finset.mem_Icc] at hi hi'
      by_cases hz : 1 ≤ ((k : ℤ) - i).toNat
      · obtain rfl : i = 0 := by omega
        rw [if_pos hz]
        exact S.expansion.stable_nonpos _ _ (by simp; omega) _ le_rfl
      · rw [if_neg hz]
    · rw [Finset.mem_Icc] at hi
      rw [if_pos (by omega)]
  · have hev : ∀ᶠ z in 𝓝[≠] a, (z ∉ R ∧ z ≠ 0) ∧ σ a z ∉ R ∧ σ a z ≠ 0 :=
      (hnz a).and ((S.deck a ha).tendsto_nhdsNE.eventually (hnz a))
    refine (VanishesAt.sum Finset.univ fun β _ =>
      vanishesAt_symmetrised (hU' β) (hV' β) ha).congr ?_
    filter_upwards [hev] with z ⟨hz, hzσ⟩
    have e1 := (hdec z hz.1 (σ a z) hzσ.1).1
    have e2 := (hdec z hz.1 (σ a z) hzσ.1).2
    have e3 := (hdec z hz.1 z hz.1).1
    have e4 := (hdec (σ a z) hzσ.1 (σ a z) hzσ.1).1
    have e5 := (hdec (σ a z) hzσ.1 z hz.1).1
    beta_reduce at e1 e2 e3 e4 e5
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [← e1, ← e3, ← e4, ← e5, ← e2, two_mul]
    rw [pointed, if_neg (by omega), show T (g - 1) (n + 1 + 1) (Fin.cons (pointTest z)
      (Fin.cons (pointTest (σ a z)) (coordTests f lam K))) = _ from hUV z hz.1 _ hzσ.1,
      Finset.mul_sum]
    simp only [mul_assoc]

/-! ### The step -/

/-- The step of the induction. -/
theorem hasExpansionFunction_step {g n : ℕ} (hlevel : 2 ≤ 2 * g + n)
    (IH : ∀ g' n', 1 ≤ 2 * g' + n' → 2 * g' + n' < 2 * g + n →
      HasExpansionFunction f lam dx dy R σ c g' n') :
    HasExpansionFunction f lam dx dy R σ c g n := by
  classical
  intro K
  set T := testInvariant dx dy R σ with hT
  set q : ℂ → ℂ := fun s => kern f lam s / s with hq
  set eK := coordTests f lam K with heK
  obtain ⟨w, Φ, Rat, hw, hwan, hwR, hw0, hwc, hwΦ, hRat, hΦm, hRatm, hins, hloc⟩ :=
    S.exists_stableFunction g (List.ofFn K) (by simpa using hlevel)
  obtain ⟨D, hDan, hDm, hDc, hDv⟩ := S.exists_genusTerm hlevel IH K
  refine ⟨w, hw, fun s hs _ => hwan s hs, (hwan 0 S.zero_notMem).meromorphicAt, hwc,
    fun p hp _ => ?_⟩
  rw [pointed, if_neg (by omega)]
  have hA : ∀ (m : ℕ) (J : Finset (Fin n)), ∃ wA : ℂ → ℂ,
      1 ≤ 2 * m + J.card → 2 * m + J.card < 2 * g + n →
      wA ∈ loopSubmodule σ R ∧ (∀ s ∉ R, s ≠ 0 → AnalyticAt ℂ wA s) ∧ MeromorphicAt wA 0 ∧
      (∀ i : ℤ, zetaCoeff f lam wA i = c m i (List.ofFn (K ∘ J.orderEmbOfFin rfl))) ∧
      ∀ z ∉ R, z ≠ 0 →
        pointed T m z (eK ∘ J.orderEmbOfFin rfl) = (-1) ^ (J.card + 1) * wA z := by
    intro m J
    by_cases h : 1 ≤ 2 * m + J.card ∧ 2 * m + J.card < 2 * g + n
    · obtain ⟨wA, hwA⟩ := IH m J.card h.1 h.2 (K ∘ J.orderEmbOfFin rfl)
      exact ⟨wA, fun _ _ => hwA⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose A hA using hA
  have hval : ∀ m ≤ g, ∀ J : Finset (Fin n), ¬((m = 0 ∧ J = ∅) ∨ (m = g ∧ J = Finset.univ)) →
      (1 ≤ 2 * m + J.card ∧ 2 * m + J.card < 2 * g + n) ∧
        (1 ≤ 2 * (g - m) + Jᶜ.card ∧ 2 * (g - m) + Jᶜ.card < 2 * g + n) := by
    intro m hm J hJ
    rw [not_or, not_and, not_and] at hJ
    have hsum : J.card + Jᶜ.card = n := by simp
    have a1 : m = 0 → J.card ≠ 0 := fun h e => hJ.1 h (Finset.card_eq_zero.1 e)
    have a2 : m = g → J.card ≠ n := fun h e => hJ.2 h (Finset.eq_univ_of_card J (by simpa using e))
    omega
  -- the sum over the splittings on the diagonal
  set Sd : ℂ → ℂ := fun x => splittingSum A g x x with hSd
  have hSan : ∀ x, x ∉ R → x ≠ 0 → AnalyticAt ℂ Sd x := fun x h1 h2 => by
    refine Finset.analyticAt_fun_sum _ fun m hm => Finset.analyticAt_fun_sum _ fun J _ => ?_
    by_cases hJ : (m = 0 ∧ J = ∅) ∨ (m = g ∧ J = Finset.univ)
    · simp only [if_pos hJ]
      exact analyticAt_const
    simp only [if_neg hJ]
    obtain ⟨v1, v2⟩ := hval m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) J hJ
    exact ((hA m J v1.1 v1.2).2.1 x h1 h2).fun_mul ((hA (g - m) Jᶜ v2.1 v2.2).2.1 x h1 h2)
  have hSm : MeromorphicAt Sd 0 := by
    refine MeromorphicAt.fun_sum fun m hm => MeromorphicAt.fun_sum fun J _ => ?_
    by_cases hJ : (m = 0 ∧ J = ∅) ∨ (m = g ∧ J = Finset.univ)
    · simp only [if_pos hJ]
      exact MeromorphicAt.const 0 0
    simp only [if_neg hJ]
    obtain ⟨v1, v2⟩ := hval m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) J hJ
    exact (hA m J v1.1 v1.2).2.2.1.fun_mul (hA (g - m) Jᶜ v2.1 v2.2).2.2.1
  set Ns : ℕ := ∑ i, (K i : ℕ) with hNs
  have hNs' : (Ns : ℤ) = ((List.ofFn K).map fun k => ((k : ℕ) : ℤ)).sum := by
    simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_ofFn,
      List.sum_ofFn, hNs, Function.comp_apply]
    push_cast
    rfl
  set F : ℤ → ℕ → Finset (Fin n) → ℂ := fun m x J =>
    ∑ i ∈ Finset.Icc (-(Ns : ℤ)) (m + Ns),
      c x i (List.ofFn (K ∘ J.orderEmbOfFin rfl)) *
        c (g - x) (m - i) (List.ofFn (K ∘ Jᶜ.orderEmbOfFin rfl)) with hF
  have hbound : ∀ (x : ℕ) (J : Finset (Fin n)) (i : ℤ), i < -(Ns : ℤ) →
      c x i (List.ofFn (K ∘ J.orderEmbOfFin rfl)) = 0 := by
    intro x J i hi
    refine S.expansion.eq_zero_of_lt x _ ?_
    have h := sum_orderEmb_le K J
    have hN : (Ns : ℤ) = ∑ i, ((K i : ℕ) : ℤ) := by rw [hNs]; push_cast; rfl
    simp only [Function.comp_apply]
    omega
  have hSc : ∀ m : ℤ, zetaCoeff f lam (fun s => Sd s * (s / kern f lam s)) m =
      ∑ x ∈ Finset.range (g + 1), ∑ J : Finset (Fin n),
        if (x = 0 ∧ J = ∅) ∨ (x = g ∧ J = Finset.univ) then 0 else F m x J := by
    intro m
    have hk : MeromorphicAt (fun s => s / kern f lam s) 0 :=
      (MeromorphicAt.id 0).fun_div (meromorphicAt_kern f lam 0)
    have hterm : ∀ x ∈ Finset.range (g + 1), ∀ J : Finset (Fin n),
        MeromorphicAt (fun s => (if (x = 0 ∧ J = ∅) ∨ (x = g ∧ J = Finset.univ) then 0
          else A x J s * A (g - x) Jᶜ s) * (s / kern f lam s)) 0 := by
      intro x hx J
      by_cases hJ : (x = 0 ∧ J = ∅) ∨ (x = g ∧ J = Finset.univ)
      · simp only [if_pos hJ]
        exact (MeromorphicAt.const 0 0).fun_mul hk
      simp only [if_neg hJ]
      obtain ⟨v1, v2⟩ := hval x (Nat.lt_succ_iff.1 (Finset.mem_range.1 hx)) J hJ
      exact ((hA x J v1.1 v1.2).2.2.1.fun_mul (hA (g - x) Jᶜ v2.1 v2.2).2.2.1).fun_mul hk
    simp only [hSd, splittingSum, Finset.sum_mul]
    rw [zetaCoeff_sum _ fun x hx => MeromorphicAt.fun_sum fun J _ => hterm x hx J]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [zetaCoeff_sum _ fun J _ => hterm x hx J]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases hJ : (x = 0 ∧ J = ∅) ∨ (x = g ∧ J = Finset.univ)
    · simp only [if_pos hJ, zero_mul]
      simp [zetaCoeff, residue_eq_zero_of_analyticAt (f := fun _ : ℂ => (0 : ℂ)) analyticAt_const]
    simp only [if_neg hJ]
    obtain ⟨v1, v2⟩ := hval x (Nat.lt_succ_iff.1 (Finset.mem_range.1 hx)) J hJ
    obtain ⟨-, -, m1, c1, -⟩ := hA x J v1.1 v1.2
    obtain ⟨-, -, m2, c2, -⟩ := hA (g - x) Jᶜ v2.1 v2.2
    rw [zetaCoeff_mul m1 m2 Ns (fun i hi => (c1 i).trans (hbound x J i hi))
      (fun i hi => (c2 i).trans (hbound _ _ i hi)), hF]
    exact Finset.sum_congr rfl fun i _ => by rw [c1, c2]
  have hedge : ∀ m : ℤ, (∑ x ∈ Finset.range (g + 1), ∑ J : Finset (Fin n), F m x J) =
      (∑ x ∈ Finset.range (g + 1), ∑ J : Finset (Fin n),
        if (x = 0 ∧ J = ∅) ∨ (x = g ∧ J = Finset.univ) then 0 else F m x J) +
        2 * ∑ i ∈ Finset.Icc (-(Ns : ℤ)) (m + Ns),
          c 0 i [] * c g (m - i) (List.ofFn K) := by
    intro m
    have hne : ((0 : ℕ), (∅ : Finset (Fin n))) ≠ (g, Finset.univ) := fun h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      have := congrArg Finset.card h2
      simp at this
      omega
    have hF0 : F m 0 ∅ = ∑ i ∈ Finset.Icc (-(Ns : ℤ)) (m + Ns),
        c 0 i [] * c g (m - i) (List.ofFn K) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : List.ofFn (K ∘ (∅ : Finset (Fin n)).orderEmbOfFin rfl) = [] := by simp
      rw [h1, Nat.sub_zero, S.expansion.perm g (m - i) _ _
        (ofFn_orderEmb_univ_perm K Finset.compl_empty)]
    have hFg : F m g Finset.univ = ∑ i ∈ Finset.Icc (-(Ns : ℤ)) (m + Ns),
        c 0 i [] * c g (m - i) (List.ofFn K) := by
      refine Finset.sum_nbij' (fun i => m - i) (fun i => m - i) ?_ ?_ ?_ ?_ fun i _ => ?_
      · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
      · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
      · intro i _; simp
      · intro i _; simp
      have h2 : List.ofFn (K ∘ ((Finset.univ : Finset (Fin n))ᶜ).orderEmbOfFin rfl) = [] :=
        List.ofFn_eq_nil_iff.2 (by simp)
      rw [Nat.sub_self, h2, S.expansion.perm g i _ _ (ofFn_orderEmb_univ_perm K rfl), mul_comm,
        sub_sub_cancel]
    have hsplit : ∀ x (J : Finset (Fin n)), F m x J =
        (if (x = 0 ∧ J = ∅) ∨ (x = g ∧ J = Finset.univ) then 0 else F m x J) +
          if (x = 0 ∧ J = ∅) ∨ (x = g ∧ J = Finset.univ) then F m x J else 0 := fun x J => by
      split_ifs <;> simp
    conv_lhs => rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun J _ => hsplit x J]
    simp only [Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_product', Finset.sum_eq_add ((0 : ℕ), (∅ : Finset (Fin n)))
      (g, Finset.univ) hne]
    · simp only [and_self, true_or, or_true, if_true, hF0, hFg]
      ring
    · rintro ⟨x, J⟩ - ⟨h1, h2⟩
      exact if_neg fun h => h.elim (fun h => h1 (Prod.ext h.1 h.2)) fun h => h2 (Prod.ext h.1 h.2)
    · exact fun h => absurd (by simp) h
    · exact fun h => absurd (by simp) h
  have hinsertion : ∀ m : ℤ, 2 * ins g m (List.ofFn K) =
      (∑ x ∈ Finset.range (g + 1), ∑ J : Finset (Fin n), F m x J) +
        ((if g = 0 then 0 else
          ∑ i ∈ Finset.Icc 1 (m - 1), c (g - 1) i ((m - i).toNat.toPNat' :: List.ofFn K)) -
          if g = 1 ∧ List.ofFn K = [] ∧ m = 0 then 1 / 12 else 0) := by
    intro m
    rw [S.expansion.insertion g (List.ofFn K) (by simpa using hlevel) m, ← hNs',
      sum_splits_ofFn K (fun A B => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal g,
        ∑ i ∈ Finset.Icc (-(Ns : ℤ)) (m + Ns), c x.1 i A * c x.2 (m - i) B)
        fun A A' B B' hA hB => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by
          rw [S.expansion.perm _ _ _ _ hA, S.expansion.perm _ _ _ _ hB],
      Finset.sum_comm (s := Finset.range (g + 1)), ← add_sub_assoc]
    congr 2
    exact Finset.sum_congr rfl fun J _ => Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ∑ i ∈ Finset.Icc (-(Ns : ℤ)) (m + Ns),
        c a i (List.ofFn (K ∘ J.orderEmbOfFin rfl)) *
          c b (m - i) (List.ofFn (K ∘ Jᶜ.orderEmbOfFin rfl))) g
  -- the global identity
  set G : ℂ → ℂ := fun x => 2 * q x ^ 2 * Rat x - (Sd x + D x) with hG
  have hqm : MeromorphicAt q 0 := (meromorphicAt_kern f lam 0).fun_div (MeromorphicAt.id 0)
  have hvm : MeromorphicAt (fun s => vLog lam s * q s) 0 :=
    (analyticAt_vLog lam).meromorphicAt.fun_mul hqm
  have hGm : MeromorphicAt G 0 :=
    (((MeromorphicAt.const 2 0).fun_mul (hqm.fun_pow 2)).fun_mul hRatm).fun_sub (hSm.fun_add hDm)
  have hk : MeromorphicAt (fun s => s / kern f lam s) 0 :=
    (MeromorphicAt.id 0).fun_div (meromorphicAt_kern f lam 0)
  have hG0 : ∀ m : ℤ, zetaCoeff f lam (fun s => G s * (s / kern f lam s)) m = 0 := by
    intro m
    have hwm : MeromorphicAt w 0 := (hwan 0 S.zero_notMem).meromorphicAt
    have he : (fun s => G s * (s / kern f lam s)) =ᶠ[𝓝[≠] 0] fun s =>
        2 * ((Rat s + vLog lam s * Φ s) * (kern f lam s / s)) -
          2 * (vLog lam s * q s * w s * (s / kern f lam s)) -
          (Sd s * (s / kern f lam s) + D s * (s / kern f lam s)) := by
      filter_upwards [hwΦ 0, eventually_isRegularPoint f lam 0] with s e hr
      have := hr.1
      have := hr.2.2.2
      rw [← e]
      simp only [hG, hq]
      field_simp
      ring
    have m1 : MeromorphicAt (fun s => (Rat s + vLog lam s * Φ s) * (kern f lam s / s)) 0 :=
      (hRatm.fun_add ((analyticAt_vLog lam).meromorphicAt.fun_mul hΦm)).fun_mul hqm
    have m2 : MeromorphicAt (fun s => vLog lam s * q s * w s * (s / kern f lam s)) 0 :=
      (hvm.fun_mul hwm).fun_mul hk
    rw [zetaCoeff_congr he, zetaCoeff_sub (((MeromorphicAt.const 2 0).fun_mul m1).fun_sub
        ((MeromorphicAt.const 2 0).fun_mul m2)) ((hSm.fun_mul hk).fun_add (hDm.fun_mul hk)),
      zetaCoeff_sub ((MeromorphicAt.const 2 0).fun_mul m1) ((MeromorphicAt.const 2 0).fun_mul m2),
      zetaCoeff_const_mul m1, zetaCoeff_const_mul m2, zetaCoeff_add (hSm.fun_mul hk)
        (hDm.fun_mul hk), hins, hSc, hDc, hinsertion, hedge]
    have hv : ∀ i, zetaCoeff f lam (fun s => vLog lam s * q s) i = c 0 i [] := S.zetaCoeff_vLog_mul
    rw [zetaCoeff_mul hvm hwm Ns (fun i hi => (hv i).trans
      (S.expansion.one_point_nonpos i (by omega))) (fun i hi => (hwc i).trans
        (S.expansion.stable_nonpos g _ (by simpa using hlevel) i (by omega)))]
    have hwc' : ∀ i, zetaCoeff f lam w i = c g i (List.ofFn K) := hwc
    simp only [hv, hwc']
    ring
  have hG0' : ∀ᶠ s in 𝓝[≠] 0, G s = 0 := by
    filter_upwards [eventually_eq_zero_of_zetaCoeff_eq_zero (hGm.fun_mul hk) hG0,
      eventually_isRegularPoint f lam 0] with s hs hr
    simpa [hr.1, hr.2.2.2] using hs
  have hGz : ∀ s, IsRegularPoint f lam s → G s = 0 := by
    intro s hs
    set B : Finset ℂ := {0, 1, lam⁻¹} ∪ R with hB
    have hiff : ∀ x, IsRegularPoint f lam x ↔ x ∉ B := S.isRegularPoint_iff
    have hconn : IsPreconnected ((B : Set ℂ)ᶜ) :=
      (B.finite_toSet.countable.isConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).isPreconnected
    obtain ⟨z, hz1, hz2⟩ := ((eventually_eventually_nhds_of_nhdsNE hG0').and
      (eventually_isRegularPoint f lam 0)).exists
    have hGan : AnalyticOnNhd ℂ G (B : Set ℂ)ᶜ := fun x hx => by
      have hx' := (hiff x).2 hx
      exact ((analyticAt_const.fun_mul
        ((analyticAt_kern_div hx'.1 hx'.2.1 hx'.2.2.1).fun_pow 2)).fun_mul
        (hRat x hx')).fun_sub
        ((hSan x (S.notMem_of_isRegularPoint hx') hx'.1).fun_add (hDan x hx'))
    exact hGan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn ((hiff z).1 hz2) hz1
      ((hiff s).1 hs)
  -- the loop equations at the ramification points
  have hquad : ∀ a ∈ R, ∃ t, AnalyticAt ℂ t a ∧ t a = 0 ∧ ∀ᶠ z in 𝓝[≠] a,
      testBracket T g eK z (σ a z) * deriv (σ a) z =
        (-1) ^ n * (valueDiff dy z (σ a z) * dx z * w z) +
          t z := by
    intro a ha
    obtain ⟨h0, h1, h2, hk, hk', hσ⟩ :=
      S.ramification_facts ha
    obtain ⟨L, hL, hL', hLv⟩ := S.logBranch a ha
    obtain ⟨⟨H1, hH1, hH1e⟩, hlog⟩ := hloc a ha
    obtain ⟨H, hH, hHe⟩ := hlog L hL hL'
    have hqa : AnalyticAt ℂ q a := analyticAt_kern_div h0 h1 h2
    have hLσ : AnalyticAt ℂ (fun z => L (σ a z)) a :=
      AnalyticAt.fun_comp (by rwa [hσ.1]) hσ.2.1
    have hrest : VanishesAt (fun z => q z ^ 2 * (H z - L (σ a z) * H1 z)) a :=
      ⟨_, (hqa.fun_pow 2).fun_mul (hH.fun_sub (hLσ.fun_mul hH1)),
        by simp [hq, hk], EventuallyEq.rfl⟩
    have hsplitv := vanishesAt_splitting_sum (A := A) (σ := σ) (g := g) (fun m hm J hJ =>
      ⟨(hA m J (hval m hm J hJ).1.1 (hval m hm J hJ).1.2).1,
        (hA (g - m) Jᶜ (hval m hm J hJ).2.1 (hval m hm J hJ).2.2).1⟩) ha
    obtain ⟨t, ht, ht0, hte⟩ := ((hsplitv.add (hDv a ha)).const_mul ((-1) ^ n / 2)).add
      (hrest.const_mul (-(-1) ^ n))
    refine ⟨t, ht, ht0, ?_⟩
    have hreg : ∀ᶠ z in 𝓝[≠] a, IsRegularPoint f lam z := eventually_isRegularPoint f lam a
    filter_upwards [hte, hH1e, hHe, hreg, hσ.tendsto_nhdsNE.eventually hreg, hwΦ a,
      mem_nhdsWithin_of_mem_nhds hσ.2.2.2.1, hLv]
      with z e eH1 eH r1 r2 ew eq0 eL
    have g1 := hGz z r1
    have g2 := hGz _ r2
    have hbr : testBracket T g eK z (σ a z) =
        (if g = 0 then 0 else pointed T (g - 1) z (Fin.cons (pointTest (σ a z)) eK)) +
          (-1) ^ n * splittingSum A g z (σ a z) := by
      rw [testBracket, splittingSum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      by_cases hJ : (m = 0 ∧ J = ∅) ∨ (m = g ∧ J = Finset.univ)
      · rw [if_pos hJ, if_pos hJ, mul_zero]
      rw [if_neg hJ, if_neg hJ]
      obtain ⟨v1, v2⟩ := hval m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) J hJ
      rw [(hA m J v1.1 v1.2).2.2.2.2 z (S.notMem_of_isRegularPoint r1) r1.1,
        (hA (g - m) Jᶜ v2.1 v2.2).2.2.2.2 _ (S.notMem_of_isRegularPoint r2)
          r2.1]
      have hsign : ((-1 : ℂ) ^ (J.card + 1)) * (-1) ^ (Jᶜ.card + 1) = (-1) ^ n := by
        rw [← pow_add, show J.card + 1 + (Jᶜ.card + 1) = n + 2 by
          rw [Finset.card_compl, Fintype.card_fin]
          have : J.card ≤ n := by simpa using J.card_le_univ
          omega, pow_add]
        norm_num
      rw [← hsign]
      ring
    simp only [hG] at g1 g2
    have hsq : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hkey : valueDiff dy z (σ a z) * dx z * w z =
        (L z - L (σ a z)) * (q z ^ 2 * Φ z) := by
      rw [eL, ← ew]
      simp only [hq]
      ring
    rw [hbr, hkey, ← e, ← eH, ← eH1]
    set TT := if g = 0 then 0 else pointed T (g - 1) z (Fin.cons (pointTest (σ a z)) eK) with hTT
    have g2' : 2 * q z ^ 2 * Rat (σ a z) =
        (Sd (σ a z) + D (σ a z)) * deriv (σ a) z ^ 2 := by
      have eq0' : q (σ a z) * deriv (σ a) z = q z := eq0
      linear_combination (-(2 * Rat (σ a z)) * (q (σ a z) * deriv (σ a) z + q z)) * eq0' +
        deriv (σ a) z ^ 2 * g2
    simp only [hSd] at g1 g2'
    linear_combination ((-1 : ℂ) ^ n / 2) * g1 + ((-1 : ℂ) ^ n / 2) * g2' -
      (TT * deriv (σ a) z) * hsq
  have hlin : ∀ a ∈ R, ∃ h, AnalyticAt ℂ h a ∧
      ∀ᶠ z in 𝓝[≠] a, w z + w (σ a z) * deriv (σ a) z = h z := fun a ha => by
    obtain ⟨t, ht, -, hte⟩ := hw a ha
    exact ⟨t, ht, hte⟩
  refine (testInvariant_cons_pointTest_eq S.analyticAt_dx
    (fun a ha => (S.deck a ha).2.2.2.2.2.1) (fun a ha => (S.deck a ha).2.2.2.2.2.2)
    S.analyticAt_dy S.dy_ne_zero S.deck hlevel eK hwan hwR hw0 hlin hquad hp).trans ?_
  rw [pow_succ]
  ring

/-- **The invariants at one point and the test functions of exponents** have the coefficients of
the expansion data. -/
theorem hasExpansionFunction : ∀ g n : ℕ, 1 ≤ 2 * g + n →
    HasExpansionFunction f lam dx dy R σ c g n := by
  suffices h : ∀ N g n, 2 * g + n = N → 1 ≤ N → HasExpansionFunction f lam dx dy R σ c g n from
    fun g n => h _ g n rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro g n hN h1
    rcases eq_or_ne (2 * g + n) 1 with h | h
    · obtain rfl : g = 0 := by omega
      obtain rfl : n = 1 := by omega
      intro K
      obtain ⟨hw, hwan, hwm, hwc⟩ := S.exists_annulusFunction (K 0)
      refine ⟨_, hw, fun s _ hs => hwan s hs, hwm, fun m => ?_, fun z _ _ => ?_⟩
      · simpa [List.ofFn_succ] using hwc m
      · simp [pointed, coordTests]
    · exact S.hasExpansionFunction_step (by omega) fun g' n' h' hlt =>
        ih _ (hN ▸ hlt) g' n' rfl h'

/-- **The coefficients of the invariants** are the expansion data, with the sign of the parity
of the number of points. -/
theorem testInvariant_coordTests_eq {g n : ℕ} (h : 2 ≤ 2 * g + n) (m : ℕ+) (K : Fin n → ℕ+) :
    testInvariant dx dy R σ g (n + 1)
        (coordTests f lam (Fin.cons m K)) =
      (-1) ^ (n + 1) * c g (m : ℕ) (List.ofFn K) := by
  obtain ⟨w, -, -, hwm, hwc, hwp⟩ := S.hasExpansionFunction g n (by omega) K
  rw [coordTests_cons, ← (coordCoeff_testInvariant S.analyticAt_dx S.analyticAt_dy S.deck
    (analyticAt_zetaCoord f lam) S.zero_notMem h (isAdmissible_coordTests S.zero_notMem f lam K)).2
      (m : ℕ), coordCoeff_zetaCoord, ← hwc, ← zetaCoeff_const_mul hwm]
  refine zetaCoeff_congr ?_ _
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (R.finite_toSet.isClosed.isOpen_compl.mem_nhds S.zero_notMem)] with s (hs : s ≠ 0) hsR
  have hp := hwp s hsR hs
  rwa [pointed, if_neg (by omega)] at hp

end CurveSetting

/-! ### The curve of the torus knot -/

/-- The standing hypotheses of the recursion for the torus knot. -/
structure RecursionSetting (P Q : ℕ) (l : ℂˣ) (cy dd : ℤ) (R : Finset ℂ) (σ : ℂ → ℂ → ℂ)
    (c ins : ℕ → ℤ → List ℕ+ → ℂ) : Prop where
  /-- `P` is positive. -/
  pos_left : 0 < P
  /-- `Q` is positive. -/
  pos_right : 0 < Q
  /-- The framing condition. -/
  bezout : (P : ℤ) * dd + (Q : ℤ) * cy = 1
  /-- `λ ≠ 1`. -/
  sq_ne_one : (l : ℂ) ^ 2 ≠ 1
  /-- `R` consists of the ramification points. -/
  mem_iff : ∀ s, s ∈ R ↔ s ≠ 0 ∧ s ≠ 1 ∧ (l : ℂ) ^ 2 * s ≠ 1 ∧ spectralDx P Q l s = 0
  /-- They are simple. -/
  deriv_ne_zero : ∀ a ∈ R, deriv (spectralDx P Q l) a ≠ 0
  /-- `σ` gives the conjugations. -/
  deck : ∀ a ∈ R, IsDeckInvolution (spectralDx P Q l) a (σ a)
  /-- `c` and `ins` are expansion data. -/
  expansion : IsExpansion ((Q : ℂ) / P) ((l : ℂ) ^ 2) c ins

/-- The curve of a torus knot is a curve of expansion data: `dx = P dζ / ζ`, `f = Q / P`,
`λ = l²`. -/
theorem RecursionSetting.curve {P Q : ℕ} {l : ℂˣ} {cy dd : ℤ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}
    {c ins : ℕ → ℤ → List ℕ+ → ℂ} (S : RecursionSetting P Q l cy dd R σ c ins) :
    CurveSetting ((Q : ℂ) / P) ((l : ℂ) ^ 2) (spectralDx P Q l) (spectralDy cy dd l) R σ c
      ins where
  ne_zero := div_ne_zero (Nat.cast_ne_zero.2 S.pos_right.ne') (Nat.cast_ne_zero.2 S.pos_left.ne')
  ne_one := S.sq_ne_one
  nondegenerate := Or.inl (pow_ne_zero 2 l.ne_zero)
  mem_iff s := by
    rw [S.mem_iff]
    refine and_congr_right fun h0 => and_congr_right fun h1 => and_congr_right fun h2 => ?_
    rw [spectralDx_eq_mul_kern_div S.pos_left.ne' l h0 h1 h2]
    simp [h0, S.pos_left.ne']
  deck := S.deck
  deck_kern a ha := isDeckInvolution_kern_div S.pos_left.ne' ((S.mem_iff a).1 ha).1
    ((S.mem_iff a).1 ha).2.1 ((S.mem_iff a).1 ha).2.2.1 (S.deck a ha)
  analyticAt_dy _ ha := analyticAt_spectralDy_of_mem S.mem_iff cy dd ha
  dy_ne_zero a ha e := by
    obtain ⟨a0, a1, a2, a3⟩ := (S.mem_iff a).1 ha
    have h := mul_spectralDy_of_spectralDx_eq_zero S.bezout a0 a1 a2 a3
    rw [e, mul_zero] at h
    exact one_div_ne_zero a0 h.symm
  logBranch a ha := by
    obtain ⟨h0, h1, h2, -⟩ := (S.mem_iff a).1 ha
    obtain ⟨L, hL, hL', hLv⟩ := exists_logBranch_valueDiff S.bezout h0 h1 h2 (S.deck a ha)
    refine ⟨L, hL, hL', ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hLv,
      eventually_isRegularPoint ((Q : ℂ) / P) ((l : ℂ) ^ 2) a] with z e r
    rw [← e, spectralDx_eq_mul_kern_div S.pos_left.ne' l r.1 r.2.1 r.2.2.1]
    ring
  expansion := S.expansion

end Homfly.TorusKnot
