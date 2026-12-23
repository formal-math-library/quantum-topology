/-
Lieb–Robinson bounds for time-dependent interactions.
-/
import Canon.Lemmas.LatticeDynamics.LocalNet
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Lieb–Robinson bound

For local algebras that commute when their sets of sites are disjoint and a finite family of time-dependent terms, each supported on a finite
set of sites, whose sum of bounds over the terms through two sites is at most `K F(x, y)` for a
weight `F` closed under convolution with constant `C`, the commutator of an evolved observable with
a fixed one grows at most like `(exp (2 K C t) - 1) / C` times the sum of `F` over the two supports.

* `LatticeDynamics.norm_commutator_evolution_le`: the bound.
-/

open Set Finset
open scoped NNReal

namespace LatticeDynamics

variable {V : Type*} [DecidableEq V] {A : Type*} [CStarAlgebra A]

/-- The norm of a commutator is at most twice the product of the norms. -/
theorem norm_commutator_le (a b : A) : ‖a * b - b * a‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  calc ‖a * b - b * a‖ ≤ ‖a * b‖ + ‖b * a‖ := norm_sub_le _ _
    _ ≤ ‖a‖ * ‖b‖ + ‖b‖ * ‖a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖a‖ * ‖b‖ := by ring

/-- A sum over the terms meeting `X` of a weight summed over their supports is at most the
convolution of the pair weight with that weight. -/
theorem sum_meeting_le {ι : Type*} [Fintype ι] (S : ι → Finset V) {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    {F : V → V → ℝ} {K : ℝ}
    (hK : ∀ x y, ∑ i ∈ univ.filter (fun i => x ∈ S i ∧ y ∈ S i), b i ≤ K * F x y)
    {g : V → ℝ} (hg : ∀ z, 0 ≤ g z) (W X : Finset V) (hW : ∀ i, S i ⊆ W) :
    ∑ i ∈ univ.filter (fun i => (S i ∩ X).Nonempty), b i * ∑ z ∈ S i, g z ≤
      ∑ x ∈ X, ∑ z ∈ W, K * F x z * g z := by
  have hnn : ∀ i, 0 ≤ b i * ∑ z ∈ S i, g z :=
    fun i => mul_nonneg (hb i) (sum_nonneg fun z _ => hg z)
  calc ∑ i ∈ univ.filter (fun i => (S i ∩ X).Nonempty), b i * ∑ z ∈ S i, g z
      ≤ ∑ i, ∑ x ∈ X, if x ∈ S i then b i * ∑ z ∈ S i, g z else 0 := by
        rw [sum_filter]
        refine sum_le_sum fun i _ => ?_
        split_ifs with h
        · obtain ⟨x, hx⟩ := h
          rw [Finset.mem_inter] at hx
          calc b i * ∑ z ∈ S i, g z = if x ∈ S i then b i * ∑ z ∈ S i, g z else 0 := by
                rw [if_pos hx.1]
            _ ≤ _ := single_le_sum (f := fun x => if x ∈ S i then b i * ∑ z ∈ S i, g z else 0)
                (fun y _ => by split_ifs <;> first | exact hnn i | exact le_rfl) hx.2
        · exact sum_nonneg fun y _ => by split_ifs <;> first | exact hnn i | exact le_rfl
    _ = ∑ x ∈ X, ∑ z ∈ W, (∑ i ∈ univ.filter (fun i => x ∈ S i ∧ z ∈ S i), b i) * g z := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        simp_rw [sum_filter, sum_mul]
        rw [sum_comm (γ := V)]
        refine sum_congr rfl fun i _ => ?_
        by_cases hx : x ∈ S i
        · simp only [hx, if_true, true_and, mul_sum, ite_mul, zero_mul]
          rw [← sum_filter]
          refine sum_congr ?_ fun _ _ => rfl
          ext z
          simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨hW i h, h⟩, fun h => h.2⟩
        · simp [hx]
    _ ≤ ∑ x ∈ X, ∑ z ∈ W, K * F x z * g z :=
        sum_le_sum fun x _ => sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hK x z) (hg z)

section

variable {P : Finset V → StarSubalgebra ℂ A}
  (hP : ∀ ⦃X Y : Finset V⦄, Disjoint X Y → ∀ a ∈ P X, ∀ b ∈ P Y, Commute a b) {ι : Type*}
  [Fintype ι]
  {S : ι → Finset V} {Φ : ι → ℝ → A} (hmem : ∀ i t, Φ i t ∈ P (S i))
  (hsa : ∀ i t, IsSelfAdjoint (Φ i t)) (hcont : ∀ i, Continuous (Φ i)) {b : ι → ℝ}
  (hb : ∀ i t, ‖Φ i t‖ ≤ b i) {U : ℝ → A} {s : ℝ} (hU1 : U s = 1) (hUu : ∀ t, U t ∈ unitary A)
  (hU : ∀ t, HasDerivAt U (generatorField (fun r => ∑ i, Φ i r) t (U t)) t)

include hP hmem hsa hcont hb hU1 hUu hU

/-- The basic integral inequality: the growth of a commutator is driven by the evolved terms that
meet the support of the observable. -/
theorem norm_commutator_evolution_le_integral {t : ℝ} (hst : s ≤ t) {X : Finset V} {a : A}
    (ha : a ∈ P X) (B : A) :
    ‖(star (U t) * a * U t) * B - B * (star (U t) * a * U t)‖ ≤ ‖a * B - B * a‖ +
      ∫ r in s..t, 2 * ‖a‖ * ∑ i ∈ univ.filter (fun i => (S i ∩ X).Nonempty),
        ‖(star (U r) * Φ i r * U r) * B - B * (star (U r) * Φ i r * U r)‖ := by
  set I := univ.filter (fun i => (S i ∩ X).Nonempty)
  set τ : ℝ → A → A := fun r x => star (U r) * x * U r with hτ
  set g : ℝ → A := fun r => ∑ i ∈ I, τ r (Φ i r) with hg
  have hUc : Continuous U := continuous_iff_continuousAt.2 fun r => (hU r).continuousAt
  have hDsa : ∀ r, IsSelfAdjoint (∑ i, Φ i r) := fun r => by
    simp [isSelfAdjoint_iff, star_sum, (hsa _ r).star_eq]
  have hgsa : ∀ r, IsSelfAdjoint (g r) := fun r => by
    simp [isSelfAdjoint_iff, hg, hτ, star_sum, star_mul, (hsa _ r).star_eq, mul_assoc]
  have hτc : ∀ i, Continuous fun r => τ r (Φ i r) := fun i => (hUc.star.mul (hcont i)).mul hUc
  have hgc : Continuous g := continuous_finsetSum _ fun i _ => hτc i
  have hb0 : 0 ≤ ∑ i ∈ I, b i := sum_nonneg fun i _ => (norm_nonneg _).trans (hb i 0)
  have hgb : ∀ r, ‖-g r‖ ≤ ((⟨_, hb0⟩ : ℝ≥0) : ℝ) := fun r => by
    rw [norm_neg]
    exact norm_sum_le_of_le _ fun i _ => (norm_star_mul_mul_le (hUu r) _).trans (hb i r)
  obtain ⟨W, hW1, hWu, hW, -, -⟩ :=
    exists_propagator hgc.neg (fun r => (hgsa r).neg) hgb
  set c : ℝ → A := fun r => τ r a with hc
  set f : ℝ → A := fun r => c r * B - B * c r with hf
  have hc' : ∀ r, HasDerivAt c (Complex.I • (g r * c r - c r * g r)) r := fun r => by
    refine (hasDerivAt_conj hDsa (hU r) (hasDerivAt_const r a)).congr_deriv ?_
    have hcomm : (∑ i, Φ i r) * a - a * (∑ i, Φ i r)
        = (∑ i ∈ I, Φ i r) * a - a * (∑ i ∈ I, Φ i r) := by
      simp only [sum_mul, mul_sum, ← sum_sub_distrib]
      refine (sum_subset (subset_univ I) fun i _ hi => ?_).symm
      rw [sub_eq_zero]
      refine (hP ?_ (Φ i r) (hmem i r) a ha).eq
      simpa [I, Finset.not_nonempty_iff_eq_empty, Finset.disjoint_iff_inter_eq_empty] using hi
    have hinv : ∀ x y : A, τ r (x * y) = τ r x * τ r y := fun x y => by
      simp only [hτ, mul_assoc]
      rw [← mul_assoc (U r) (star (U r)), Unitary.mul_star_self_of_mem (hUu r), one_mul]
    have hgr : g r = τ r (∑ i ∈ I, Φ i r) := by simp [hg, hτ, sum_mul, mul_sum]
    rw [add_zero, hcomm, hgr, hc, ← hinv, ← hinv]
    simp only [hτ, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
  set G : ℝ → A := fun r => g r * B - B * g r with hG
  have hd : ∀ r, HasDerivAt (fun r => star (W s r) * f r * W s r)
      (star (W s r) * (-(Complex.I • (c r * G r - G r * c r))) * W s r) r := fun r => by
    refine (hasDerivAt_conj (fun r => (hgsa r).neg) (hW s r)
      (((hc' r).mul_const B).sub ((hc' r).const_mul B))).congr_deriv ?_
    congr 2
    simp only [Pi.sub_apply, hG, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, neg_mul, mul_neg,
      smul_sub, smul_neg, mul_assoc]
    abel
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun r => (hc' r).continuousAt
  have hGc : Continuous G := (hgc.mul continuous_const).sub (continuous_const.mul hgc)
  have hWc : Continuous (W s) := continuous_iff_continuousAt.2 fun r => (hW s r).continuousAt
  have hd'c : Continuous fun r =>
      star (W s r) * (-(Complex.I • (c r * G r - G r * c r))) * W s r :=
    (hWc.star.mul (((hcc.mul hGc).sub (hGc.mul hcc)).const_smul Complex.I).neg).mul hWc
  have hint : Continuous fun r => 2 * ‖a‖ * ∑ i ∈ I, ‖τ r (Φ i r) * B - B * τ r (Φ i r)‖ :=
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (((hτc i).mul continuous_const).sub (continuous_const.mul (hτc i))).norm)
  have hkey := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (hd'c.intervalIntegrable s t)
  have hfs : f s = a * B - B * a := by simp [hf, hc, hτ, hU1]
  calc ‖f t‖ = ‖star (W s t) * f t * W s t‖ := by
        rw [CStarRing.norm_mul_mem_unitary _ (hWu s t),
          CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hWu s t))]
    _ = ‖f s + ∫ r in s..t, star (W s r) * (-(Complex.I • (c r * G r - G r * c r))) * W s r‖ := by
        rw [hkey, hW1, star_one, one_mul, mul_one, add_sub_cancel]
    _ ≤ ‖f s‖ + ∫ r in s..t, 2 * ‖a‖ * ∑ i ∈ I, ‖τ r (Φ i r) * B - B * τ r (Φ i r)‖ := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        refine intervalIntegral.norm_integral_le_of_norm_le hst
          (.of_forall fun r _ => ?_) (hint.intervalIntegrable s t)
        refine (norm_star_mul_mul_le (hWu s r) _).trans ?_
        rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
        refine (norm_commutator_le (c r) (G r)).trans ?_
        have h1 : ‖G r‖ ≤ ∑ i ∈ I, ‖τ r (Φ i r) * B - B * τ r (Φ i r)‖ := by
          simp only [hG, hg, sum_mul, mul_sum, ← sum_sub_distrib]
          exact norm_sum_le _ _
        have h2 : ‖c r‖ ≤ ‖a‖ := norm_star_mul_mul_le (hUu r) a
        gcongr
    _ = _ := by rw [hfs]

/-- The Lieb–Robinson bound forward in time. -/
theorem norm_commutator_evolution_le_forward {F : V → V → ℝ} (hF : ∀ x y, 0 ≤ F x y) {C : ℝ}
    (hC : 0 < C) (hconv : ∀ (x y : V) (W : Finset V), ∑ z ∈ W, F x z * F z y ≤ C * F x y) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ x y, ∑ i ∈ univ.filter (fun i => x ∈ S i ∧ y ∈ S i), b i ≤ K * F x y)
    {Y : Finset V} {B : A} (hB : B ∈ P Y) {X : Finset V} {a : A} (ha : a ∈ P X) {t : ℝ}
    (hst : s ≤ t) :
    ‖(star (U t) * a * U t) * B - B * (star (U t) * a * U t)‖ ≤ ‖a * B - B * a‖ +
      2 * ‖a‖ * ‖B‖ * ((Real.exp (2 * K * C * (t - s)) - 1) / C * ∑ x ∈ X, ∑ y ∈ Y, F x y) := by
  classical
  set M := ∑ i, b i
  have hb0 : ∀ i, 0 ≤ b i := fun i => (norm_nonneg _).trans (hb i 0)
  have hM : 0 ≤ M := sum_nonneg fun i _ => hb0 i
  set p : ℝ → ℝ := fun r => (Real.exp (2 * K * C * r) - 1) / C with hp
  have hUc : Continuous U := continuous_iff_continuousAt.2 fun r => (hU r).continuousAt
  suffices h : ∀ (n : ℕ) (X : Finset V) (a : A), a ∈ P X → ∀ t, s ≤ t →
      ‖(star (U t) * a * U t) * B - B * (star (U t) * a * U t)‖ ≤ ‖a * B - B * a‖ +
        2 * ‖a‖ * ‖B‖ * (p (t - s) * ∑ x ∈ X, ∑ y ∈ Y, F x y +
          (2 * M * (t - s)) ^ n / n.factorial) by
    refine ge_of_tendsto' (x := Filter.atTop) ?_ fun n => h n X a ha t hst
    simpa using ((((FloorSemiring.tendsto_pow_div_factorial_atTop (2 * M * (t - s))).const_add
      (p (t - s) * ∑ x ∈ X, ∑ y ∈ Y, F x y)).const_mul (2 * ‖a‖ * ‖B‖)).const_add ‖a * B - B * a‖)
  intro n
  induction n with
  | zero =>
    intro X a _ t ht
    have hp0 : 0 ≤ p (t - s) :=
      div_nonneg (sub_nonneg.2 (Real.one_le_exp (by have := sub_nonneg.2 ht; positivity))) hC.le
    have h0 : 0 ≤ p (t - s) * ∑ x ∈ X, ∑ y ∈ Y, F x y :=
      mul_nonneg hp0 (sum_nonneg fun x _ => sum_nonneg fun y _ => hF x y)
    refine le_add_of_nonneg_of_le (norm_nonneg _) ((norm_commutator_le _ _).trans ?_)
    have h1 := norm_star_mul_mul_le (hUu t) a
    calc 2 * ‖star (U t) * a * U t‖ * ‖B‖ ≤ 2 * ‖a‖ * ‖B‖ * 1 := by rw [mul_one]; gcongr
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa using h0
  | succ n ih =>
    intro X a ha t ht
    refine (norm_commutator_evolution_le_integral hP hmem hsa hcont hb hU1 hUu hU ht ha B).trans
      (add_le_add le_rfl ?_)
    set I := univ.filter (fun i => (S i ∩ X).Nonempty)
    set σF := ∑ x ∈ X, ∑ y ∈ Y, F x y
    set W := univ.biUnion S with hW
    have hW' : ∀ i, S i ⊆ W := fun i => subset_biUnion_of_mem S (mem_univ i)
    have hsum : ∀ q : ℝ, 0 ≤ q →
        ∑ i ∈ I, b i * ∑ z ∈ S i, ((if z ∈ Y then 1 else 0) + q * ∑ y ∈ Y, F z y)
          ≤ K * (1 + C * q) * σF := fun q hq => by
      refine (sum_meeting_le S hb0 hK (g := fun z => (if z ∈ Y then 1 else 0) +
        q * ∑ y ∈ Y, F z y) (fun z => add_nonneg (by split_ifs <;> norm_num)
          (mul_nonneg hq (sum_nonneg fun y _ => hF z y))) W X hW').trans ?_
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, add_mul]
      refine add_le_add ?_ ?_
      · rw [← sum_filter, mul_sum]
        refine sum_le_sum_of_subset_of_nonneg (fun z hz => (Finset.mem_filter.1 hz).2) fun z _ _ =>
          mul_nonneg hK0 (hF x z)
      · calc ∑ z ∈ W, K * F x z * (q * ∑ y ∈ Y, F z y)
            = K * q * ∑ y ∈ Y, ∑ z ∈ W, F x z * F z y := by
              rw [sum_comm]; simp only [mul_sum]
              exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
          _ ≤ K * q * ∑ y ∈ Y, C * F x y := mul_le_mul_of_nonneg_left
              (sum_le_sum fun y _ => hconv x y W) (by positivity)
          _ = K * (C * q) * ∑ y ∈ Y, F x y := by rw [← mul_sum]; ring
    have hstep : ∀ r ∈ Icc s t,
        2 * ‖a‖ * ∑ i ∈ I, ‖(star (U r) * Φ i r * U r) * B - B * (star (U r) * Φ i r * U r)‖
          ≤ 2 * ‖a‖ * ‖B‖ * (2 * K * Real.exp (2 * K * C * (r - s)) * σF +
            2 * M * ((2 * M * (r - s)) ^ n / n.factorial)) := fun r hr => by
      have hrs : 0 ≤ r - s := sub_nonneg.2 hr.1
      have hp0 : 0 ≤ p (r - s) :=
        div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) hC.le
      have hR : 0 ≤ (2 * M * (r - s)) ^ n / n.factorial := by positivity
      have hi : ∀ i ∈ I,
          ‖(star (U r) * Φ i r * U r) * B - B * (star (U r) * Φ i r * U r)‖
            ≤ 2 * ‖B‖ * (b i * ∑ z ∈ S i, ((if z ∈ Y then 1 else 0) +
              p (r - s) * ∑ y ∈ Y, F z y) + b i * ((2 * M * (r - s)) ^ n / n.factorial)) := by
        intro i _
        refine (ih (S i) (Φ i r) (hmem i r) r hr.1).trans ?_
        have h1 : ‖Φ i r * B - B * Φ i r‖ ≤ 2 * ‖B‖ * (b i * ∑ z ∈ S i, if z ∈ Y then 1 else 0) := by
          by_cases hd : Disjoint (S i) Y
          · rw [(hP hd _ (hmem i r) _ hB).eq, sub_self, norm_zero]
            have : (0 : ℝ) ≤ ∑ z ∈ S i, if z ∈ Y then 1 else 0 :=
              sum_nonneg fun z _ => by split_ifs <;> norm_num
            have := hb0 i
            positivity
          · obtain ⟨z, hz, hzY⟩ := Finset.not_disjoint_iff.1 hd
            have h3 : (1 : ℝ) ≤ ∑ z ∈ S i, if z ∈ Y then 1 else 0 := by
              calc (1 : ℝ) = if z ∈ Y then 1 else 0 := by rw [if_pos hzY]
                _ ≤ _ := single_le_sum (f := fun z => if z ∈ Y then (1 : ℝ) else 0)
                  (fun w _ => by split_ifs <;> norm_num) hz
            refine (norm_commutator_le _ _).trans ?_
            have := mul_le_mul (hb i r) h3 zero_le_one (hb0 i)
            nlinarith [norm_nonneg B]
        have h2 : 2 * ‖Φ i r‖ * ‖B‖ * (p (r - s) * ∑ z ∈ S i, ∑ y ∈ Y, F z y +
            (2 * M * (r - s)) ^ n / n.factorial) ≤ 2 * b i * ‖B‖ * (p (r - s) *
            ∑ z ∈ S i, ∑ y ∈ Y, F z y + (2 * M * (r - s)) ^ n / n.factorial) := by
          refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (mul_nonneg hp0
            (sum_nonneg fun z _ => sum_nonneg fun y _ => hF z y)) hR)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hb i r) two_pos.le) (norm_nonneg B)
        rw [sum_add_distrib, ← mul_sum]
        linarith
      refine (mul_le_mul_of_nonneg_left (sum_le_sum hi) (by positivity)).trans ?_
      rw [← mul_sum, sum_add_distrib, ← sum_mul, mul_assoc (2 * ‖a‖) ‖B‖]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hI : (∑ i ∈ I, b i) ≤ M :=
        sum_le_sum_of_subset_of_nonneg (subset_univ I) fun i _ _ => hb0 i
      have he : 1 + C * p (r - s) = Real.exp (2 * K * C * (r - s)) := by
        simp only [hp]; field_simp; ring
      have h4 := hsum _ hp0
      rw [he] at h4
      have h5 := mul_le_mul_of_nonneg_right hI hR
      nlinarith [norm_nonneg B]
    have hci : ∀ i, Continuous fun r =>
        ‖(star (U r) * Φ i r * U r) * B - B * (star (U r) * Φ i r * U r)‖ := fun i =>
      ((((hUc.star.mul (hcont i)).mul hUc).mul continuous_const).sub
        (continuous_const.mul ((hUc.star.mul (hcont i)).mul hUc))).norm
    refine (intervalIntegral.integral_mono_on ht
      ((continuous_const.mul (continuous_finsetSum _ fun i _ => hci i)).intervalIntegrable s t)
      ((by fun_prop : Continuous _).intervalIntegrable s t) hstep).trans (le_of_eq ?_)
    have hd : ∀ r : ℝ, HasDerivAt
        (fun r => 2 * ‖a‖ * ‖B‖ * (p (r - s) * σF + (2 * M * (r - s)) ^ (n + 1) / (n + 1).factorial))
        (2 * ‖a‖ * ‖B‖ * (2 * K * Real.exp (2 * K * C * (r - s)) * σF +
          2 * M * ((2 * M * (r - s)) ^ n / n.factorial))) r := fun r => by
      have h1 : HasDerivAt (fun r => 2 * M * (r - s)) (2 * M) r := by
        simpa using ((hasDerivAt_id r).sub_const s).const_mul (2 * M)
      have h2 : HasDerivAt (fun r => 2 * K * C * (r - s)) (2 * K * C) r := by
        simpa using ((hasDerivAt_id r).sub_const s).const_mul (2 * K * C)
      refine ((((h2.exp.sub_const 1).div_const C).mul_const σF).add
        ((h1.pow (n + 1)).div_const _)).const_mul _ |>.congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp
      simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      ((by fun_prop : Continuous _).intervalIntegrable s t)]
    simp [hp]

end

/-- **Lieb–Robinson bound.**  For a finite family of continuous self-adjoint terms `Φ i` in the
algebras of the sets `S i`, bounded by `b i`, and a weight `F` with convolution constant `C` such
that the bounds of the terms through `x` and `y` sum to at most `K * F x y`, the commutator of an
evolved observable of `X` with an observable of a disjoint `Y` is at most
`2 ‖a‖ ‖B‖ (exp (2 K C |t - s|) - 1) / C` times the sum of `F` over `X × Y`. -/
theorem norm_commutator_evolution_le {P : Finset V → StarSubalgebra ℂ A}
    (hP : ∀ ⦃X Y : Finset V⦄, Disjoint X Y → ∀ a ∈ P X, ∀ b ∈ P Y, Commute a b)
    {ι : Type*} [Fintype ι] {S : ι → Finset V} {Φ : ι → ℝ → A}
    (hmem : ∀ i t, Φ i t ∈ P (S i)) (hsa : ∀ i t, IsSelfAdjoint (Φ i t))
    (hcont : ∀ i, Continuous (Φ i)) {b : ι → ℝ} (hb : ∀ i t, ‖Φ i t‖ ≤ b i)
    {U : ℝ → A} {s : ℝ} (hU1 : U s = 1) (hUu : ∀ t, U t ∈ unitary A)
    (hU : ∀ t, HasDerivAt U (generatorField (fun r => ∑ i, Φ i r) t (U t)) t)
    {F : V → V → ℝ} (hF : ∀ x y, 0 ≤ F x y) {C : ℝ} (hC : 0 < C)
    (hconv : ∀ (x y : V) (W : Finset V), ∑ z ∈ W, F x z * F z y ≤ C * F x y) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y, ∑ i ∈ univ.filter (fun i => x ∈ S i ∧ y ∈ S i), b i ≤ K * F x y)
    {X Y : Finset V} (hXY : Disjoint X Y) {a B : A} (ha : a ∈ P X) (hB : B ∈ P Y) (t : ℝ) :
    ‖(star (U t) * a * U t) * B - B * (star (U t) * a * U t)‖ ≤
      2 * ‖a‖ * ‖B‖ * ((Real.exp (2 * K * C * |t - s|) - 1) / C * ∑ x ∈ X, ∑ y ∈ Y, F x y) := by
  have h0 : ‖a * B - B * a‖ = 0 := by rw [(hP hXY a ha B hB).eq, sub_self, norm_zero]
  rcases le_total s t with ht | ht
  · have h := norm_commutator_evolution_le_forward hP hmem hsa hcont hb hU1 hUu hU hF hC hconv hK0
      hK hB ha ht
    rwa [h0, zero_add, ← abs_of_nonneg (sub_nonneg.2 ht)] at h
  · have hU' : ∀ r, HasDerivAt (fun r => U (2 * s - r))
        (generatorField (fun q => ∑ i, -Φ i (2 * s - q)) r (U (2 * s - r))) r := fun r => by
      refine ((hU (2 * s - r)).scomp r ((hasDerivAt_id r).const_sub (2 * s))).congr_deriv ?_
      simp [generatorField]
    have h := norm_commutator_evolution_le_forward hP (Φ := fun i q => -Φ i (2 * s - q))
      (fun i q => neg_mem (hmem i _)) (fun i q => (hsa i _).neg)
      (fun i => (((hcont i).comp (continuous_const.sub continuous_id))).neg)
      (fun i q => by simpa using hb i (2 * s - q)) (U := fun r => U (2 * s - r)) (s := s)
      (by simpa [two_mul] using hU1) (fun r => hUu _) hU' hF hC hconv hK0 hK hB ha
      (t := 2 * s - t) (by linarith)
    rw [show 2 * s - (2 * s - t) = t by ring, h0, zero_add] at h
    rwa [show |t - s| = 2 * s - t - s by rw [abs_of_nonpos (sub_nonpos.2 ht)]; ring]

end LatticeDynamics
