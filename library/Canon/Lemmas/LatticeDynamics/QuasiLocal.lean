import Canon.Lemmas.LatticeDynamics.FiniteRange
import Canon.Lemmas.LatticeDynamics.LocalPiece

/-!
# Quasi-local elements around a site

An element is quasi-local around a site `u` with profile `C : ℕ → ℝ` when its norm is at most
`C 0` and, for every power `k`, its commutators with the observables at distance more than `R`
from `u` are at most `C k / (1 + R) ^ k`. Such an element is a sum of pieces on the balls around
`u` with norms decaying faster than every power, and a linear map that spreads local elements
polynomially in their radius maps quasi-local elements to quasi-local elements, with a profile
that depends only on the profile of the element and the spreading of the map.

## Main definitions

* `LatticeDynamics.IsQuasiLocal`: the quasi-local elements.
* `LatticeDynamics.IsSpreading`: the maps that spread local elements polynomially.
* `LatticeDynamics.spreadProfile`: the profile of an image.
-/

open Finset MeasureTheory

namespace LatticeDynamics

variable {V : Type*} {A : Type*} [CStarAlgebra A]
  {P : Finset V → StarSubalgebra ℂ A} {G : SiteGeometry V} {u : V}

/-- The element `a` is quasi-local around `u` with profile `C`: its norm is at most `C 0` and its
commutators with the observables farther than `R` from `u` decay like every power of `R`, with
the constant `C k` for the power `k`. -/
def IsQuasiLocal (P : Finset V → StarSubalgebra ℂ A) (G : SiteGeometry V) (u : V) (a : A)
    (C : ℕ → ℝ) : Prop :=
  ‖a‖ ≤ C 0 ∧ (∀ k, 0 ≤ C k) ∧ ∀ (k R : ℕ) (Y : Finset V), (∀ y ∈ Y, R < G.dist u y) → ∀ b ∈ P Y,
    ‖a * b - b * a‖ ≤ C k / (1 + R : ℝ) ^ k * ‖b‖

/-- The map `T` spreads elements of a ball around `u` polynomially in its radius `m`, with the
constants `M k` and the degrees `q k`. -/
def IsSpreading (P : Finset V → StarSubalgebra ℂ A) (G : SiteGeometry V) (u : V) (T : A → A)
    (M : ℕ → ℝ) (q : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ), ∀ a ∈ P (G.ball u m), ‖T a‖ ≤ M 0 * ‖a‖ * (1 + m : ℝ) ^ q 0 ∧
    ∀ (k R : ℕ) (Y : Finset V), (∀ y ∈ Y, R < G.dist u y) → ∀ b ∈ P Y,
      ‖T a * b - b * T a‖ ≤ M k * ‖a‖ * (1 + m : ℝ) ^ q k / (1 + R : ℝ) ^ k * ‖b‖

/-- The sum of the inverse squares of the positive integers. -/
noncomputable def inverseSquareSum : ℝ := ∑' n : ℕ, ((1 + n : ℝ) ^ 2)⁻¹

/-- The inverse squares are summable. -/
theorem summable_inv_one_add_sq : Summable fun n : ℕ => ((1 + n : ℝ) ^ 2)⁻¹ := by
  simpa [add_comm] using
    (summable_nat_add_iff 1).2 ((Real.summable_nat_pow_inv (p := 2)).2 one_lt_two)

/-- The sum of the inverse squares is nonnegative. -/
theorem inverseSquareSum_nonneg : 0 ≤ inverseSquareSum :=
  tsum_nonneg fun _ => by positivity

/-- A finite sum of inverse squares is at most the whole sum. -/
theorem sum_inv_one_add_sq_le (s : Finset ℕ) :
    ∑ n ∈ s, ((1 + n : ℝ) ^ 2)⁻¹ ≤ inverseSquareSum :=
  summable_inv_one_add_sq.sum_le_tsum _ fun _ _ => by positivity

/-- The profile of the image of a quasi-local element of profile `C` by a map spreading with
constants `M` and degrees `q`. -/
noncomputable def spreadProfile (M : ℕ → ℝ) (q : ℕ → ℕ) (C : ℕ → ℝ) (k : ℕ) : ℝ :=
  M k * (C 0 + 2 ^ (q k + 3) * C (q k + 2)) * inverseSquareSum

/-- The spread profile is linear in the profile of the element. -/
theorem spreadProfile_smul (M : ℕ → ℝ) (q : ℕ → ℕ) (η : ℝ) (C : ℕ → ℝ) (k : ℕ) :
    spreadProfile M q (fun j => η * C j) k = η * spreadProfile M q C k := by
  simp only [spreadProfile]
  ring

namespace IsQuasiLocal

variable {a a' : A} {C C' : ℕ → ℝ}

/-- A profile is nonnegative. -/
theorem nonneg (h : IsQuasiLocal P G u a C) (k : ℕ) : 0 ≤ C k :=
  h.2.1 k

/-- The commutators of a quasi-local element with far observables decay. -/
theorem commutator_le (h : IsQuasiLocal P G u a C) (k R : ℕ) {Y : Finset V}
    (hY : ∀ y ∈ Y, R < G.dist u y) {b : A} (hb : b ∈ P Y) :
    ‖a * b - b * a‖ ≤ C k / (1 + R : ℝ) ^ k * ‖b‖ :=
  h.2.2 k R Y hY b hb

/-- A profile can be increased. -/
theorem mono (h : IsQuasiLocal P G u a C) (hC : ∀ k, C k ≤ C' k) : IsQuasiLocal P G u a C' :=
  ⟨h.1.trans (hC 0), fun k => (h.nonneg k).trans (hC k),
    fun k R Y hY b hb => (h.commutator_le k R hY hb).trans (by gcongr; exact hC k)⟩

/-- The sum of two quasi-local elements has the sum of the profiles. -/
theorem add (h : IsQuasiLocal P G u a C) (h' : IsQuasiLocal P G u a' C') :
    IsQuasiLocal P G u (a + a') fun k => C k + C' k := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.1 h'.1),
    fun k => add_nonneg (h.nonneg k) (h'.nonneg k), fun k R Y hY b hb => ?_⟩
  rw [add_mul, mul_add, add_sub_add_comm, add_div, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.commutator_le k R hY hb)
    (h'.commutator_le k R hY hb))

/-- Multiplication by a scalar multiplies the profile by its absolute value. -/
theorem smul (h : IsQuasiLocal P G u a C) (c : ℂ) :
    IsQuasiLocal P G u (c • a) fun k => ‖c‖ * C k := by
  refine ⟨(norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left h.1 (norm_nonneg _)),
    fun k => mul_nonneg (norm_nonneg _) (h.nonneg k), fun k R Y hY b hb => ?_⟩
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, norm_smul, mul_div_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.commutator_le k R hY hb) (norm_nonneg _)

/-- The negative of a quasi-local element has the same profile. -/
theorem neg (h : IsQuasiLocal P G u a C) : IsQuasiLocal P G u (-a) C := by
  refine ⟨by rw [norm_neg]; exact h.1, h.nonneg, fun k R Y hY b hb => ?_⟩
  rw [neg_mul, mul_neg, neg_sub_neg, norm_sub_rev]
  exact h.commutator_le k R hY hb

/-- A quasi-local element is, up to the tail of its profile, the sum of its pieces in the balls
around the site. -/
theorem exists_pieces [Fintype V] [DecidableEq V] (hP : IsLocalNet P) (htop : P Finset.univ = ⊤)
    (h : IsQuasiLocal P G u a C) :
    ∃ (N : ℕ) (f : ℕ → A), ∑ n ∈ range (N + 1), f n = a ∧
      (∀ n, f n ∈ P (G.ball u n)) ∧ (IsSelfAdjoint a → ∀ n, IsSelfAdjoint (f n)) ∧
      ∀ n j, ‖f n‖ ≤ (C 0 + 2 ^ (j + 1) * C j) / (1 + n : ℝ) ^ j := by
  obtain ⟨N, hN⟩ := G.exists_subset_ball Finset.univ u
  have ha : a ∈ P Finset.univ := by rw [htop]; trivial
  refine ⟨N, hP.localPiece Finset.univ (G.ball u) a, hP.sum_localPiece_eq_self hN,
    fun n => hP.mono Finset.inter_subset_right (hP.localPiece_mem (G.ball_mono u) ha n),
    fun hs n => hP.isSelfAdjoint_localPiece hs n, fun n j => ?_⟩
  have hb : ∀ m : ℕ, ∀ w ∈ unitary A, w ∈ P (Finset.univ \ G.ball u m) →
      ‖a * w - w * a‖ ≤ C j / (1 + m : ℝ) ^ j := fun m w hw hwm => by
    refine (h.commutator_le j m (fun y hy => ?_) hwm).trans ?_
    · rw [Finset.mem_sdiff, G.mem_ball] at hy
      exact not_le.1 hy.2
    · exact mul_le_of_le_one_right (div_nonneg (h.nonneg j) (by positivity))
        (norm_le_one_of_mem_unitary hw)
  cases n with
  | zero =>
    have h1 := hP.norm_localPiece_zero_le (Λ := Finset.univ) (B := G.ball u) (a := a)
    have hC := h.nonneg j
    simp only [Nat.cast_zero, add_zero, one_pow, div_one]
    exact (h1.trans h.1).trans (le_add_of_nonneg_right (by positivity))
  | succ n =>
    have hC := h.nonneg j
    refine (hP.norm_localPiece_succ_le (φ := fun m => C j / (1 + m : ℝ) ^ j)
      fun m _ _ => hb m).trans ?_
    calc C j / (1 + n : ℝ) ^ j + C j / (1 + (n + 1 : ℕ) : ℝ) ^ j
        ≤ C j / (1 + n : ℝ) ^ j + C j / (1 + n : ℝ) ^ j := by gcongr; simp
      _ = 2 ^ (j + 1) * C j / (2 * (1 + n : ℝ)) ^ j := by
        rw [mul_pow, pow_succ]
        field_simp
        ring
      _ ≤ 2 ^ (j + 1) * C j / (1 + (n + 1 : ℕ) : ℝ) ^ j := by
        gcongr
        push_cast
        linarith
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left (h.nonneg 0)

end IsQuasiLocal

/-- An element of the ball of radius `r` around `u` is quasi-local. -/
theorem isQuasiLocal_of_mem [DecidableEq V] (hP : IsLocalNet P) {r : ℕ} {a : A} {M : ℝ}
    (ha : a ∈ P (G.ball u r)) (hM : ‖a‖ ≤ M) :
    IsQuasiLocal P G u a fun k => 2 * M * (1 + r : ℝ) ^ k := by
  have hM0 : 0 ≤ M := (norm_nonneg a).trans hM
  refine ⟨by simpa using hM.trans (by linarith), fun k => by positivity, fun k R Y hY b hb => ?_⟩
  by_cases hR : r ≤ R
  · have hd : Disjoint (G.ball u r) Y := Finset.disjoint_left.2 fun z hz hzY => by
      have := (G.mem_ball u r z).1 hz
      exact absurd (hY z hzY) (not_lt.2 (this.trans hR))
    rw [(hP.commute hd a ha b hb).eq, sub_self, norm_zero]
    positivity
  · have h1 : (1 : ℝ) ≤ (1 + r : ℝ) ^ k / (1 + R : ℝ) ^ k := by
      rw [le_div_iff₀ (by positivity), one_mul]
      gcongr
      exact le_of_lt (not_le.1 hR)
    calc ‖a * b - b * a‖ ≤ 2 * M * ‖b‖ * 1 := by
          rw [mul_one]
          exact (norm_commutator_le a b).trans (by gcongr)
      _ ≤ 2 * M * ‖b‖ * ((1 + r : ℝ) ^ k / (1 + R : ℝ) ^ k) := by gcongr
      _ = _ := by ring

/-- A map that spreads local elements polynomially maps quasi-local elements to quasi-local
elements. -/
theorem IsQuasiLocal.map [Fintype V] [DecidableEq V] (hP : IsLocalNet P) (htop : P Finset.univ = ⊤) {T : A →+ A}
    {M : ℕ → ℝ} {q : ℕ → ℕ} (hM : ∀ k, 0 ≤ M k) (hT : IsSpreading P G u T M q) {a : A}
    {C : ℕ → ℝ} (h : IsQuasiLocal P G u a C) :
    IsQuasiLocal P G u (T a) (spreadProfile M q C) := by
  obtain ⟨N, f, hsum, hmem, -, hbd⟩ := h.exists_pieces hP htop
  have key : ∀ k, ∀ n, M k * ‖f n‖ * (1 + n : ℝ) ^ q k ≤
      M k * (C 0 + 2 ^ (q k + 3) * C (q k + 2)) * ((1 + n : ℝ) ^ 2)⁻¹ := fun k n => by
    calc M k * ‖f n‖ * (1 + n : ℝ) ^ q k
        ≤ M k * ((C 0 + 2 ^ (q k + 2 + 1) * C (q k + 2)) / (1 + n : ℝ) ^ (q k + 2)) *
          (1 + n : ℝ) ^ q k := by
          have := hM k
          gcongr
          exact hbd n _
      _ = _ := by
          rw [pow_add _ (q k) 2]
          field_simp
  have hpos : ∀ k, 0 ≤ M k * (C 0 + 2 ^ (q k + 3) * C (q k + 2)) := fun k => by
    refine mul_nonneg (hM k) ?_
    have := h.nonneg 0
    have := h.nonneg (q k + 2)
    positivity
  rw [← hsum, map_sum]
  refine ⟨(norm_sum_le _ _).trans ?_, fun k => mul_nonneg (hpos k) inverseSquareSum_nonneg,
    fun k R Y hY b hb => ?_⟩
  · calc ∑ n ∈ range (N + 1), ‖T (f n)‖
        ≤ ∑ n ∈ range (N + 1),
          M 0 * (C 0 + 2 ^ (q 0 + 3) * C (q 0 + 2)) * ((1 + n : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun n _ => ((hT n _ (hmem n)).1).trans (key 0 n)
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_inv_one_add_sq_le _) (hpos 0)
  · rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ range (N + 1), ‖T (f n) * b - b * T (f n)‖
        ≤ ∑ n ∈ range (N + 1), M k * (C 0 + 2 ^ (q k + 3) * C (q k + 2)) *
          ((1 + n : ℝ) ^ 2)⁻¹ / (1 + R : ℝ) ^ k * ‖b‖ :=
          Finset.sum_le_sum fun n _ => ((hT n _ (hmem n)).2 k R Y hY b hb).trans
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (key k n) (by positivity))
              (norm_nonneg b))
      _ ≤ _ := by
          rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, spreadProfile]
          gcongr
          · exact hpos k
          · exact sum_inv_one_add_sq_le _

/-- An integral of elements with integrable profiles is quasi-local with the integrated
profile. -/
theorem isQuasiLocal_integral {f : ℝ → A} (hf : Integrable f) {c : ℕ → ℝ → ℝ}
    (hc : ∀ k, Integrable (c k)) (h : ∀ t, IsQuasiLocal P G u (f t) fun k => c k t) :
    IsQuasiLocal P G u (∫ t, f t) fun k => ∫ t, c k t := by
  refine ⟨norm_integral_le_of_norm_le (hc 0) (.of_forall fun t => (h t).1),
    fun k => integral_nonneg fun t => (h t).nonneg k, fun k R Y hY b hb => ?_⟩
  rw [← integral_mul_const_of_integrable hf, ← integral_const_mul_of_integrable hf,
    ← integral_sub (hf.mul_const b) (hf.const_mul b)]
  have hb' : Integrable fun t => c k t / (1 + R : ℝ) ^ k * ‖b‖ :=
    ((hc k).div_const _).mul_const _
  refine (norm_integral_le_of_norm_le hb' (.of_forall fun t => (h t).commutator_le k R hY hb)).trans_eq ?_
  rw [integral_mul_const, integral_div]

end LatticeDynamics
