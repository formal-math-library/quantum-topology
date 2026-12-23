import Canon.Lemmas.FurtherProofs.QDifference.SkolemMahlerLech
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Exponential sequences over an ultrametric field

An exponential sequence over an ultrametric field is a linearly recurrent sequence whose roots have
norm one.  It is bounded by every bound of its late members.  If the residues of the field are
algebraic numbers, the theorem of Skolem, Mahler and Lech for the residues shows that its norm is
eventually constant.

## Main definition

* `FurtherProofs.QDifference.IsExponential`: exponential sequences with roots in a given group.

## Main results

* `FurtherProofs.QDifference.IsExponential.eq_zero_of_tendsto`
* `FurtherProofs.QDifference.IsExponential.eventually_norm_eq`
-/

open Polynomial Filter Topology Finset

namespace FurtherProofs.QDifference

section Shift

variable {R : Type*} [CommRing R]

/-- The polynomial with one more root. -/
theorem rootsPoly_cons (μ : R) (l : Multiset R) :
    rootsPoly (μ ::ₘ l) = (X - C μ) * rootsPoly l := by
  simp [rootsPoly]

/-- The polynomial `X - c` in the shift. -/
theorem aeval_shift_X_sub_C (c : R) (s : ℕ → R) (n : ℕ) :
    aeval (shift R) (X - C c) s n = s (n + 1) - c * s n := by
  rw [← aeval_shift_X_pow_sub_C, pow_one]

/-- The values at the shift of the polynomial with one more root. -/
theorem aeval_rootsPoly_cons (μ : R) (l : Multiset R) (s : ℕ → R) :
    aeval (shift R) (rootsPoly (μ ::ₘ l)) s =
      aeval (shift R) (rootsPoly l) (aeval (shift R) (X - C μ) s) := by
  rw [rootsPoly_cons, mul_comm, map_mul, Module.End.mul_apply]

end Shift

section Exponential

variable {K : Type*} [NormedField K]

/-- An exponential sequence over `Γ`: a linearly recurrent sequence all of whose characteristic
roots have norm one and lie in `Γ`. -/
def IsExponential (Γ : Subgroup Kˣ) (E : ℕ → K) : Prop :=
  ∃ l : Multiset K, (∀ μ ∈ l, ‖μ‖ = 1 ∧ ∃ g ∈ Γ, (g : K) = μ) ∧ aeval (shift K) (rootsPoly l) E = 0

variable {Γ : Subgroup Kˣ} {E F : ℕ → K}

/-- Solving a difference equation whose characteristic polynomial has no root in common. -/
theorem IsExponential.exists_aeval_eq (hE : IsExponential Γ E) {Q : K[X]}
    (hQ : ∀ μ : K, ‖μ‖ = 1 → Q.eval μ ≠ 0) :
    ∃ F, IsExponential Γ F ∧ aeval (shift K) Q F = E := by
  obtain ⟨l, hl, hE⟩ := hE
  obtain ⟨a, b, hab⟩ := isCoprime_rootsPoly (l := l) fun μ hμ => hQ μ (hl μ hμ).1
  refine ⟨aeval (shift K) a E, ⟨l, hl, ?_⟩, ?_⟩
  · rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hE, map_zero]
  · have := congrArg (fun R => aeval (shift K) R E) hab
    simp only [map_add, map_mul, map_one, Module.End.one_apply, LinearMap.add_apply,
      Module.End.mul_apply, hE, map_zero, add_zero] at this
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, this]

/-- Summation of exponential sequences. -/
theorem IsExponential.exists_sub_eq (hE : IsExponential Γ E) :
    ∃ F : ℕ → K, (∀ c, IsExponential Γ fun n => F n + c) ∧ ∀ n, F (n + 1) - F n = E n := by
  obtain ⟨l, hl, hE⟩ := hE
  refine ⟨fun n => ∑ i ∈ range n, E i, fun c => ⟨1 ::ₘ l, fun μ hμ => ?_, ?_⟩, fun n => ?_⟩
  · rcases Multiset.mem_cons.1 hμ with rfl | hμ
    · exact ⟨norm_one, 1, one_mem _, Units.val_one⟩
    · exact hl μ hμ
  · rw [aeval_rootsPoly_cons]
    convert hE
    ext n
    rw [aeval_shift_X_sub_C, one_mul, add_sub_add_right_eq_sub]
    exact sub_eq_of_eq_add' (sum_range_succ _ _)
  · exact sub_eq_of_eq_add' (sum_range_succ _ _)

/-- Multiplication with a geometric sequence of norm one. -/
theorem IsExponential.pow_mul (hE : IsExponential Γ E) {μ : Kˣ} (hμ : ‖(μ : K)‖ = 1) (hΓ : μ ∈ Γ) :
    IsExponential Γ fun n => (μ : K) ^ n * E n := by
  obtain ⟨l, hl, hE⟩ := hE
  refine ⟨l.map fun ν => μ * ν, fun ν' hν' => ?_, ?_⟩
  · obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.1 hν'
    obtain ⟨h1, g, hg, rfl⟩ := hl ν hν
    exact ⟨by rw [norm_mul, hμ, h1, one_mul], μ * g, mul_mem hΓ hg, Units.val_mul _ _⟩
  · clear hl
    induction l using Multiset.induction_on generalizing E with
    | empty =>
      have : E = 0 := by simpa [rootsPoly] using hE
      ext n
      simp [rootsPoly, this]
    | cons ν l ih =>
      rw [Multiset.map_cons, aeval_rootsPoly_cons]
      rw [aeval_rootsPoly_cons] at hE
      have := ih hE
      have e : aeval (shift K) (X - C (μ * ν)) (fun n => (μ : K) ^ n * E n) =
          (μ : K) • fun n => (μ : K) ^ n * (aeval (shift K) (X - C ν) E) n := by
        ext n
        rw [aeval_shift_X_sub_C, Pi.smul_apply, aeval_shift_X_sub_C, smul_eq_mul]
        ring
      rw [e, map_smul, this, smul_zero]

/-- The multiples of an exponential sequence are exponential. -/
theorem IsExponential.const_mul (hE : IsExponential Γ E) (c : K) :
    IsExponential Γ fun n => c * E n := by
  obtain ⟨l, hl, hE⟩ := hE
  exact ⟨l, hl, by rw [show (fun n => c * E n) = c • E from rfl, map_smul, hE, smul_zero]⟩

/-- Constant sequences are exponential. -/
theorem isExponential_const (c : K) : IsExponential Γ fun _ => c :=
  ⟨{1}, fun μ hμ => by
    rw [Multiset.mem_singleton.1 hμ]
    exact ⟨norm_one, 1, one_mem _, Units.val_one⟩, by
    rw [rootsPoly, Multiset.map_singleton, Multiset.prod_singleton]
    ext n
    rw [aeval_shift_X_sub_C, one_mul, sub_self, Pi.zero_apply]⟩

variable [IsUltrametricDist K]

/-- An exponential sequence that is eventually bounded by `c` is bounded by `c`. -/
theorem IsExponential.norm_le (hE : IsExponential Γ E) {c : ℝ} (h : ∀ᶠ n in atTop, ‖E n‖ ≤ c)
    (n : ℕ) : ‖E n‖ ≤ c := by
  obtain ⟨l, hl, hE⟩ := hE
  induction l using Multiset.induction_on generalizing E n with
  | empty =>
    have : E = 0 := by simpa [rootsPoly] using hE
    obtain ⟨m, hm⟩ := h.exists
    rw [this] at hm ⊢
    exact hm
  | cons μ l ih =>
    have hμ := (hl μ (Multiset.mem_cons_self μ l)).1
    have h1 : ∀ n, ‖E (n + 1) - μ * E n‖ ≤ c := by
      intro n
      rw [← aeval_shift_X_sub_C]
      refine ih ?_ n (fun ν hν => hl ν (Multiset.mem_cons_of_mem hν)) ?_
      · obtain ⟨m, hm⟩ := eventually_atTop.1 h
        refine eventually_atTop.2 ⟨m, fun k hk => ?_⟩
        rw [aeval_shift_X_sub_C, sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hm _ (by omega)) ?_)
        rw [norm_neg, norm_mul, hμ, one_mul]
        exact hm k hk
      · rwa [← aeval_rootsPoly_cons]
    obtain ⟨m, hm⟩ := eventually_atTop.1 h
    have key : ∀ k n, m ≤ n + k → ‖E n‖ ≤ c := by
      intro k
      induction k with
      | zero => exact hm
      | succ k ihk =>
        intro n hn
        have e : ‖E n‖ = ‖E (n + 1) - (E (n + 1) - μ * E n)‖ := by
          rw [sub_sub_cancel, norm_mul, hμ, one_mul]
        rw [e, sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ihk _ (by omega)) ?_)
        rw [norm_neg]
        exact h1 n
    exact key m n (by omega)

/-- An exponential sequence that tends to zero vanishes. -/
theorem IsExponential.eq_zero_of_tendsto (hE : IsExponential Γ E) (h : Tendsto E atTop (𝓝 0)) :
    E = 0 := by
  ext n
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  refine hE.norm_le ?_ n
  rw [tendsto_zero_iff_norm_tendsto_zero] at h
  exact h.eventually_le_const hε

/-- The norm of an exponential sequence attains its maximum. -/
theorem IsExponential.exists_norm_le (hE : IsExponential Γ E) : ∃ m, ∀ n, ‖E n‖ ≤ ‖E m‖ := by
  obtain ⟨l, hl, hE⟩ := hE
  induction l using Multiset.induction_on generalizing E with
  | empty =>
    have : E = 0 := by simpa [rootsPoly] using hE
    exact ⟨0, fun n => by simp [this]⟩
  | cons μ l ih =>
    have hμ := (hl μ (Multiset.mem_cons_self μ l)).1
    obtain ⟨k, hk⟩ := ih (fun ν hν => hl ν (Multiset.mem_cons_of_mem hν))
      ((aeval_rootsPoly_cons μ l E).symm.trans hE)
    simp only [aeval_shift_X_sub_C] at hk
    obtain ⟨m, -, hm⟩ := exists_max_image {0, k, k + 1} (fun n => ‖E n‖) ⟨0, by simp⟩
    have hk' : ‖E (k + 1) - μ * E k‖ ≤ ‖E m‖ := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hm _ (by simp)) ?_)
      rw [norm_neg, norm_mul, hμ, one_mul]
      exact hm _ (by simp)
    refine ⟨m, fun n => ?_⟩
    induction n with
    | zero => exact hm 0 (by simp)
    | succ n ihn =>
      rw [← sub_add_cancel (E (n + 1)) (μ * E n)]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hk n).trans hk') ?_)
      rwa [norm_mul, hμ, one_mul]

end Exponential

section Residue

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

/-- In an ultrametric field whose norm is trivial on the integers, algebraic numbers have norm at
most one. -/
theorem norm_le_one_of_isAlgebraic (hQ : ∀ n : ℕ, n ≠ 0 → ‖(n : K)‖ = 1) {γ : K}
    (hγ : IsAlgebraic ℚ γ) : ‖γ‖ ≤ 1 := by
  have hq : ∀ a : ℚ, ‖(a : K)‖ ≤ 1 := by
    intro a
    rw [Rat.cast_def, norm_div, hQ _ a.den_nz, div_one]
    exact IsUltrametricDist.norm_intCast_le_one K _
  obtain ⟨P, hP, h⟩ := hγ.isIntegral
  by_contra! hcon
  have h1 : γ ^ P.natDegree = - ∑ i ∈ range P.natDegree, (P.coeff i : K) * γ ^ i := by
    have h2 : aeval γ P = 0 := h
    rw [aeval_eq_sum_range, sum_range_succ, hP.coeff_natDegree, one_smul] at h2
    simp only [Algebra.smul_def, eq_ratCast] at h2
    linear_combination h2
  have h3 : ‖γ ^ P.natDegree‖ ≤ ‖γ‖ ^ (P.natDegree - 1) := by
    rw [h1, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (hq _)).trans
      (pow_le_pow_right₀ hcon.le (by have := mem_range.1 hi; omega))
  rw [norm_pow] at h3
  have h4 := (pow_le_pow_iff_right₀ hcon).1 h3
  have h5 : P.natDegree = 0 := by omega
  rw [h5] at h1
  simp at h1

/-- Nonzero algebraic numbers have norm one. -/
theorem norm_eq_one_of_isAlgebraic (hQ : ∀ n : ℕ, n ≠ 0 → ‖(n : K)‖ = 1) {γ : K}
    (hγ : IsAlgebraic ℚ γ) (h0 : γ ≠ 0) : ‖γ‖ = 1 := by
  refine le_antisymm (norm_le_one_of_isAlgebraic hQ hγ) ?_
  have := norm_le_one_of_isAlgebraic hQ hγ.inv
  rw [norm_inv] at this
  exact (inv_le_one₀ (norm_pos_iff.2 h0)).1 this

/-- **The norm of an exponential sequence** is eventually constant, if roots with the same residue
up to roots of unity have the same residue. -/
theorem IsExponential.eventually_norm_eq (hQ : ∀ n : ℕ, n ≠ 0 → ‖(n : K)‖ = 1)
    (hres : ∀ α : K, ‖α‖ ≤ 1 → ∃ γ, IsAlgebraic ℚ γ ∧ ‖α - γ‖ < 1) {Γ : Subgroup Kˣ}
    (hΓ : ∀ g ∈ Γ, ∀ h ∈ Γ, ‖(g : K)‖ = 1 → ‖(h : K)‖ = 1 → ∀ k, 0 < k →
      ‖(g : K) ^ k - (h : K) ^ k‖ < 1 → ‖(g : K) - h‖ < 1) {E : ℕ → K} (hE : IsExponential Γ E)
    (hE0 : E ≠ 0) : ∃ c, 0 < c ∧ ∀ᶠ n in atTop, ‖E n‖ = c := by
  obtain ⟨m, hm⟩ := hE.exists_norm_le
  have hm0 : E m ≠ 0 := fun h => hE0 (funext fun n => by
    simpa [h] using hm n)
  refine ⟨‖E m‖, norm_pos_iff.2 hm0, ?_⟩
  set κ := algebraicClosure ℚ K
  have : Algebra.IsAlgebraic ℚ κ := algebraicClosure.isAlgebraic ℚ K
  have hκ : ∀ α : K, ∃ γ : κ, ‖α‖ ≤ 1 → ‖α - γ‖ < 1 := fun α => by
    by_cases hα : ‖α‖ ≤ 1
    · obtain ⟨γ, hγ, h⟩ := hres α hα
      exact ⟨⟨γ, (mem_algebraicClosure_iff).2 hγ⟩, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hα⟩
  have hκ1 : ∀ γ : κ, ‖(γ : K)‖ ≤ 1 := fun γ =>
    norm_le_one_of_isAlgebraic hQ (mem_algebraicClosure_iff.1 γ.2)
  have hκ0 : ∀ γ : κ, ‖(γ : K)‖ < 1 → γ = 0 := fun γ h => by
    by_contra h0
    exact h.ne (norm_eq_one_of_isAlgebraic hQ (mem_algebraicClosure_iff.1 γ.2)
      fun h => h0 (Subtype.ext h))
  choose r hr using hκ
  have hadd : ∀ {x y : K}, ‖x‖ < 1 → ‖y‖ < 1 → ‖x + y‖ < 1 := fun hx hy =>
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  have key : ∀ (l : Multiset K), (∀ μ ∈ l, ‖μ‖ = 1) → ∀ (s : ℕ → K) (t : ℕ → κ),
      (∀ n, ‖s n - t n‖ < 1) → ∀ n, ‖aeval (shift K) (rootsPoly l) s n -
        (aeval (shift κ) (rootsPoly (l.map r)) t n : κ)‖ < 1 := by
    intro l
    induction l using Multiset.induction_on with
    | empty => simp [rootsPoly]
    | cons μ l ih =>
      intro hl s t hst
      rw [Multiset.map_cons, aeval_rootsPoly_cons, aeval_rootsPoly_cons]
      refine ih (fun ν hν => hl ν (Multiset.mem_cons_of_mem hν)) _ _ fun n => ?_
      have hμ := hl μ (Multiset.mem_cons_self μ l)
      rw [aeval_shift_X_sub_C, aeval_shift_X_sub_C]
      have e : s (n + 1) - μ * s n - ((t (n + 1) - r μ * t n : κ) : K) =
          (s (n + 1) - t (n + 1)) + (-(μ * (s n - t n)) + -((μ - r μ) * t n)) := by
        push_cast
        ring
      rw [e]
      refine hadd (hst _) (hadd ?_ ?_)
      · rw [norm_neg, norm_mul, hμ, one_mul]
        exact hst n
      · rw [norm_neg, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hκ1 _)).trans_lt (hr μ hμ.le)
  obtain ⟨l, hl, hEl⟩ := hE
  set t : ℕ → κ := fun n => r (E n / E m) with ht
  have hdiv : ∀ n, ‖E n / E m‖ ≤ 1 := fun n => by
    rw [norm_div]
    exact div_le_one_of_le₀ (hm n) (norm_nonneg _)
  have hst : ∀ n, ‖E n / E m - t n‖ < 1 := fun n => hr _ (hdiv n)
  have ht0 : aeval (shift κ) (rootsPoly (l.map r)) t = 0 := by
    ext n
    have h1 := key l (fun μ hμ => (hl μ hμ).1) (fun n => E n / E m) t hst n
    have h2 : aeval (shift K) (rootsPoly l) (fun n => E n / E m) = 0 := by
      rw [show (fun n => E n / E m) = (E m)⁻¹ • E from funext fun n => by
        simp [div_eq_inv_mul], map_smul, hEl, smul_zero]
    rw [h2, Pi.zero_apply, zero_sub, norm_neg] at h1
    rw [hκ0 _ h1, Pi.zero_apply]
  have hres1 : ∀ α : K, ‖α‖ = 1 → r α ≠ 0 := fun α hα h => by
    have := hr α hα.le
    rw [h] at this
    simp [hα] at this
  have htm : t ≠ 0 := fun h => hres1 (E m / E m) (by rw [div_self hm0, norm_one]) (congrFun h m)
  have hfin := eventually_ne_zero (l := l.map r) (fun ν hν => ?_) (fun ν hν ν' hν' k hk h => ?_)
    ht0 htm
  · filter_upwards [hfin] with n hn
    by_contra hne
    refine hn (hκ0 _ ?_)
    have h1 : ‖E n / E m‖ < 1 := by
      rw [norm_div]
      exact (div_lt_one (norm_pos_iff.2 hm0)).2 (lt_of_le_of_ne (hm n) hne)
    have h2 := hadd h1 ((norm_neg _).trans_lt (hst n))
    simpa using h2
  · obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.1 hν
    exact hres1 μ (hl μ hμ).1
  · obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.1 hν
    obtain ⟨μ', hμ', rfl⟩ := Multiset.mem_map.1 hν'
    have hclose : ∀ {α α' : K} {γ γ' : κ}, ‖α - γ‖ < 1 → ‖α' - γ'‖ < 1 →
        (‖α - α'‖ < 1 ↔ γ = γ') := by
      intro α α' γ γ' h h'
      constructor
      · intro hα
        rw [← sub_eq_zero]
        refine hκ0 _ ?_
        have e : ((γ - γ' : κ) : K) = -(α - γ) + ((α - α') + (α' - γ')) := by
          push_cast
          ring
        rw [e]
        exact hadd ((norm_neg _).trans_lt h) (hadd hα h')
      · rintro rfl
        have e : α - α' = (α - γ) + -(α' - γ) := by ring
        rw [e]
        exact hadd h ((norm_neg _).trans_lt h')
    have hpow : ∀ (μ : K), ‖μ‖ = 1 → ∀ k, ‖μ ^ k - ((r μ ^ k : κ) : K)‖ < 1 := by
      intro μ hμ k
      induction k with
      | zero => simp
      | succ k ih =>
        have e : μ ^ (k + 1) - ((r μ ^ (k + 1) : κ) : K) =
            μ * (μ ^ k - ((r μ ^ k : κ) : K)) + (μ - r μ) * ((r μ ^ k : κ) : K) := by
          push_cast
          ring
        rw [e]
        refine hadd ?_ ?_
        · rwa [norm_mul, hμ, one_mul]
        · rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hκ1 _)).trans_lt (hr μ hμ.le)
    obtain ⟨h1, g, hg, rfl⟩ := hl μ hμ
    obtain ⟨h2, g', hg', rfl⟩ := hl μ' hμ'
    exact (hclose (hr _ h1.le) (hr _ h2.le)).1 (hΓ g hg g' hg' h1 h2 k hk
      ((hclose (hpow _ h1 k) (hpow _ h2 k)).2 h))

end Residue

end FurtherProofs.QDifference
