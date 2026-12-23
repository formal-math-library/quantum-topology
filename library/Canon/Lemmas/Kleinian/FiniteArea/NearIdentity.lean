/-
Elements near the identity in a discrete subgroup of SL(2, ℝ) commute.
-/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Elements near the identity

Two elements of a discrete subgroup of `SL(2, ℝ)` that are close enough to the identity commute,
torsion allowed.  Iterated commutators with one of them tend to the identity, so they become
trivial; and an element near the identity which conjugates a matrix into its centraliser fixes it,
since in discrete groups the centraliser admits no contraction.

## Main results

* `Kleinian.FiniteArea.commute_of_near_one`: the statement.
* `Kleinian.FiniteArea.eventually_eq_of_tendsto`: convergent sequences in a discrete subgroup are
  eventually constant.
-/

open Matrix Filter Topology
open scoped MatrixGroups

noncomputable section

namespace Kleinian.FiniteArea

/-- All entries of `A` have absolute value at most `ε`. -/
def EntriesLE (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) : Prop :=
  ∀ i j, |A i j| ≤ ε

/-- The determinant of an element, in entries. -/
theorem det_eq_one (g : SL(2, ℝ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rwa [Matrix.det_fin_two] at h

/-- Two elements with the same entries are equal. -/
theorem sl_ext {g h : SL(2, ℝ)} (h₁ : g 0 0 = h 0 0) (h₂ : g 0 1 = h 0 1)
    (h₃ : g 1 0 = h 1 0) (h₄ : g 1 1 = h 1 1) : g = h := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- A sequence converges if its entries do. -/
theorem tendsto_of_entries {ι : Type*} {l : Filter ι} {f : ι → SL(2, ℝ)} {L : SL(2, ℝ)}
    (h : ∀ i j, Tendsto (fun n => f n i j) l (𝓝 (L i j))) : Tendsto f l (𝓝 L) :=
  tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => h i j)

/-- A convergent sequence in a discrete subgroup is eventually constant. -/
theorem eventually_eq_of_tendsto {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] {f : ℕ → SL(2, ℝ)}
    {L : SL(2, ℝ)} (hf : ∀ n, f n ∈ Γ) (hL : Tendsto f atTop (𝓝 L)) :
    ∀ᶠ n in atTop, f n = L := by
  have hmem : L ∈ Γ :=
    (Subgroup.isClosed_of_discrete (H := Γ)).mem_of_tendsto hL (Eventually.of_forall hf)
  have h : Tendsto (fun n => (⟨f n, hf n⟩ : Γ)) atTop (𝓝 ⟨L, hmem⟩) := tendsto_subtype_rng.2 hL
  rw [nhds_discrete, tendsto_pure] at h
  exact h.mono fun n hn => congrArg Subtype.val hn

/-- The entries of a product of two matrices. -/
theorem entriesLE_mul {A B : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ} (hA : EntriesLE A a)
    (hB : EntriesLE B b) : EntriesLE (A * B) (2 * a * b) := fun i j => by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have ha : 0 ≤ a := (abs_nonneg _).trans (hA 0 0)
  nlinarith [mul_le_mul (hA i 0) (hB 0 j) (abs_nonneg _) ha,
    mul_le_mul (hA i 1) (hB 1 j) (abs_nonneg _) ha]

/-- The inverse has the same entries up to sign. -/
theorem entriesLE_inv {g : SL(2, ℝ)} {a : ℝ} (hg : EntriesLE g.val a) : EntriesLE (g⁻¹).val a := by
  intro i j
  rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [hg _ _]

/-- Elements near the identity have bounded entries. -/
theorem entriesLE_of_sub_one {g : SL(2, ℝ)} {ε : ℝ} (h : EntriesLE (g.val - 1) ε) (hε : ε ≤ 1) :
    EntriesLE g.val 2 ∧ EntriesLE (g⁻¹).val 2 := by
  have hg : ∀ i j, |g i j| ≤ 2 := fun i j => by
    have h1 : |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    have := h i j
    rw [Matrix.sub_apply] at this
    linarith [abs_sub_abs_le_abs_sub (g i j) ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)]
  exact ⟨hg, entriesLE_inv hg⟩

/-- A commutator is much nearer the identity. -/
theorem entriesLE_commutator {u w : SL(2, ℝ)} {a b : ℝ} (hu : EntriesLE (u.val - 1) a)
    (hw : EntriesLE (w.val - 1) b) (ha : a ≤ 1) (hb : b ≤ 1) :
    EntriesLE ((u * w * u⁻¹ * w⁻¹).val - 1) (64 * a * b) := by
  have e : (u * w * u⁻¹ * w⁻¹).val - 1 =
      ((u.val - 1) * (w.val - 1) - (w.val - 1) * (u.val - 1)) * ((u⁻¹).val * (w⁻¹).val) := by
    have h : (w * u * (u⁻¹ * w⁻¹)).val = 1 := by
      rw [show w * u * (u⁻¹ * w⁻¹) = 1 by group, SpecialLinearGroup.coe_one]
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul w u,
      SpecialLinearGroup.coe_mul] at h
    simp only [SpecialLinearGroup.coe_mul] at h ⊢
    rw [show (u.val - 1) * (w.val - 1) - (w.val - 1) * (u.val - 1) =
      u.val * w.val - w.val * u.val by noncomm_ring, sub_mul, h, ← Matrix.mul_assoc]
  have h1 : EntriesLE ((u.val - 1) * (w.val - 1) - (w.val - 1) * (u.val - 1)) (4 * a * b) :=
    fun i j => by
      rw [Matrix.sub_apply]
      refine (abs_sub _ _).trans ?_
      linarith [entriesLE_mul hu hw i j, entriesLE_mul hw hu i j]
  rw [e]
  intro i j
  refine ((entriesLE_mul h1 (entriesLE_mul (entriesLE_of_sub_one hu ha).2
    (entriesLE_of_sub_one hw hb).2)) i j).trans (le_of_eq ?_)
  ring

/-- **Elements near the identity commute** in a discrete subgroup. -/
theorem commute_of_near_one {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] {u w : SL(2, ℝ)}
    (hu : u ∈ Γ) (hw : w ∈ Γ) (hu1 : EntriesLE (u.val - 1) (1 / 1000))
    (hw1 : EntriesLE (w.val - 1) (1 / 1000)) : Commute u w := by
  by_contra hne
  let s : ℕ → SL(2, ℝ) := fun n => (fun x => u * x * u⁻¹ * x⁻¹)^[n] w
  have hs : ∀ n, s (n + 1) = u * s n * u⁻¹ * (s n)⁻¹ := fun n =>
    Function.iterate_succ_apply' _ _ _
  have hmem : ∀ n, s n ∈ Γ := fun n => by
    induction n with
    | zero => exact hw
    | succ n ih => rw [hs]; exact mul_mem (mul_mem (mul_mem hu ih) (inv_mem hu)) (inv_mem ih)
  have hsmall : ∀ n, EntriesLE ((s n).val - 1) ((1 / 2) ^ n * (1 / 1000)) := fun n => by
    induction n with
    | zero => simpa [s] using hw1
    | succ n ih =>
      rw [hs]
      refine fun i j => (entriesLE_commutator hu1 ih (by norm_num) ?_ i j).trans ?_
      · nlinarith [pow_le_one₀ (n := n) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
      · rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
  have hlim : Tendsto s atTop (𝓝 1) := tendsto_of_entries fun i j => by
    have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * (1 / 1000)) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const (1 / 1000 : ℝ)
      rwa [zero_mul] at h
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) h0)
    simpa [Real.norm_eq_abs] using hsmall n i j
  obtain ⟨N, hN⟩ := (eventually_eq_of_tendsto hmem hlim).exists
  -- the last one not commuting with `u`
  obtain ⟨k, hk, hk'⟩ : ∃ k, ¬ Commute u (s k) ∧ Commute u (s (k + 1)) := by
    by_contra hcon
    push Not at hcon
    have : ∀ k, ¬ Commute u (s k) := fun k => Nat.rec hne (fun k ih => hcon k ih) k
    exact this N (hN ▸ Commute.one_right u)
  set x := s k with hx
  have hxs : EntriesLE (x.val - 1) (1 / 1000) := fun i j => (hsmall k i j).trans
    (mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
  set u' := x * u * x⁻¹ with hu'
  -- `u'` commutes with `u`
  have hc : Commute u u' := by
    have e : u' = (s (k + 1))⁻¹ * u := by rw [hs, ← hx, hu']; group
    rw [e]
    exact hk'.inv_right.mul_right (Commute.refl u)
  obtain ⟨z00, z01, z10⟩ : u' 0 1 * u 1 0 = u 0 1 * u' 1 0 ∧
      u' 0 1 * (u 0 0 - u 1 1) = u 0 1 * (u' 0 0 - u' 1 1) ∧
      u' 1 0 * (u 0 0 - u 1 1) = u 1 0 * (u' 0 0 - u' 1 1) := by
    have e : ∀ i j, (u * u') i j = (u' * u) i j := fun i j => by rw [hc.eq]
    have e00 := e 0 0
    have e01 := e 0 1
    have e10 := e 1 0
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10
    exact ⟨by linear_combination -e00, by linear_combination e01, by linear_combination -e10⟩
  have htr : u' 0 0 + u' 1 1 = u 0 0 + u 1 1 := by
    have h : u'.val.trace = u.val.trace := by
      rw [hu', SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← SpecialLinearGroup.coe_mul,
        inv_mul_cancel_left]
    simpa [Matrix.trace_fin_two] using h
  -- `u' - τ/2 = α (u - τ/2)`
  have hu0 : ¬ (u 0 1 = 0 ∧ u 1 0 = 0 ∧ u 0 0 = u 1 1) := by
    rintro ⟨h₁, h₂, h₃⟩
    refine hk ?_
    have hsc : u.val = u 1 1 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h₁, h₂, h₃]
    exact Subtype.ext (show u.val * x.val = x.val * u.val by rw [hsc]; simp)
  obtain ⟨α, a01, a10, ad⟩ : ∃ α, u' 0 1 = α * u 0 1 ∧ u' 1 0 = α * u 1 0 ∧
      u' 0 0 - u' 1 1 = α * (u 0 0 - u 1 1) := by
    by_cases h₁ : u 0 1 = 0
    · by_cases h₂ : u 1 0 = 0
      · have hd : u 0 0 - u 1 1 ≠ 0 := fun e => hu0 ⟨h₁, h₂, sub_eq_zero.1 e⟩
        rw [h₁, zero_mul] at z01
        rw [h₂, zero_mul] at z10
        exact ⟨(u' 0 0 - u' 1 1) / (u 0 0 - u 1 1),
          by rw [h₁, mul_zero]; exact (mul_eq_zero.1 z01).resolve_right hd,
          by rw [h₂, mul_zero]; exact (mul_eq_zero.1 z10).resolve_right hd, by field_simp⟩
      · refine ⟨u' 1 0 / u 1 0, ?_, by field_simp, ?_⟩ <;> field_simp
        · linear_combination z00
        · linear_combination -z10
    · refine ⟨u' 0 1 / u 0 1, by field_simp, ?_, ?_⟩ <;> field_simp
      · linear_combination -z00
      · linear_combination -z01
  set τ := (u 0 0 + u 1 1) / 2 with hτdef
  have hlin : u'.val - τ • (1 : Matrix (Fin 2) (Fin 2) ℝ) = α • (u.val - τ • 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a01, a10, hτdef] <;> linarith
  -- `x` moves `u - τ` little
  have hα : 0 < α := by
    set A := u.val - τ • (1 : Matrix (Fin 2) (Fin 2) ℝ) with hA
    set m := max |A 0 0| (max |A 0 1| (max |A 1 0| |A 1 1|)) with hm
    have hAm : EntriesLE A m := fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hm]
    have hmpos : 0 < m := by
      by_contra h
      have h0 := fun i j => abs_nonpos_iff.1 ((hAm i j).trans (not_lt.1 h))
      refine hu0 ⟨by simpa [hA] using h0 0 1, by simpa [hA] using h0 1 0, ?_⟩
      have h1 := h0 0 0
      simp [hA, hτdef] at h1
      linarith
    have hxx : x.val * (x⁻¹).val = 1 := by
      rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
    have hmove : (α - 1) • A = ((x.val - 1) * A - A * (x.val - 1)) * (x⁻¹).val := by
      calc (α - 1) • A = x.val * A * (x⁻¹).val - A := by
            rw [sub_smul, one_smul, ← hlin, hA, mul_sub, sub_mul, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.mul_one, hxx, ← SpecialLinearGroup.coe_mul,
              ← SpecialLinearGroup.coe_mul, ← hu']
        _ = x.val * A * (x⁻¹).val - A * x.val * (x⁻¹).val := by
            rw [Matrix.mul_assoc A, hxx, Matrix.mul_one]
        _ = _ := by rw [← sub_mul]; congr 1; noncomm_ring
    have hbound : EntriesLE (((x.val - 1) * A - A * (x.val - 1)) * (x⁻¹).val)
        (2 * (4 * (1 / 1000) * m) * 2) := by
      refine entriesLE_mul (fun i j => ?_) (entriesLE_of_sub_one hxs (by norm_num)).2
      rw [Matrix.sub_apply]
      refine (abs_sub _ _).trans ?_
      linarith [entriesLE_mul hxs hAm i j, entriesLE_mul hAm hxs i j]
    rw [← hmove] at hbound
    by_contra hcon
    have hb : ∀ i j, |A i j| ≤ m / 2 := fun i j => by
      have := hbound i j
      rw [Matrix.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonpos (by linarith [not_lt.1 hcon] : α - 1 ≤ 0)] at this
      nlinarith [abs_nonneg (A i j), not_lt.1 hcon]
    have : m ≤ m / 2 := max_le (hb 0 0) (max_le (hb 0 1) (max_le (hb 1 0) (hb 1 1)))
    linarith
  -- iterate: `x ^ n u x ^ (-n) - τ = α ^ n (u - τ)`
  have hα1 : α = 1 := by
    have aux : ∀ (y : SL(2, ℝ)) (β : ℝ), y ∈ Γ → 0 ≤ β → β < 1 →
        (y * u * y⁻¹).val - τ • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          β • (u.val - τ • 1) → False := by
      intro y β hy hβ0 hβ1 hstep
      have hpow : ∀ n : ℕ, (y ^ n * u * (y ^ n)⁻¹).val - τ • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          β ^ n • (u.val - τ • 1) := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          have hy1 : (y : SL(2, ℝ)).val * (y⁻¹).val = 1 := by
            rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
          calc (y ^ (n + 1) * u * (y ^ (n + 1))⁻¹).val - τ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
              = y.val * ((y ^ n * u * (y ^ n)⁻¹).val - τ • 1) * (y⁻¹).val := by
                rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hy1,
                  pow_succ', ← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul]
                congr 2; rw [_root_.mul_inv_rev]; simp only [mul_assoc]; rfl
            _ = β ^ n • (y.val * (u.val - τ • 1) * (y⁻¹).val) := by
                rw [ih, Matrix.mul_smul, Matrix.smul_mul]
            _ = β ^ n • ((y * u * y⁻¹).val - τ • 1) := by
                congr 1
                rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hy1]
                simp only [SpecialLinearGroup.coe_mul]
            _ = β ^ (n + 1) • (u.val - τ • 1) := by rw [hstep, smul_smul, ← pow_succ]
      have hdetlim : Tendsto (fun n : ℕ => (y ^ n * u * (y ^ n)⁻¹).val) atTop
          (𝓝 (τ • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
        have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).smul_const
          (u.val - τ • (1 : Matrix (Fin 2) (Fin 2) ℝ))).add_const (τ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        rw [zero_smul, zero_add] at h
        exact h.congr fun n => by rw [← hpow, sub_add_cancel]
      have hτ : (τ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 :=
        tendsto_nhds_unique ((continuous_id.matrix_det.tendsto _).comp hdetlim)
          (tendsto_const_nhds.congr fun n => ((y ^ n * u * (y ^ n)⁻¹).det_coe).symm)
      obtain ⟨n, hn⟩ := (eventually_eq_of_tendsto (L := ⟨_, hτ⟩)
        (fun n => mul_mem (mul_mem (pow_mem hy n) hu) (inv_mem (pow_mem hy n)))
        (tendsto_subtype_rng.2 hdetlim)).exists
      have hv : (y ^ n * u * (y ^ n)⁻¹).val = τ • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
        congrArg Subtype.val hn
      have hu_eq : u.val = τ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        calc u.val = ((y ^ n)⁻¹).val * (y ^ n * u * (y ^ n)⁻¹).val * (y ^ n).val := by
              rw [← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul]
              simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
          _ = _ := by
              rw [hv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
                ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
      refine hu0 ⟨?_, ?_, ?_⟩ <;> simp [hu_eq]
    rcases lt_trichotomy α 1 with h | h | h
    · exact (aux x α (hmem k) hα.le h hlin).elim
    · exact h
    · refine (aux x⁻¹ α⁻¹ (inv_mem (hmem k)) (by positivity) (inv_lt_one_of_one_lt₀ h) ?_).elim
      have hx1 : (x⁻¹).val * x.val = 1 := by
        rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
      have h2 : u.val - τ • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          α • ((x⁻¹).val * (u.val - τ • 1) * x.val) := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hlin, mul_sub, sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, hx1, ← SpecialLinearGroup.coe_mul,
          ← SpecialLinearGroup.coe_mul, hu']
        simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      rw [inv_inv]
      simp only [SpecialLinearGroup.coe_mul]
      calc (x⁻¹).val * u.val * x.val - τ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
          = (x⁻¹).val * (u.val - τ • 1) * x.val := by
            rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hx1]
        _ = α⁻¹ • (u.val - τ • 1) := by
            conv_rhs => rw [h2, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  refine hk ?_
  have : u' = u := by
    refine sl_ext ?_ ?_ ?_ ?_
    · rw [hα1] at ad; linarith
    · rw [a01, hα1, one_mul]
    · rw [a10, hα1, one_mul]
    · rw [hα1] at ad; linarith
  exact ((mul_inv_eq_iff_eq_mul.1 (hu' ▸ this)).symm : u * x = x * u)

end Kleinian.FiniteArea
