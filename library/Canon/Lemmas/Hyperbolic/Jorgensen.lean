/-
Jørgensen's inequality for discrete subgroups of SL(2, ℂ).
-/
import Canon.Lemmas.Hyperbolic.ConjugacyTrace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# Jørgensen's inequality

Let `A`, `B` be elements of a discrete subgroup of `SL(2, ℂ)`, let `τ = tr² A - 4` and
`γ = tr (A B A⁻¹ B⁻¹) - 2`.  If `‖τ‖ + ‖γ‖ < 1`, then `γ = 0` or `γ = τ`.  In a discrete
subgroup without torsion other than `-1` each of these two equations makes `A` and `B` commute, so in such a group two
elements with `‖τ‖ + ‖γ‖ < 1` commute.

The proof iterates `B ↦ B A B⁻¹` in a normal form of `A`.  After a correction by powers of `A`
the iterates converge to `A`, so by discreteness they are eventually equal to `A`.

## Main results

* `Hyperbolic.eventually_eq_of_tendsto_of_mem_discrete`: a convergent sequence in a discrete
  subgroup of a Hausdorff group is eventually constant.
* `Hyperbolic.jorgensen_inequality`: the inequality.
* `Hyperbolic.commute_of_trace_commutator_eq_two`: in a discrete subgroup with no torsion but `-1`, two
  elements whose commutator has trace two commute.
* `Hyperbolic.commute_of_jorgensen_lt`: in a discrete subgroup with no torsion but `-1`, two elements with
  `‖τ‖ + ‖γ‖ < 1` commute.
* `Hyperbolic.commute_of_commute_of_ne`: the centraliser of an element other than `±1` is
  commutative.
-/

open Matrix Filter Topology
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic

/-- A convergent sequence in a discrete subgroup of a Hausdorff topological group is eventually
equal to its limit. -/
theorem eventually_eq_of_tendsto_of_mem_discrete {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {H : Subgroup G} [DiscreteTopology H] {f : ℕ → G} {L : G}
    (hf : ∀ n, f n ∈ H) (hL : Tendsto f atTop (𝓝 L)) : ∀ᶠ n in atTop, f n = L := by
  have hmem : L ∈ H :=
    (Subgroup.isClosed_of_discrete (H := H)).mem_of_tendsto hL (Eventually.of_forall hf)
  have h : Tendsto (fun n => (⟨f n, hf n⟩ : H)) atTop (𝓝 ⟨L, hmem⟩) := tendsto_subtype_rng.2 hL
  rw [nhds_discrete, tendsto_pure] at h
  exact h.mono fun n hn => congrArg Subtype.val hn

namespace Jorgensen

/-- The entries of a product in `SL(2, ℂ)`. -/
theorem mul_apply_two (g h : SL(2, ℂ)) (i j : Fin 2) :
    (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- The entries of an inverse in `SL(2, ℂ)`. -/
theorem inv_apply_two (g : SL(2, ℂ)) :
    g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  simp [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

/-- The determinant of an element of `SL(2, ℂ)`. -/
theorem det_eq (g : SL(2, ℂ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rwa [Matrix.det_fin_two] at h

/-- Two elements of `SL(2, ℂ)` with the same entries are equal. -/
theorem ext_two {g h : SL(2, ℂ)} (h00 : g 0 0 = h 0 0) (h01 : g 0 1 = h 0 1)
    (h10 : g 1 0 = h 1 0) (h11 : g 1 1 = h 1 1) : g = h := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- A sequence in `SL(2, ℂ)` converges if its entries do. -/
theorem tendsto_of_entries {ι : Type*} {l : Filter ι} {f : ι → SL(2, ℂ)} {L : SL(2, ℂ)}
    (h00 : Tendsto (fun n => f n 0 0) l (𝓝 (L 0 0)))
    (h01 : Tendsto (fun n => f n 0 1) l (𝓝 (L 0 1)))
    (h10 : Tendsto (fun n => f n 1 0) l (𝓝 (L 1 0)))
    (h11 : Tendsto (fun n => f n 1 1) l (𝓝 (L 1 1))) :
    Tendsto f l (𝓝 L) := by
  refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_)
  fin_cases i <;> fin_cases j <;> assumption

/-- The diagonal matrices of `SL(2, ℂ)`, as a homomorphism on the units of `ℂ`. -/
def diagHom : ℂˣ →* SL(2, ℂ) where
  toFun u := ⟨!![(u : ℂ), 0; 0, ((u⁻¹ : ℂˣ) : ℂ)], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, Units.mul_inv]⟩
  map_one' := by
    refine ext_two ?_ ?_ ?_ ?_ <;> simp
  map_mul' u v := by
    refine Subtype.ext ?_
    change _ = !![(u : ℂ), 0; 0, ((u⁻¹ : ℂˣ) : ℂ)] * !![(v : ℂ), 0; 0, ((v⁻¹ : ℂˣ) : ℂ)]
    rw [Matrix.mul_fin_two]
    simp [mul_comm]

/-- The entries of a diagonal matrix. -/
theorem diagHom_apply (u : ℂˣ) :
    diagHom u 0 0 = (u : ℂ) ∧ diagHom u 0 1 = 0 ∧ diagHom u 1 0 = 0 ∧
      diagHom u 1 1 = (u : ℂ)⁻¹ := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact Units.val_inv_eq_inv_val u

/-- A diagonal matrix with eigenvalue `u`, `u² ≠ 1`, is neither `1` nor `-1`. -/
theorem diagHom_ne {u : ℂˣ} (hu : (u : ℂ) ^ 2 ≠ 1) : diagHom u ≠ 1 ∧ diagHom u ≠ -1 := by
  constructor <;>
  · intro h
    refine hu ?_
    rw [← (diagHom_apply u).1, h]
    simp

/-- The Jordan block with eigenvalue `s`, `s² = 1`. -/
def jordanBlock (s : ℂ) (hs : s ^ 2 = 1) : SL(2, ℂ) :=
  ⟨!![s, 1; 0, s], by rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← sq, hs]⟩

/-- The entries of a Jordan block. -/
theorem jordanBlock_apply (s : ℂ) (hs : s ^ 2 = 1) :
    jordanBlock s hs 0 0 = s ∧ jordanBlock s hs 0 1 = 1 ∧ jordanBlock s hs 1 0 = 0 ∧
      jordanBlock s hs 1 1 = s :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- An element other than `±1` is conjugate to a diagonal matrix with distinct eigenvalues or to
a Jordan block. -/
theorem exists_conj_normalForm {A : SL(2, ℂ)} (h1 : A ≠ 1) (h2 : A ≠ -1) :
    ∃ P : SL(2, ℂ), (∃ u : ℂˣ, (u : ℂ) ^ 2 ≠ 1 ∧ P * A * P⁻¹ = diagHom u) ∨
      ∃ (s : ℂ) (hs : s ^ 2 = 1), P * A * P⁻¹ = jordanBlock s hs := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self ((A 0 0 + A 1 1) ^ 2 - 4)
  set z : ℂ := (A 0 0 + A 1 1 + w) / 2 with hz_def
  have hz : z ^ 2 - (A 0 0 + A 1 1) * z + 1 = 0 := by
    rw [hz_def]
    linear_combination (-1 / 4 : ℂ) * hw
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  by_cases hz1 : z ^ 2 = 1
  · obtain ⟨j00, j01, -, j11⟩ := jordanBlock_apply z hz1
    have hne1 : jordanBlock z hz1 ≠ 1 := fun h => by
      rw [h] at j01
      simp at j01
    have hne2 : jordanBlock z hz1 ≠ -1 := fun h => by
      rw [h] at j01
      simp at j01
    obtain ⟨P, hP⟩ := exists_eq_conj_of_trace_eq h1 h2 hne1 hne2 (by
      rw [j00, j11]
      refine mul_left_cancel₀ hz0 ?_
      linear_combination hz + hz1)
    exact ⟨P, Or.inr ⟨z, hz1, hP.symm⟩⟩
  · obtain ⟨hne1, hne2⟩ := diagHom_ne (u := Units.mk0 z hz0) hz1
    obtain ⟨d00, -, -, d11⟩ := diagHom_apply (Units.mk0 z hz0)
    obtain ⟨P, hP⟩ := exists_eq_conj_of_trace_eq h1 h2 hne1 hne2 (by
      rw [d00, d11, Units.val_mk0]
      field_simp
      linear_combination hz)
    exact ⟨P, Or.inl ⟨_, hz1, hP.symm⟩⟩

/-- The trace of the commutator of `A` and `B`, minus two. -/
theorem trace_commutator_conj (P A B : SL(2, ℂ)) :
    ((P * A * P⁻¹) * (P * B * P⁻¹) * (P * A * P⁻¹)⁻¹ * (P * B * P⁻¹)⁻¹ : SL(2, ℂ)).val.trace =
      (A * B * A⁻¹ * B⁻¹ : SL(2, ℂ)).val.trace := by
  rw [show (P * A * P⁻¹) * (P * B * P⁻¹) * (P * A * P⁻¹)⁻¹ * (P * B * P⁻¹)⁻¹ =
    P * (A * B * A⁻¹ * B⁻¹) * P⁻¹ by group]
  rw [SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← SpecialLinearGroup.coe_mul,
    inv_mul_cancel_left]

/-- Conjugation does not change the trace. -/
theorem trace_conj (P A : SL(2, ℂ)) : (P * A * P⁻¹ : SL(2, ℂ)).val.trace = A.val.trace := by
  rw [SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← SpecialLinearGroup.coe_mul,
    inv_mul_cancel_left]

/-- The trace of the commutator of a diagonal matrix and `B`. -/
theorem trace_commutator_diag (u : ℂˣ) (B : SL(2, ℂ)) :
    (diagHom u * B * (diagHom u)⁻¹ * B⁻¹ : SL(2, ℂ)).val.trace - 2 =
      -(B 0 1 * B 1 0) * ((u : ℂ) - (u : ℂ)⁻¹) ^ 2 := by
  obtain ⟨d00, d01, d10, d11⟩ := diagHom_apply u
  obtain ⟨i00, i01, i10, i11⟩ := inv_apply_two (diagHom u)
  obtain ⟨k00, k01, k10, k11⟩ := inv_apply_two B
  rw [Matrix.trace_fin_two]
  simp only [mul_apply_two, i00, i01, i10, i11, k00, k01, k10, k11, d00, d01, d10, d11]
  field_simp
  linear_combination (2 * (u : ℂ) ^ 2) * det_eq B

/-- The squared trace of a diagonal matrix, minus four. -/
theorem trace_sq_diag (u : ℂˣ) :
    (diagHom u).val.trace ^ 2 - 4 = ((u : ℂ) - (u : ℂ)⁻¹) ^ 2 := by
  obtain ⟨d00, -, -, d11⟩ := diagHom_apply u
  rw [Matrix.trace_fin_two, d00, d11]
  field_simp
  ring

/-- The trace of the commutator of a Jordan block and `B`. -/
theorem trace_commutator_jordan (s : ℂ) (hs : s ^ 2 = 1) (B : SL(2, ℂ)) :
    (jordanBlock s hs * B * (jordanBlock s hs)⁻¹ * B⁻¹ : SL(2, ℂ)).val.trace - 2 =
      B 1 0 ^ 2 := by
  obtain ⟨d00, d01, d10, d11⟩ := jordanBlock_apply s hs
  obtain ⟨i00, i01, i10, i11⟩ := inv_apply_two (jordanBlock s hs)
  obtain ⟨k00, k01, k10, k11⟩ := inv_apply_two B
  rw [Matrix.trace_fin_two]
  simp only [mul_apply_two, i00, i01, i10, i11, k00, k01, k10, k11, d00, d01, d10, d11]
  linear_combination (2 * s ^ 2) * det_eq B + 2 * hs

/-- The entries of `B D B⁻¹` for a diagonal matrix `D`. -/
theorem conj_diag_apply (u : ℂˣ) (B : SL(2, ℂ)) :
    (B * diagHom u * B⁻¹) 0 0 = B 0 0 * B 1 1 * u - B 0 1 * B 1 0 * (u : ℂ)⁻¹ ∧
      (B * diagHom u * B⁻¹) 0 1 = -(B 0 0 * B 0 1 * ((u : ℂ) - (u : ℂ)⁻¹)) ∧
      (B * diagHom u * B⁻¹) 1 0 = B 1 0 * B 1 1 * ((u : ℂ) - (u : ℂ)⁻¹) ∧
      (B * diagHom u * B⁻¹) 1 1 = B 0 0 * B 1 1 * (u : ℂ)⁻¹ - B 0 1 * B 1 0 * u := by
  obtain ⟨d00, d01, d10, d11⟩ := diagHom_apply u
  obtain ⟨k00, k01, k10, k11⟩ := inv_apply_two B
  simp only [mul_apply_two, k00, k01, k10, k11, d00, d01, d10, d11]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The entries of `D B D⁻¹` for a diagonal matrix `D`. -/
theorem diag_conj_apply (w : ℂˣ) (B : SL(2, ℂ)) :
    (diagHom w * B * (diagHom w)⁻¹) 0 0 = B 0 0 ∧
      (diagHom w * B * (diagHom w)⁻¹) 0 1 = (w : ℂ) ^ 2 * B 0 1 ∧
      (diagHom w * B * (diagHom w)⁻¹) 1 0 = B 1 0 / (w : ℂ) ^ 2 ∧
      (diagHom w * B * (diagHom w)⁻¹) 1 1 = B 1 1 := by
  obtain ⟨d00, d01, d10, d11⟩ := diagHom_apply w
  obtain ⟨i00, i01, i10, i11⟩ := inv_apply_two (diagHom w)
  simp only [mul_apply_two, i00, i01, i10, i11, d00, d01, d10, d11]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The entries of `B J B⁻¹` for a Jordan block `J`. -/
theorem conj_jordan_apply (s : ℂ) (hs : s ^ 2 = 1) (B : SL(2, ℂ)) :
    (B * jordanBlock s hs * B⁻¹) 0 0 = s - B 0 0 * B 1 0 ∧
      (B * jordanBlock s hs * B⁻¹) 0 1 = B 0 0 ^ 2 ∧
      (B * jordanBlock s hs * B⁻¹) 1 0 = -B 1 0 ^ 2 ∧
      (B * jordanBlock s hs * B⁻¹) 1 1 = s + B 0 0 * B 1 0 := by
  obtain ⟨d00, d01, d10, d11⟩ := jordanBlock_apply s hs
  obtain ⟨k00, k01, k10, k11⟩ := inv_apply_two B
  simp only [mul_apply_two, k00, k01, k10, k11, d00, d01, d10, d11]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination s * det_eq B
  · ring
  · ring
  · linear_combination s * det_eq B

/-- The iteration `B ↦ B A B⁻¹` stays in a subgroup containing `A` and `B`. -/
theorem iterate_mem {H : Subgroup (SL(2, ℂ))} {A B : SL(2, ℂ)} (hA : A ∈ H) (hB : B ∈ H) :
    ∀ n, (fun C => C * A * C⁻¹)^[n] B ∈ H
  | 0 => hB
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact H.mul_mem (H.mul_mem (iterate_mem hA hB n) hA) (H.inv_mem (iterate_mem hA hB n))

/-- Jørgensen's iteration for a diagonal `A`: if the inequality fails, the off-diagonal entries of
some iterate vanish, and hence those of `B A B⁻¹`. -/
theorem diag_degenerate {H : Subgroup (SL(2, ℂ))} [DiscreteTopology H] {u : ℂˣ} {B : SL(2, ℂ)}
    (hA : diagHom u ∈ H) (hB : B ∈ H)
    (hlt : ‖((u : ℂ) - (u : ℂ)⁻¹) ^ 2‖ * (1 + ‖B 0 1 * B 1 0‖) < 1) (hu : (u : ℂ) ^ 2 ≠ 1) :
    B 0 1 * B 1 0 * (1 + B 0 1 * B 1 0) = 0 := by
  set f : SL(2, ℂ) → SL(2, ℂ) := fun C => C * diagHom u * C⁻¹ with hf
  set S : ℕ → SL(2, ℂ) := fun n => f^[n] B with hS
  set v : ℂ := (u : ℂ) - (u : ℂ)⁻¹ with hv
  set x : ℕ → ℂ := fun n => S n 0 1 * S n 1 0 with hx
  set μ : ℝ := ‖v ^ 2‖ * (1 + ‖B 0 1 * B 1 0‖) with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hu0 : (u : ℂ) ≠ 0 := u.ne_zero
  have hv0 : v ≠ 0 := by
    intro h
    refine hu ?_
    rw [hv, sub_eq_zero] at h
    field_simp at h
    linear_combination h
  have hsucc : ∀ n, S (n + 1) = S n * diagHom u * (S n)⁻¹ := fun n =>
    Function.iterate_succ_apply' f n B
  have ha : ∀ n, S (n + 1) 0 0 = (1 + x n) * u - x n * (u : ℂ)⁻¹ := fun n => by
    rw [hsucc, (conj_diag_apply u (S n)).1]
    linear_combination (u : ℂ) * det_eq (S n)
  have hb : ∀ n, S (n + 1) 0 1 = -(S n 0 0 * S n 0 1 * v) := fun n => by
    rw [hsucc, (conj_diag_apply u (S n)).2.1]
  have hc : ∀ n, S (n + 1) 1 0 = S n 1 0 * S n 1 1 * v := fun n => by
    rw [hsucc, (conj_diag_apply u (S n)).2.2.1]
  have hd : ∀ n, S (n + 1) 1 1 = (1 + x n) * (u : ℂ)⁻¹ - x n * u := fun n => by
    rw [hsucc, (conj_diag_apply u (S n)).2.2.2]
    linear_combination (u : ℂ)⁻¹ * det_eq (S n)
  have hxx : ∀ n, x (n + 1) = -(x n * (1 + x n) * v ^ 2) := fun n => by
    simp only [hx, hb, hc]
    linear_combination -(S n 0 1 * S n 1 0 * v ^ 2) * det_eq (S n)
  -- the products of the off-diagonal entries decrease geometrically
  have hgeo : ∀ n, ‖x n‖ ≤ μ ^ n * ‖x 0‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : ‖x n‖ ≤ ‖x 0‖ :=
        ih.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hμ0 hlt.le))
      have h2 : ‖1 + x n‖ ≤ 1 + ‖x 0‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one]
        linarith
      calc ‖x (n + 1)‖ = ‖x n‖ * (‖1 + x n‖ * ‖v ^ 2‖) := by
            rw [hxx, norm_neg, norm_mul, norm_mul, mul_assoc]
        _ ≤ (μ ^ n * ‖x 0‖) * ((1 + ‖x 0‖) * ‖v ^ 2‖) := by gcongr
        _ = μ ^ (n + 1) * ‖x 0‖ := by
            rw [hμ, pow_succ]
            simp only [hx, hS, Function.iterate_zero, id]
            ring
  have hx0 : Tendsto x atTop (𝓝 0) :=
    squeeze_zero_norm hgeo (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hlt).mul_const ‖x 0‖)
  have haL : Tendsto (fun n => S n 0 0) atTop (𝓝 (u : ℂ)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [ha]
    simpa using ((hx0.const_add 1).mul_const (u : ℂ)).sub (hx0.mul_const (u : ℂ)⁻¹)
  have hdL : Tendsto (fun n => S n 1 1) atTop (𝓝 (u : ℂ)⁻¹) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [hd]
    simpa using ((hx0.const_add 1).mul_const (u : ℂ)⁻¹).sub (hx0.mul_const (u : ℂ))
  have hv1 : ‖v‖ < 1 := by
    have : ‖v‖ ^ 2 < 1 := by
      rw [← norm_pow]
      exact lt_of_le_of_lt (le_mul_of_one_le_right (norm_nonneg _)
        (le_add_of_nonneg_right (norm_nonneg _))) hlt
    exact (sq_lt_one_iff₀ (norm_nonneg _)).1 this
  obtain ⟨r, hr, hr1⟩ := exists_between hv1
  -- the corrected off-diagonal entries tend to zero
  have hbL : Tendsto (fun n => S n 0 1 / (u : ℂ) ^ n) atTop (𝓝 0) := by
    refine (summable_of_ratio_norm_eventually_le hr1 ?_).tendsto_atTop_zero
    have h : Tendsto (fun n => ‖S n 0 0 / u * v‖) atTop (𝓝 ‖v‖) := by
      simpa [hu0] using ((haL.div_const (u : ℂ)).mul_const v).norm
    filter_upwards [h.eventually (gt_mem_nhds hr)] with n hn
    rw [show S (n + 1) 0 1 / (u : ℂ) ^ (n + 1) = -(S n 0 0 / u * v) * (S n 0 1 / (u : ℂ) ^ n) by
      rw [hb, pow_succ]; field_simp, norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)
  have hcL : Tendsto (fun n => S n 1 0 * (u : ℂ) ^ n) atTop (𝓝 0) := by
    refine (summable_of_ratio_norm_eventually_le hr1 ?_).tendsto_atTop_zero
    have h : Tendsto (fun n => ‖S n 1 1 * u * v‖) atTop (𝓝 ‖v‖) := by
      simpa [hu0] using ((hdL.mul_const (u : ℂ)).mul_const v).norm
    filter_upwards [h.eventually (gt_mem_nhds hr)] with n hn
    rw [show S (n + 1) 1 0 * (u : ℂ) ^ (n + 1) = (S n 1 1 * u * v) * (S n 1 0 * (u : ℂ) ^ n) by
      rw [hc, pow_succ]; ring, norm_mul]
    exact mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)
  have h2 : Tendsto (fun n => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  -- the corrected iterates converge to `A`
  set w : ℕ → ℂˣ := fun n => (u⁻¹) ^ n with hw
  set T : ℕ → SL(2, ℂ) := fun n => diagHom (w n) * S (2 * n) * (diagHom (w n))⁻¹ with hT
  have hmem : ∀ n, T n ∈ H := fun n => by
    have h : diagHom (w n) ∈ H := by
      rw [hw, map_pow, map_inv]
      exact H.pow_mem (H.inv_mem hA) n
    exact H.mul_mem (H.mul_mem h (iterate_mem hA hB _)) (H.inv_mem h)
  have hlim : Tendsto T atTop (𝓝 (diagHom u)) := by
    obtain ⟨d00, d01, d10, d11⟩ := diagHom_apply u
    refine tendsto_of_entries ?_ ?_ ?_ ?_
    · simp only [hT, (diag_conj_apply _ _).1, d00]
      exact haL.comp h2
    · simp only [hT, (diag_conj_apply _ _).2.1, d01]
      refine (hbL.comp h2).congr fun n => ?_
      simp only [Function.comp, hw, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
      rw [div_eq_mul_inv, ← inv_pow, ← pow_mul, mul_comm n 2]
      ring
    · simp only [hT, (diag_conj_apply _ _).2.2.1, d10]
      refine (hcL.comp h2).congr fun n => ?_
      simp only [Function.comp, hw, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
      rw [← pow_mul, inv_pow, div_inv_eq_mul, mul_comm n 2]
    · simp only [hT, (diag_conj_apply _ _).2.2.2, d11]
      exact hdL.comp h2
  obtain ⟨N, hN, hN1⟩ :=
    ((eventually_eq_of_tendsto_of_mem_discrete hmem hlim).and (eventually_ge_atTop 1)).exists
  have hdiag : S (2 * N) 0 1 = 0 ∧ S (2 * N) 1 0 = 0 := by
    have e1 : T N 0 1 = 0 := by rw [hN]; rfl
    have e2 : T N 1 0 = 0 := by rw [hN]; rfl
    simp only [hT, (diag_conj_apply _ _).2.1] at e1
    simp only [hT, (diag_conj_apply _ _).2.2.1] at e2
    exact ⟨by simpa using e1, by simpa using e2⟩
  -- descend to the first iterate
  have hdesc : ∀ k, S (k + 1) 0 1 = 0 ∧ S (k + 1) 1 0 = 0 → S 1 0 1 = 0 ∧ S 1 1 0 = 0 := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hk
      refine ih ?_
      have e1 : S (k + 1) 0 0 * S (k + 1) 0 1 = 0 := by
        simpa [hb, hv0] using hk.1
      have e2 : S (k + 1) 1 0 * S (k + 1) 1 1 = 0 := by
        simpa [hc, hv0] using hk.2
      have hdet := det_eq (S (k + 1))
      by_cases hb0 : S (k + 1) 0 1 = 0
      · refine ⟨hb0, ?_⟩
        rw [hb0, zero_mul, sub_zero] at hdet
        exact (mul_eq_zero.1 e2).resolve_right fun h => by simp [h] at hdet
      · have ha0 : S (k + 1) 0 0 = 0 := (mul_eq_zero.1 e1).resolve_right hb0
        rw [ha0, zero_mul, zero_sub] at hdet
        have hd0 : S (k + 1) 1 1 = 0 :=
          (mul_eq_zero.1 e2).resolve_left fun h => by simp [h] at hdet
        -- the trace of an iterate is the trace of `A`, which is not zero
        exfalso
        have hsum : (u : ℂ) + (u : ℂ)⁻¹ = 0 := by
          rw [ha] at ha0
          rw [hd] at hd0
          linear_combination ha0 + hd0
        have h4 : v ^ 2 = -4 := by
          rw [hv]
          linear_combination ((u : ℂ) + (u : ℂ)⁻¹) * hsum - 4 * mul_inv_cancel₀ hu0
        have h4' : ‖v ^ 2‖ = 4 := by rw [h4]; simp
        rw [hμ, h4'] at hlt
        nlinarith [norm_nonneg (B 0 1 * B 1 0)]
  obtain ⟨k, hk⟩ : ∃ k, 2 * N = k + 1 := ⟨2 * N - 1, by omega⟩
  rw [hk] at hdiag
  obtain ⟨h1, h1'⟩ := hdesc k hdiag
  have h : x 1 = 0 := by simp [hx, h1]
  rw [hxx 0, neg_eq_zero, mul_eq_zero] at h
  simpa [hx, hS, hv0] using h

/-- Jørgensen's iteration for a Jordan block: if the inequality fails, `B` fixes the fixed point
of the block. -/
theorem jordan_degenerate {H : Subgroup (SL(2, ℂ))} [DiscreteTopology H] {s : ℂ}
    (hs : s ^ 2 = 1) {B : SL(2, ℂ)} (hA : jordanBlock s hs ∈ H) (hB : B ∈ H)
    (hlt : ‖B 1 0‖ < 1) : B 1 0 = 0 := by
  set f : SL(2, ℂ) → SL(2, ℂ) := fun C => C * jordanBlock s hs * C⁻¹ with hf
  set S : ℕ → SL(2, ℂ) := fun n => f^[n] B with hS
  set r : ℝ := ‖B 1 0‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hsucc : ∀ n, S (n + 1) = S n * jordanBlock s hs * (S n)⁻¹ := fun n =>
    Function.iterate_succ_apply' f n B
  have ha : ∀ n, S (n + 1) 0 0 = s - S n 0 0 * S n 1 0 := fun n => by
    rw [hsucc, (conj_jordan_apply s hs (S n)).1]
  have hb : ∀ n, S (n + 1) 0 1 = S n 0 0 ^ 2 := fun n => by
    rw [hsucc, (conj_jordan_apply s hs (S n)).2.1]
  have hc : ∀ n, S (n + 1) 1 0 = -S n 1 0 ^ 2 := fun n => by
    rw [hsucc, (conj_jordan_apply s hs (S n)).2.2.1]
  have hd : ∀ n, S (n + 1) 1 1 = s + S n 0 0 * S n 1 0 := fun n => by
    rw [hsucc, (conj_jordan_apply s hs (S n)).2.2.2]
  have hgeo : ∀ n, ‖S n 1 0‖ ≤ r ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp [hS, hr]
    | succ n ih =>
      rw [hc, norm_neg, norm_pow]
      calc ‖S n 1 0‖ ^ 2 ≤ (r ^ (n + 1)) ^ 2 := by gcongr
        _ ≤ r ^ (n + 1 + 1) := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one hr0 hlt.le (by omega)
  have hns : ‖s‖ = 1 := by
    have h : ‖s‖ ^ 2 = 1 := by rw [← norm_pow, hs, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg s) two_ne_zero).1 h
  set M : ℝ := max ‖B 0 0‖ (1 / (1 - r)) with hM
  have hM1 : 1 + M * r ≤ M := by
    have h : 1 / (1 - r) ≤ M := le_max_right _ _
    rw [div_le_iff₀ (by linarith)] at h
    nlinarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  have hbd : ∀ n, ‖S n 0 0‖ ≤ M := by
    intro n
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      rw [ha]
      refine (norm_sub_le _ _).trans (le_trans ?_ hM1)
      rw [hns, norm_mul]
      have : ‖S n 1 0‖ ≤ r := (hgeo n).trans (pow_le_of_le_one hr0 hlt.le (by omega))
      gcongr
  have hcL : Tendsto (fun n => S n 1 0) atTop (𝓝 0) :=
    squeeze_zero_norm hgeo
      ((tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hlt))
  have hacL : Tendsto (fun n => S n 0 0 * S n 1 0) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_)
      (by simpa using hcL.norm.const_mul M)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbd n) (norm_nonneg _)
  have haL : Tendsto (fun n => S n 0 0) atTop (𝓝 s) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [ha]
    simpa using hacL.const_sub s
  have hlim : Tendsto S atTop (𝓝 (jordanBlock s hs)) := by
    obtain ⟨d00, d01, d10, d11⟩ := jordanBlock_apply s hs
    refine tendsto_of_entries ?_ ?_ ?_ ?_
    · rw [d00]; exact haL
    · rw [d01, ← tendsto_add_atTop_iff_nat 1]
      simp only [hb]
      simpa [hs] using haL.pow 2
    · rw [d10]; exact hcL
    · rw [d11, ← tendsto_add_atTop_iff_nat 1]
      simp only [hd]
      simpa using hacL.const_add s
  obtain ⟨N, hN⟩ :=
    (eventually_eq_of_tendsto_of_mem_discrete (iterate_mem hA hB) hlim).exists
  have hN0 : S N 1 0 = 0 := by
    rw [show S N = jordanBlock s hs from hN]
    rfl
  have hdesc : ∀ k, S k 1 0 = 0 → S 0 1 0 = 0 := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih => exact fun hk => ih (by simpa [hc] using hk)
  exact hdesc N hN0

/-- Conjugating a discrete subgroup gives a discrete subgroup. -/
theorem discreteTopology_map_conj (H : Subgroup (SL(2, ℂ))) [DiscreteTopology H]
    (P : SL(2, ℂ)) : DiscreteTopology (H.map (MulAut.conj P).toMonoidHom) := by
  refine DiscreteTopology.of_continuous_injective
    (f := fun x : H.map (MulAut.conj P).toMonoidHom => (⟨P⁻¹ * x * P, ?_⟩ : H)) ?_ ?_
  · obtain ⟨y, hy, hxy⟩ := x.2
    rw [← hxy]
    simpa [mul_assoc] using hy
  · exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  · intro x y h
    simpa using congrArg Subtype.val h

/-- Conjugating a torsion free subgroup gives a torsion free subgroup. -/
theorem torsionFree_map_conj {H : Subgroup (SL(2, ℂ))}
    (htf : ∀ g ∈ H, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1 ∨ g = -1) (P : SL(2, ℂ)) :
    ∀ g ∈ H.map (MulAut.conj P).toMonoidHom, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1 ∨ g = -1 := by
  rintro g ⟨g', hg', rfl⟩ k hk hk1
  have h : MulAut.conj P (g' ^ k) = MulAut.conj P 1 := by
    rw [map_pow, map_one]
    exact hk1
  rcases htf g' hg' k hk ((MulAut.conj P).injective h) with rfl | rfl
  · exact .inl (map_one _)
  · exact .inr (by simp [MulAut.conj_apply])

/-- In a discrete subgroup, a diagonal matrix with an eigenvalue of modulus one has finite
order. -/
theorem exists_pow_diag_eq_one {H : Subgroup (SL(2, ℂ))} [DiscreteTopology H] {u : ℂˣ}
    (hA : diagHom u ∈ H) (hu : ‖(u : ℂ)‖ = 1) : ∃ k, 0 < k ∧ diagHom u ^ k = 1 := by
  have hmem : ∀ n : ℕ, ((u : ℂ) ^ n) ∈ Metric.sphere (0 : ℂ) 1 := fun n => by
    simp [hu]
  obtain ⟨w, hw, φ, hφ, hlim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq hmem
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  have hT : Tendsto (fun n => diagHom u ^ φ n) atTop (𝓝 (diagHom (Units.mk0 w hw0))) := by
    obtain ⟨d00, d01, d10, d11⟩ := diagHom_apply (Units.mk0 w hw0)
    refine tendsto_of_entries ?_ ?_ ?_ ?_ <;> simp only [← map_pow]
    · simpa only [(diagHom_apply _).1, d00, Units.val_pow_eq_pow_val, Units.val_mk0,
        Function.comp_def] using hlim
    · rw [d01]
      simp only [(diagHom_apply _).2.1]
      exact tendsto_const_nhds
    · rw [d10]
      simp only [(diagHom_apply _).2.2.1]
      exact tendsto_const_nhds
    · simpa only [(diagHom_apply _).2.2.2, d11, Units.val_pow_eq_pow_val, Units.val_mk0,
        Function.comp_def] using hlim.inv₀ hw0
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_eq_of_tendsto_of_mem_discrete (fun n => H.pow_mem hA (φ n)) hT)
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  refine ⟨φ (N + 1) - φ N, by omega, ?_⟩
  rw [pow_sub _ hlt.le, hN N le_rfl, hN (N + 1) (Nat.le_succ N), mul_inv_cancel]

/-- In a discrete subgroup with no torsion but `-1` the eigenvalues of a diagonal matrix other than `±1` do
not have modulus one. -/
theorem norm_ne_one {H : Subgroup (SL(2, ℂ))} [DiscreteTopology H]
    (htf : ∀ g ∈ H, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1 ∨ g = -1) {u : ℂˣ}
    (hA : diagHom u ∈ H) (hu2 : (u : ℂ) ^ 2 ≠ 1) : ‖(u : ℂ)‖ ≠ 1 := by
  intro hu
  obtain ⟨k, hk, hk1⟩ := exists_pow_diag_eq_one hA hu
  rcases htf _ hA k hk hk1 with h | h
  exacts [(diagHom_ne hu2).1 h, (diagHom_ne hu2).2 h]

/-- A sequence of conjugates of `C` by powers of a diagonal matrix with an eigenvalue inside the
unit disc shows that, in a discrete subgroup, an upper unitriangular `C` is the identity. -/
theorem upper_eq_zero_of_contracting {H : Subgroup (SL(2, ℂ))} [DiscreteTopology H] {u : ℂˣ}
    (hA : diagHom u ∈ H) (hu : ‖(u : ℂ)‖ ≠ 1) {C : SL(2, ℂ)} (hC : C ∈ H)
    (h00 : C 0 0 = 1) (h11 : C 1 1 = 1) (h : C 0 1 = 0 ∨ C 1 0 = 0) : C = 1 := by
  -- replace `u` by `w`, whose powers contract the entry that may be nonzero
  have key : ∀ w : ℂˣ, diagHom w ∈ H →
      Tendsto (fun n : ℕ => ((w ^ n : ℂˣ) : ℂ) ^ 2 * C 0 1) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => C 1 0 / ((w ^ n : ℂˣ) : ℂ) ^ 2) atTop (𝓝 0) → C = 1 := by
    intro w hw hb hc
    have hlim : Tendsto (fun n => diagHom (w ^ n) * C * (diagHom (w ^ n))⁻¹) atTop (𝓝 1) := by
      refine tendsto_of_entries ?_ ?_ ?_ ?_
      · simpa only [(diag_conj_apply _ _).1, h00,
          show (1 : SL(2, ℂ)) 0 0 = 1 by simp] using tendsto_const_nhds (x := (1 : ℂ))
      · simpa only [(diag_conj_apply _ _).2.1,
          show (1 : SL(2, ℂ)) 0 1 = 0 by simp] using hb
      · simpa only [(diag_conj_apply _ _).2.2.1,
          show (1 : SL(2, ℂ)) 1 0 = 0 by simp] using hc
      · simpa only [(diag_conj_apply _ _).2.2.2, h11,
          show (1 : SL(2, ℂ)) 1 1 = 1 by simp] using tendsto_const_nhds (x := (1 : ℂ))
    have hmem : ∀ n : ℕ, diagHom (w ^ n) * C * (diagHom (w ^ n))⁻¹ ∈ H := fun n => by
      have h' : diagHom (w ^ n) ∈ H := by rw [map_pow]; exact H.pow_mem hw n
      exact H.mul_mem (H.mul_mem h' hC) (H.inv_mem h')
    obtain ⟨n, hn⟩ := (eventually_eq_of_tendsto_of_mem_discrete hmem hlim).exists
    exact conj_eq_one_iff.1 hn
  have hu' : diagHom u⁻¹ ∈ H := by rw [map_inv]; exact H.inv_mem hA
  have hpow : ∀ w : ℂ, ‖w‖ < 1 → Tendsto (fun n : ℕ => (w ^ n) ^ 2) atTop (𝓝 0) := fun w hw => by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hw).pow 2
  have hu0 : 0 < ‖(u : ℂ)‖ := norm_pos_iff.2 u.ne_zero
  rcases h with h | h <;> rcases lt_or_gt_of_ne hu with hlt | hlt
  · refine key u⁻¹ hu' (by simp [h]) ?_
    simpa [div_eq_mul_inv] using (hpow _ hlt).const_mul (C 1 0)
  · refine key u hA (by simp [h]) ?_
    have h1 : ‖(u : ℂ)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hlt
    simpa [div_eq_mul_inv] using (hpow _ h1).const_mul (C 1 0)
  · refine key u hA ?_ (by simp [h])
    simpa using (hpow _ hlt).mul_const (C 0 1)
  · refine key u⁻¹ hu' ?_ (by simp [h])
    have h1 : ‖(u : ℂ)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hlt
    simpa using (hpow _ h1).mul_const (C 0 1)

/-- In a discrete subgroup with no torsion but `-1`, an element which shares a fixed point with a diagonal
element commutes with it. -/
theorem commute_diag {H : Subgroup (SL(2, ℂ))} [DiscreteTopology H]
    (htf : ∀ g ∈ H, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1 ∨ g = -1) {u : ℂˣ} {B : SL(2, ℂ)}
    (hA : diagHom u ∈ H) (hB : B ∈ H) (hu : (u : ℂ) ^ 2 ≠ 1) (h : B 0 1 * B 1 0 = 0) :
    Commute (diagHom u) B := by
  have hC := H.mul_mem (H.mul_mem (H.mul_mem hA hB) (H.inv_mem hA)) (H.inv_mem hB)
  obtain ⟨k00, k01, k10, k11⟩ := inv_apply_two B
  obtain ⟨e00, e01, e10, e11⟩ := diag_conj_apply u B
  have hu0 : (u : ℂ) ≠ 0 := u.ne_zero
  have key := upper_eq_zero_of_contracting hA (norm_ne_one htf hA hu) hC
    (by rw [mul_apply_two _ B⁻¹, e00, e01, k00, k10]
        linear_combination det_eq B + (1 - (u : ℂ) ^ 2) * h)
    (by rw [mul_apply_two _ B⁻¹, e10, e11, k01, k11]
        field_simp
        linear_combination (u : ℂ) ^ 2 * det_eq B + ((u : ℂ) ^ 2 - 1) * h)
    (by
      rcases mul_eq_zero.1 h with h' | h'
      · left
        rw [mul_apply_two _ B⁻¹, e00, e01, k01, k11, h']
        ring
      · right
        rw [mul_apply_two _ B⁻¹, e10, e11, k00, k10, h']
        ring)
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at key
  exact key

/-- In a discrete subgroup with no torsion but `-1`, an element which fixes the fixed point of a Jordan block
commutes with it. -/
theorem commute_jordan {H : Subgroup (SL(2, ℂ))} [DiscreteTopology H]
    (htf : ∀ g ∈ H, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1 ∨ g = -1) {s : ℂ} {hs : s ^ 2 = 1} {B : SL(2, ℂ)}
    (hA : jordanBlock s hs ∈ H) (hB : B ∈ H) (hc : B 1 0 = 0) :
    Commute (jordanBlock s hs) B := by
  obtain ⟨j00, j01, j10, j11⟩ := jordanBlock_apply s hs
  have hdet : B 0 0 * B 1 1 = 1 := by
    have := det_eq B
    rwa [hc, mul_zero, sub_zero] at this
  by_cases ha : B 0 0 ^ 2 = 1
  · have hda : B 1 1 = B 0 0 := by linear_combination B 0 0 * hdet - B 1 1 * ha
    refine ext_two ?_ ?_ ?_ ?_ <;> simp only [mul_apply_two, j00, j01, j10, j11, hc, hda] <;> ring
  exfalso
  have hB1 : B ≠ 1 := fun h => ha (by rw [h]; simp)
  have hB2 : B ≠ -1 := fun h => ha (by rw [h]; simp)
  have ha0 : B 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  -- conjugate `B` to a diagonal matrix keeping the block upper triangular
  set Q : SL(2, ℂ) := ⟨!![1, B 0 1 / (B 0 0 - B 1 1); 0, 1], by simp [Matrix.det_fin_two_of]⟩
    with hQ
  have hne : B 0 0 - B 1 1 ≠ 0 := fun h => ha (by linear_combination B 0 0 * h + hdet)
  obtain ⟨q00, q01, q10, q11⟩ : Q 0 0 = 1 ∧ Q 0 1 = B 0 1 / (B 0 0 - B 1 1) ∧ Q 1 0 = 0 ∧
      Q 1 1 = 1 := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨r00, r01, r10, r11⟩ := inv_apply_two Q
  obtain ⟨d00, d01, d10, d11⟩ := diagHom_apply (Units.mk0 (B 0 0) ha0)
  have hconj : MulAut.conj Q B = diagHom (Units.mk0 (B 0 0) ha0) := by
    rw [MulAut.conj_apply]
    refine ext_two ?_ ?_ ?_ ?_ <;>
      simp only [mul_apply_two, r00, r01, r10, r11, q00, q01, q10, q11, d00, d01, d10, d11, hc,
        Units.val_mk0]
    · ring
    · field_simp
      ring
    · ring
    · field_simp
      linear_combination (B 0 0 - B 1 1) * hdet
  have := discreteTopology_map_conj H Q
  have htf' := torsionFree_map_conj htf Q
  have hD : diagHom (Units.mk0 (B 0 0) ha0) ∈ H.map (MulAut.conj Q).toMonoidHom :=
    ⟨B, hB, hconj⟩
  have hJ : MulAut.conj Q (jordanBlock s hs) ∈ H.map (MulAut.conj Q).toMonoidHom :=
    ⟨_, hA, rfl⟩
  have hJe : MulAut.conj Q (jordanBlock s hs) = jordanBlock s hs := by
    rw [MulAut.conj_apply]
    refine ext_two ?_ ?_ ?_ ?_ <;>
      simp only [mul_apply_two, r00, r01, r10, r11, q00, q01, q10, q11, j00, j01, j10, j11] <;>
      ring
  rw [hJe] at hJ
  have hcomm := commute_diag htf' hD hJ ha (by rw [j10, mul_zero])
  have h01 := congrArg (fun g : SL(2, ℂ) => g 0 1) hcomm.eq
  simp only [mul_apply_two, j00, j01, j11, d00, d01, d11, Units.val_mk0] at h01
  refine ha ?_
  field_simp at h01
  linear_combination h01

/-- Conjugation respects commutation. -/
theorem commute_of_conj {P A B : SL(2, ℂ)}
    (h : Commute (MulAut.conj P A) (MulAut.conj P B)) : Commute A B := by
  refine (MulAut.conj P).injective ?_
  rw [map_mul, map_mul]
  exact h.eq

end Jorgensen

open Jorgensen

/-- **Jørgensen's inequality.** If two elements `A`, `B` of a discrete subgroup of `SL(2, ℂ)`
satisfy `‖tr² A - 4‖ + ‖tr [A, B] - 2‖ < 1`, then the trace of the commutator is `2` or is
`tr² A - 2`. -/
theorem jorgensen_inequality {H : Subgroup (SL(2, ℂ))} [DiscreteTopology H] {A B : SL(2, ℂ)}
    (hA : A ∈ H) (hB : B ∈ H)
    (hlt : ‖A.val.trace ^ 2 - 4‖ + ‖(A * B * A⁻¹ * B⁻¹ : SL(2, ℂ)).val.trace - 2‖ < 1) :
    (A * B * A⁻¹ * B⁻¹ : SL(2, ℂ)).val.trace = 2 ∨
      (A * B * A⁻¹ * B⁻¹ : SL(2, ℂ)).val.trace = A.val.trace ^ 2 - 2 := by
  by_cases hA1 : A = 1
  · left
    simp [hA1]
  by_cases hA2 : A = -1
  · left
    have : A * B * A⁻¹ * B⁻¹ = 1 := by
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, hA2]
      simp
    simp [this]
  obtain ⟨P, hP⟩ := exists_conj_normalForm hA1 hA2
  have := discreteTopology_map_conj H P
  set B' : SL(2, ℂ) := P * B * P⁻¹ with hB'def
  have hB' : B' ∈ H.map (MulAut.conj P).toMonoidHom := ⟨B, hB, rfl⟩
  have hA' : P * A * P⁻¹ ∈ H.map (MulAut.conj P).toMonoidHom := ⟨A, hA, rfl⟩
  rw [← trace_commutator_conj P A B, ← trace_conj P A, ← hB'def] at hlt ⊢
  rcases hP with ⟨u, hu, e⟩ | ⟨s, hs, e⟩ <;> rw [e] at hlt hA' ⊢
  · rw [trace_commutator_diag, trace_sq_diag, norm_mul, norm_neg] at hlt
    have h := diag_degenerate hA' hB' (by linarith) hu
    have hγ := trace_commutator_diag u B'
    have hτ := trace_sq_diag u
    rcases mul_eq_zero.1 h with h | h
    · left
      linear_combination hγ - ((u : ℂ) - (u : ℂ)⁻¹) ^ 2 * h
    · right
      linear_combination hγ - hτ - ((u : ℂ) - (u : ℂ)⁻¹) ^ 2 * h
  · left
    rw [trace_commutator_jordan, norm_pow] at hlt
    have hc : ‖B' 1 0‖ < 1 :=
      (sq_lt_one_iff₀ (norm_nonneg _)).1 (lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) hlt)
    have h := jordan_degenerate hs hA' hB' hc
    linear_combination trace_commutator_jordan s hs B' + B' 1 0 * h

/-- In a discrete subgroup with no torsion but `-1` of `SL(2, ℂ)`, two elements whose commutator has trace
two commute. -/
theorem commute_of_trace_commutator_eq_two {H : Subgroup (SL(2, ℂ))} [DiscreteTopology H]
    (htf : ∀ g ∈ H, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1 ∨ g = -1) {A B : SL(2, ℂ)}
    (hA : A ∈ H) (hB : B ∈ H) (h : (A * B * A⁻¹ * B⁻¹ : SL(2, ℂ)).val.trace = 2) :
    Commute A B := by
  by_cases hA1 : A = 1
  · rw [hA1]
    exact Commute.one_left B
  by_cases hA2 : A = -1
  · rw [hA2]
    exact (Commute.one_left B).neg_left
  obtain ⟨P, hP⟩ := exists_conj_normalForm hA1 hA2
  have := discreteTopology_map_conj H P
  have htf' := torsionFree_map_conj htf P
  have hB' : MulAut.conj P B ∈ H.map (MulAut.conj P).toMonoidHom := ⟨B, hB, rfl⟩
  have hA' : MulAut.conj P A ∈ H.map (MulAut.conj P).toMonoidHom := ⟨A, hA, rfl⟩
  rw [← trace_commutator_conj P A B] at h
  refine commute_of_conj (P := P) ?_
  simp only [MulAut.conj_apply] at hA' hB' ⊢
  rcases hP with ⟨u, hu, e⟩ | ⟨s, hs, e⟩ <;> rw [e] at h hA' ⊢
  · refine commute_diag htf' hA' hB' hu ?_
    have hv : ((u : ℂ) - (u : ℂ)⁻¹) ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 fun hv => hu ?_
      field_simp at hv
      linear_combination hv
    have h' := trace_commutator_diag u (P * B * P⁻¹)
    rw [h, sub_self] at h'
    simpa [hv] using h'.symm
  · refine commute_jordan htf' hA' hB' ?_
    have h' := trace_commutator_jordan s hs (P * B * P⁻¹)
    rw [h, sub_self] at h'
    exact pow_eq_zero_iff two_ne_zero |>.1 h'.symm

/-- The centraliser of an element of `SL(2, ℂ)` other than `±1` is commutative. -/
theorem commute_of_commute_of_ne {A B C : SL(2, ℂ)} (h1 : A ≠ 1) (h2 : A ≠ -1)
    (hB : Commute A B) (hC : Commute A C) : Commute B C := by
  obtain ⟨P, hP⟩ := exists_conj_normalForm h1 h2
  refine commute_of_conj (P := P) ?_
  have hB' := hB.map (MulAut.conj P)
  have hC' := hC.map (MulAut.conj P)
  generalize MulAut.conj P B = X at hB' ⊢
  generalize MulAut.conj P C = Y at hC' ⊢
  simp only [MulAut.conj_apply] at hB' hC'
  rcases hP with ⟨u, hu, e⟩ | ⟨s, hs, e⟩ <;> rw [e] at hB' hC'
  · obtain ⟨d00, d01, d10, d11⟩ := diagHom_apply u
    have key : ∀ Z : SL(2, ℂ), Commute (diagHom u) Z → Z 0 1 = 0 ∧ Z 1 0 = 0 := by
      intro Z hZ
      have a1 := congrArg (fun g : SL(2, ℂ) => g 0 1) hZ.eq
      have a2 := congrArg (fun g : SL(2, ℂ) => g 1 0) hZ.eq
      simp only [mul_apply_two, d00, d01, d10, d11] at a1 a2
      have hne : (u : ℂ) - (u : ℂ)⁻¹ ≠ 0 := fun hv => hu (by
        field_simp at hv
        linear_combination hv)
      constructor
      · refine (mul_eq_zero.1 ?_).resolve_left hne
        linear_combination a1
      · refine (mul_eq_zero.1 ?_).resolve_left hne
        linear_combination -a2
    obtain ⟨x01, x10⟩ := key X hB'
    obtain ⟨y01, y10⟩ := key Y hC'
    refine ext_two ?_ ?_ ?_ ?_ <;> simp only [mul_apply_two, x01, x10, y01, y10] <;> ring
  · obtain ⟨d00, d01, d10, d11⟩ := jordanBlock_apply s hs
    have key : ∀ Z : SL(2, ℂ), Commute (jordanBlock s hs) Z → Z 1 0 = 0 ∧ Z 1 1 = Z 0 0 := by
      intro Z hZ
      have a1 := congrArg (fun g : SL(2, ℂ) => g 0 0) hZ.eq
      have a2 := congrArg (fun g : SL(2, ℂ) => g 0 1) hZ.eq
      simp only [mul_apply_two, d00, d01, d10, d11] at a1 a2
      exact ⟨by linear_combination a1, by linear_combination a2⟩
    obtain ⟨x10, x11⟩ := key X hB'
    obtain ⟨y10, y11⟩ := key Y hC'
    refine ext_two ?_ ?_ ?_ ?_ <;> simp only [mul_apply_two, x10, x11, y10, y11] <;> ring

/-- In a discrete subgroup with no torsion but `-1` of `SL(2, ℂ)`, two elements that violate Jørgensen's
inequality commute. -/
theorem commute_of_jorgensen_lt {H : Subgroup (SL(2, ℂ))} [DiscreteTopology H]
    (htf : ∀ g ∈ H, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1 ∨ g = -1) {A B : SL(2, ℂ)}
    (hA : A ∈ H) (hB : B ∈ H)
    (hlt : ‖A.val.trace ^ 2 - 4‖ + ‖(A * B * A⁻¹ * B⁻¹ : SL(2, ℂ)).val.trace - 2‖ < 1) :
    Commute A B := by
  rcases jorgensen_inequality hA hB hlt with h | h
  · exact commute_of_trace_commutator_eq_two htf hA hB h
  by_cases hA1 : A = 1
  · rw [hA1]
    exact Commute.one_left B
  by_cases hA2 : A = -1
  · rw [hA2]
    exact (Commute.one_left B).neg_left
  obtain ⟨P, hP⟩ := exists_conj_normalForm hA1 hA2
  refine commute_of_conj (P := P) ?_
  have := discreteTopology_map_conj H P
  have htf' := torsionFree_map_conj htf P
  have hB' : MulAut.conj P B ∈ H.map (MulAut.conj P).toMonoidHom := ⟨B, hB, rfl⟩
  have hA' : MulAut.conj P A ∈ H.map (MulAut.conj P).toMonoidHom := ⟨A, hA, rfl⟩
  rw [← trace_commutator_conj P A B, ← trace_conj P A] at h
  simp only [MulAut.conj_apply] at hA' hB' ⊢
  generalize P * B * P⁻¹ = X at h hB' ⊢
  rcases hP with ⟨u, hu, e⟩ | ⟨s, hs, e⟩ <;> rw [e] at h hA' ⊢
  · -- `X A X⁻¹` shares a fixed point with `A`, so commutes with it and is diagonal
    have hv : (u : ℂ) - (u : ℂ)⁻¹ ≠ 0 := fun hv => hu (by
      field_simp at hv
      linear_combination hv)
    have hx : X 0 0 * X 1 1 = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero 2 hv)
      linear_combination (trace_commutator_diag u X) - h - trace_sq_diag u
        + ((u : ℂ) - (u : ℂ)⁻¹) ^ 2 * det_eq X
    obtain ⟨-, e01, e10, -⟩ := conj_diag_apply u X
    have hmem := Subgroup.mul_mem _ (Subgroup.mul_mem _ hB' hA') (Subgroup.inv_mem _ hB')
    have hc := commute_diag htf' hA' hmem hu (by
      rw [e01, e10]
      linear_combination -(X 0 1 * X 1 0 * ((u : ℂ) - (u : ℂ)⁻¹) ^ 2) * hx)
    obtain ⟨d00, d01, d10, d11⟩ := diagHom_apply u
    have a1 := congrArg (fun g : SL(2, ℂ) => g 0 1) hc.eq
    have a2 := congrArg (fun g : SL(2, ℂ) => g 1 0) hc.eq
    simp only [mul_apply_two _ (X * _ * _), mul_apply_two (X * _ * _), d00, d01, d10, d11,
      e01, e10] at a1 a2
    have hab : X 0 0 * X 0 1 = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero 2 hv)
      linear_combination -a1
    have hcd : X 1 0 * X 1 1 = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero 2 hv)
      linear_combination -a2
    exfalso
    have hdet := det_eq X
    have hbc : X 0 1 * X 1 0 = -1 := by linear_combination hx - hdet
    have hne : X 0 1 * X 1 0 ≠ 0 := by rw [hbc]; norm_num
    obtain ⟨hb, hc0⟩ := mul_ne_zero_iff.1 hne
    have ha : X 0 0 = 0 := (mul_eq_zero.1 hab).resolve_right hb
    have hd : X 1 1 = 0 := (mul_eq_zero.1 hcd).resolve_left hc0
    have h4 : X ^ 4 = 1 := by
      rw [show X ^ 4 = (X * X) * (X * X) by simp [pow_succ, mul_assoc]]
      refine ext_two ?_ ?_ ?_ ?_ <;> simp [mul_apply_two, ha, hd]
      · linear_combination (X 0 1 * X 1 0 - 1) * hbc
      · linear_combination (X 0 1 * X 1 0 - 1) * hbc
    rcases htf' X hB' 4 (by norm_num) h4 with h | h <;> simp [h] at hbc
  · refine commute_jordan htf' hA' hB' ?_
    obtain ⟨j00, -, -, j11⟩ := jordanBlock_apply s hs
    refine pow_eq_zero_iff two_ne_zero |>.1 ?_
    rw [Matrix.trace_fin_two (jordanBlock s hs).val, j00, j11] at h
    linear_combination -(trace_commutator_jordan s hs X) + h + 4 * hs

end Hyperbolic
