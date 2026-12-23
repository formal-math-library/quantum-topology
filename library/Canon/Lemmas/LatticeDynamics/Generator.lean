/-
The generator of the spectral flow as a sum of local pieces.
-/
import Canon.Lemmas.LatticeDynamics.FiniteRange
import Canon.Lemmas.LatticeDynamics.LocalPiece
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Quasi-locality of the generator of the spectral flow

The averaged evolution of a sum of local terms is a sum over centres `x` and radii `n` of pieces
supported in the balls of radius `n` around `x`, whose norms are bounded by the tail of the weight
beyond a time proportional to `n`, plus an exponential, uniformly in the finite volume.

* `LatticeDynamics.smearedEvolution_mem`: averaged evolutions stay in a local algebra.
* `LatticeDynamics.generatorPiece`: the pieces.
* `LatticeDynamics.exists_norm_generatorPiece_le`: their uniform bound.
-/

open MeasureTheory Real Finset

namespace LatticeDynamics

variable {A : Type*} [CStarAlgebra A]

/-- An averaged evolution with Hamiltonian and element in a closed star subalgebra stays in it. -/
theorem smearedEvolution_mem {S : StarSubalgebra ℂ A} (hS : IsClosed (S : Set A)) {W : ℝ → ℝ}
    (hW : Integrable W) {H a : A} (hH : IsSelfAdjoint H) (hHS : H ∈ S) (ha : a ∈ S) :
    smearedEvolution W H a ∈ S := by
  set p : Submodule ℂ A := S.toSubalgebra.toSubmodule
  have : IsClosed (p : Set A) := hS
  let q : A →L[ℂ] A ⧸ p := ⟨p.mkQ, p.continuous_mkQ⟩
  have h : q (smearedEvolution W H a) = 0 := by
    rw [smearedEvolution, ← q.integral_comp_comm (integrable_heisenberg hW hH a)]
    refine integral_eq_zero_of_ae (.of_forall fun t => ?_)
    exact (Submodule.Quotient.mk_eq_zero p).2
      (by rw [← Complex.coe_smul]; exact p.smul_mem _ (heisenberg_mem hS hHS ha t))
  exact (Submodule.Quotient.mk_eq_zero p).1 h

variable {V : Type*} [DecidableEq V] (G : SiteGeometry V) {P : Finset V → StarSubalgebra ℂ A}

/-- The sum of the pieces of radius `n` of the averaged evolutions of the terms centred at `x`. -/
noncomputable def generatorPiece (hP : IsLocalNet P) (W : ℝ → ℝ) (Λ : Finset V) {ι : Type*}
    [Fintype ι] (anchor : ι → V) (H : A) (a : ι → A) (x : V) (n : ℕ) : A :=
  ∑ i ∈ univ.filter (fun i => anchor i = x),
    hP.localPiece Λ (G.ball x) (smearedEvolution W H (a i)) n

section

variable {hP : IsLocalNet P} {W : ℝ → ℝ} (hW : Integrable W) {Λ : Finset V} {ι : Type*} [Fintype ι]
  {anchor : ι → V} {H : A} (hH : IsSelfAdjoint H) {a : ι → A}

include hW hH

/-- A piece is supported in the volume and in the ball of its centre and radius. -/
theorem generatorPiece_mem (hHΛ : H ∈ P Λ) (ha : ∀ i, a i ∈ P Λ) (x : V) (n : ℕ) :
    generatorPiece G hP W Λ anchor H a x n ∈ P (Λ ∩ G.ball x n) :=
  sum_mem fun i _ => hP.localPiece_mem (G.ball_mono x)
    (smearedEvolution_mem (hP.isClosed Λ) hW hH hHΛ (ha i)) n

/-- The pieces sum to the averaged evolution of the sum of the terms. -/
theorem sum_generatorPiece (hanc : ∀ i, anchor i ∈ Λ) {N : ℕ} (hN : ∀ x ∈ Λ, Λ ⊆ G.ball x N) :
    ∑ x ∈ Λ, ∑ n ∈ range (N + 1), generatorPiece G hP W Λ anchor H a x n
      = smearedEvolution W H (∑ i, a i) := by
  rw [smearedEvolution_sum _ hW hH,
    ← sum_fiberwise_of_maps_to (fun i _ => hanc i) (fun i => smearedEvolution W H (a i))]
  refine sum_congr rfl fun x hx => ?_
  simp only [generatorPiece]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => hP.sum_localPiece_eq_self (hN x hx)

omit hW in
/-- The pieces of self-adjoint terms are self-adjoint. -/
theorem isSelfAdjoint_generatorPiece (ha : ∀ i, IsSelfAdjoint (a i)) (x : V) (n : ℕ) :
    IsSelfAdjoint (generatorPiece G hP W Λ anchor H a x n) := by
  rw [isSelfAdjoint_iff, generatorPiece, star_sum]
  exact sum_congr rfl fun i _ =>
    (hP.isSelfAdjoint_localPiece (isSelfAdjoint_smearedEvolution W hH (ha i)) n).star_eq

end

/-- The bound of the pieces: the integral of `|W|` over the times beyond `(n - 1) / (2 v)` and an
exponential. -/
noncomputable def pieceBound (W : ℝ → ℝ) (v : ℝ) (n : ℕ) : ℝ :=
  (∫ t in {t | ((n : ℝ) - 1) / (2 * v) < |t|}, |W t|) + exp (-(((n : ℝ) - 1) / 2))

/-- The bound of the pieces is nonnegative. -/
theorem pieceBound_nonneg (W : ℝ → ℝ) (v : ℝ) (n : ℕ) : 0 ≤ pieceBound W v n :=
  add_nonneg (integral_nonneg fun _ => abs_nonneg _) (exp_pos _).le

/-- **Uniform bound of the pieces of the generator.** -/
theorem exists_norm_generatorPiece_le (R Q : ℕ) {M : ℝ} (hM : 0 ≤ M) {W : ℝ → ℝ}
    (hW : Integrable W) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧ ∀ {A : Type*} [CStarAlgebra A] {P : Finset V → StarSubalgebra ℂ A}
      (hP : IsLocalNet P) {ι : Type*} [Fintype ι] (S : ι → Finset V) (anchor : ι → V)
      (h a : ι → A) (Λ : Finset V),
      (∀ i, S i ⊆ G.ball (anchor i) R) → (∀ x, (univ.filter fun i => anchor i = x).card ≤ Q) →
      (∀ i, h i ∈ P (S i)) → (∀ i, IsSelfAdjoint (h i)) → (∀ i, ‖h i‖ ≤ M) →
      (∀ i, a i ∈ P (S i)) → (∀ i, ‖a i‖ ≤ M) →
      ∀ x n, ‖generatorPiece G hP W Λ anchor (∑ i, h i) a x n‖ ≤ C * pieceBound W v n := by
  obtain ⟨v, C₁, hv, hC₁, hlr⟩ := exists_norm_commutator_heisenberg_le G R Q hM
  set L := ∫ t, |W t|
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  set C₂ : ℝ := (2 * M + C₁ * M * L + 2 * M * L * exp ((R : ℝ) / 2)) + 1 with hC₂
  have hC₂' : 0 < C₂ := by positivity
  refine ⟨v, (Q + 1) * (2 * C₂ + M * L), hv, by positivity, ?_⟩
  intro A _ P hP ι _ S anchor h a Λ hS hQ hmem hsa hnorm hamem hanorm x n
  have hHsa : IsSelfAdjoint (∑ i, h i) := by simp [isSelfAdjoint_iff, star_sum, (hsa _).star_eq]
  set φ : ℕ → ℝ := fun m =>
    C₂ * ((∫ t in {t | (m : ℝ) / (2 * v) < |t|}, |W t|) + exp (-((m : ℝ) / 2))) with hφ
  have hcomm : ∀ i, anchor i = x → ∀ m, ∀ u ∈ unitary A, u ∈ P (Λ \ G.ball x m) →
      ‖smearedEvolution W (∑ i, h i) (a i) * u - u * smearedEvolution W (∑ i, h i) (a i)‖
        ≤ φ m := by
    intro i hi m u hu humem
    have hu1 : ‖u‖ ≤ 1 := norm_le_one_of_mem_unitary hu
    rcases le_or_gt R m with hm | hm
    · have h1 : ∀ t, ‖heisenberg (∑ i, h i) t (a i) * u - u * heisenberg (∑ i, h i) t (a i)‖
          ≤ C₁ * M * exp (-(m : ℝ)) * exp (v * |t|) := fun t => by
        refine (hlr hP S anchor h hS hQ hmem hsa hnorm x m (S i) (Λ \ G.ball x m) (hi ▸ hS i)
          (fun y hy => lt_of_not_ge fun hle => (mem_sdiff.1 hy).2 ((G.mem_ball x m y).2 hle))
          hm (a i) (hamem i) u humem t).trans ?_
        rw [show C₁ * M * exp (-(m : ℝ)) * exp (v * |t|)
          = C₁ * M * 1 * exp (v * |t| - m) by rw [sub_eq_add_neg, exp_add]; ring]
        gcongr
        exact hanorm i
      refine (norm_commutator_smearedEvolution_le hW hHsa (by positivity) hv.le hu1 h1
        ((m : ℝ) / (2 * v))).trans ?_
      rw [show v * ((m : ℝ) / (2 * v)) = (m : ℝ) / 2 by field_simp,
        mul_assoc (C₁ * M), ← exp_add, show -(m : ℝ) + (m : ℝ) / 2 = -((m : ℝ) / 2) by ring]
      simp only [hφ, mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => abs_nonneg _)) ?_
      · rw [hC₂]
        nlinarith [hanorm i, mul_nonneg (mul_nonneg hC₁.le hM) hL,
          mul_nonneg (mul_nonneg hM hL) (exp_pos ((R : ℝ) / 2)).le]
      · rw [mul_right_comm]
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        rw [hC₂]
        nlinarith [mul_nonneg (mul_nonneg hM hL) (exp_pos ((R : ℝ) / 2)).le]
    · refine (norm_commutator_le _ _).trans ?_
      have h1 : ‖smearedEvolution W (∑ i, h i) (a i)‖ ≤ L * M :=
        (norm_smearedEvolution_le hW hHsa (a i)).trans (mul_le_mul_of_nonneg_left (hanorm i) hL)
      have h2 : 1 ≤ exp ((R : ℝ) / 2) * exp (-((m : ℝ) / 2)) := by
        rw [← exp_add]
        exact one_le_exp (by have : (m : ℝ) ≤ R := Nat.cast_le.2 hm.le; linarith)
      have h3 : 2 * M * L * exp ((R : ℝ) / 2) ≤ C₂ := by
        rw [hC₂]; nlinarith [mul_nonneg (mul_nonneg hC₁.le hM) hL]
      calc 2 * ‖smearedEvolution W (∑ i, h i) (a i)‖ * ‖u‖ ≤ 2 * (L * M) * 1 := by gcongr
        _ ≤ 2 * M * L * exp ((R : ℝ) / 2) * exp (-((m : ℝ) / 2)) := by
            nlinarith [mul_nonneg hM hL]
        _ ≤ C₂ * exp (-((m : ℝ) / 2)) := mul_le_mul_of_nonneg_right h3 (exp_pos _).le
        _ ≤ φ m := mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (integral_nonneg fun _ => abs_nonneg _)) hC₂'.le
  have hterm : ∀ i ∈ univ.filter (fun i => anchor i = x),
      ‖hP.localPiece Λ (G.ball x) (smearedEvolution W (∑ i, h i) (a i)) n‖
        ≤ (2 * C₂ + M * L) * pieceBound W v n := by
    intro i hi
    have hpb := pieceBound_nonneg W v n
    cases n with
    | zero =>
      have h1 : 1 ≤ pieceBound W v 0 := le_add_of_nonneg_of_le
        (integral_nonneg fun _ => abs_nonneg _) (one_le_exp (by norm_num))
      refine (hP.norm_localPiece_zero_le.trans (norm_smearedEvolution_le hW hHsa (a i))).trans ?_
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h1)
      nlinarith [mul_le_mul_of_nonneg_left (hanorm i) hL]
    | succ k =>
      refine (hP.norm_localPiece_succ_le fun m _ _ => hcomm i (Finset.mem_filter.1 hi).2 m).trans ?_
      have hmono : φ (k + 1) ≤ φ k := by
        refine mul_le_mul_of_nonneg_left (add_le_add (setIntegral_mono_set hW.abs.integrableOn
          (.of_forall fun _ => abs_nonneg _) (.of_forall fun t (ht : _ < |t|) =>
            lt_of_le_of_lt ?_ ht)) (exp_le_exp.2 ?_)) hC₂'.le
        · exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
        · push_cast; linarith
      have hk : φ k = C₂ * pieceBound W v (k + 1) := by simp [hφ, pieceBound]
      nlinarith [mul_nonneg (mul_nonneg hM hL) hpb]
  refine (norm_sum_le_of_le _ hterm).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_assoc ((Q : ℝ) + 1)]
  refine mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (by positivity) (pieceBound_nonneg W v n))
  exact le_add_of_le_of_nonneg (by exact_mod_cast hQ x) zero_le_one

end LatticeDynamics
