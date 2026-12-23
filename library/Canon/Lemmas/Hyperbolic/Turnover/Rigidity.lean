/-
Six rotations with turnovers at four corners, far apart, are those of the model tetrahedron.
-/
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.Turnover.Displacement
import Canon.Lemmas.Hyperbolic.Turnover.NearCusps
import Canon.Lemmas.Hyperbolic.Turnover.NormalPair

/-!
# Rigidity of a block with cone angles near zero

Six elements of `SL(2, ℂ)` with traces `2 cᵢⱼ` near `2` give isometries whose products at the four
corners are the identity.  If at each corner the products of the axes are large, they form a
block; if moreover no point is moved little by two of the three, then one isometry, possibly
reversing the orientation, conjugates all six to the rotations about the edges of any four unit
normals with these cosines.

## Main results

* `Hyperbolic.Turnover.isBlockSystem_of_moebius`: the block.
* `Hyperbolic.Turnover.exists_radius_rigidity`: the rigidity.
-/

open Matrix Complex UpperHalfSpace UpperHalfSpace.TruncatedTetrahedron Filter Topology
open scoped MatrixGroups ComplexConjugate

noncomputable section

namespace Hyperbolic

namespace Turnover

open Hyperbolic.UpperHalfSpace

/-- A block only sees the cosines at the six edges. -/
theorem IsBlockSystem.congr_cos {W : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ}
    {c d : Fin 4 → Fin 4 → ℂ} (h : IsBlockSystem W c) (hcd : ∀ i j, i ≠ j → c i j = d i j) :
    IsBlockSystem W d := by
  refine ⟨fun i j hij => ?_, fun σ hσ => ?_⟩
  · rw [← hcd i j hij, ← hcd j i hij.symm]
    exact h.1 i j hij
  · have e : ∀ a b : Fin 4, a ≠ b → c (σ a) (σ b) = d (σ a) (σ b) := fun a b hab =>
      hcd _ _ (σ.injective.ne hab)
    rw [← e 0 1 (by decide), ← e 0 2 (by decide), ← e 0 3 (by decide)]
    exact h.2 σ hσ

variable {M N : SL(2, ℂ)} {k : ℂ}

/-- The traceless part of a matrix of `SL(2, ℂ)` with trace `2k`. -/
theorem sub_smul_one_spec (h : (M : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 * k) :
    ((M : Matrix (Fin 2) (Fin 2) ℂ) - k • 1).trace = 0 ∧
      k ^ 2 + dot ((M : Matrix (Fin 2) (Fin 2) ℂ) - k • 1) ((M : Matrix (Fin 2) (Fin 2) ℂ) - k • 1)
        = 1 := by
  have ht : ((M : Matrix (Fin 2) (Fin 2) ℂ) - k • 1).trace = 0 := by
    rw [trace_sub, trace_smul, trace_one, h]
    simp [mul_comm]
  refine ⟨ht, ?_⟩
  have hd := M.det_coe
  rw [trace_fin_two] at h
  rw [det_fin_two] at hd
  rw [dot_eq ht ht]
  simp
  linear_combination hd - (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * h

/-- Inverse isometries with equal positive traces are inverse matrices. -/
theorem sub_smul_one_swap (hk : k ≠ 0) (hM : (M : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 * k)
    (hN : (N : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 * k) (h : moebius (M * N) = 1) :
    (N : Matrix (Fin 2) (Fin 2) ℂ) - k • 1 = -((M : Matrix (Fin 2) (Fin 2) ℂ) - k • 1) := by
  have hinv : (N : Matrix (Fin 2) (Fin 2) ℂ) = (M : Matrix (Fin 2) (Fin 2) ℂ).adjugate ∨
      (N : Matrix (Fin 2) (Fin 2) ℂ) = -(M : Matrix (Fin 2) (Fin 2) ℂ).adjugate := by
    rcases (moebius_eq_one_iff _).1 h with e | e
    · left
      rw [eq_inv_of_mul_eq_one_right e]
      exact Matrix.SpecialLinearGroup.coe_inv M
    · right
      rw [show N = -M⁻¹ by rw [← inv_mul_cancel_left M N, e, mul_neg, mul_one],
        Matrix.SpecialLinearGroup.coe_neg]
      exact congrArg Neg.neg (Matrix.SpecialLinearGroup.coe_inv M)
  rw [trace_fin_two] at hM hN
  rw [adjugate_fin_two] at hinv
  rcases hinv with e | e
  · rw [e]
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> linear_combination hM
  · refine absurd ?_ hk
    rw [e] at hN
    simp at hN
    linear_combination -(hM + hN) / 4

variable {M : Fin 4 → Fin 4 → SL(2, ℂ)} {c : Fin 4 → Fin 4 → ℝ}
  (hsym : ∀ i j, c j i = c i j) (hpos : ∀ i j, i ≠ j → 0 < c i j)
  (htr : ∀ i j, i ≠ j → (M i j : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 * c i j)
  (hinv : ∀ i j, i ≠ j → moebius (M i j * M j i) = 1)
  (hcorner : ∀ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 →
    moebius (M (σ 0) (σ 1) * M (σ 0) (σ 2) * M (σ 0) (σ 3)) = 1)

include hsym hpos htr hinv hcorner in
/-- **The block**: if the products of the axes at each corner exceed the small differences of the
cosines, every corner is a turnover with product minus one. -/
theorem isBlockSystem_of_moebius
    (hlarge : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ∀ m, m ≠ i → m ≠ j → m ≠ l →
      |c i j * c i l - c i m| <
        ‖dot ((M i j : Matrix (Fin 2) (Fin 2) ℂ) - (c i j : ℂ) • 1)
          ((M i l : Matrix (Fin 2) (Fin 2) ℂ) - (c i l : ℂ) • 1)‖) :
    IsBlockSystem (fun i j => (M i j : Matrix (Fin 2) (Fin 2) ℂ) - (c i j : ℂ) • 1)
      fun i j => (c i j : ℂ) := by
  refine ⟨fun i j hij => ⟨(sub_smul_one_spec (htr i j hij)).1, ?_, by simp [hsym],
    (sub_smul_one_spec (htr i j hij)).2⟩, fun σ hσ => ?_⟩
  · dsimp only
    rw [show c j i = c i j from hsym i j]
    exact sub_smul_one_swap (by exact_mod_cast (hpos i j hij).ne') (htr i j hij)
      (by rw [htr j i hij.symm, hsym]) (hinv i j hij)
  · have ne : ∀ a b : Fin 4, a ≠ b → σ a ≠ σ b := fun a b hab => σ.injective.ne hab
    obtain ⟨tA, qA⟩ := sub_smul_one_spec (htr _ _ (ne 0 1 (by decide)))
    obtain ⟨tB, qB⟩ := sub_smul_one_spec (htr _ _ (ne 0 2 (by decide)))
    obtain ⟨tE, qE⟩ := sub_smul_one_spec (htr _ _ (ne 0 3 (by decide)))
    have hlt := hlarge _ _ _ (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 1 2 (by decide)) _
      (ne 3 0 (by decide)) (ne 3 1 (by decide)) (ne 3 2 (by decide))
    obtain ⟨d, -, -, e⟩ := turnover_of_moebius tA tB tE qA qB qE (add_sub_cancel _ _).symm
      (add_sub_cancel _ _).symm (add_sub_cancel _ _).symm (hcorner σ hσ) fun e => by
        rw [e, ← ofReal_mul, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hlt
        exact lt_irrefl _ hlt
    exact ⟨d, e⟩

/-- If no point is moved less than `τ` by both, the product of the axes is at least `2 τ²`. -/
theorem two_mul_sq_le_norm_dot {A B : SL(2, ℂ)} {a b τ : ℝ} (hτ : 0 ≤ τ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 * a)
    (hB : (B : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 * b) (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1)
    (hfar : ¬ ∃ p : UpperHalfSpace, Real.sinh (dist p (A • p) / 2) < τ ∧
      Real.sinh (dist p (B • p) / 2) < τ) :
    2 * τ ^ 2 ≤ ‖dot ((A : Matrix (Fin 2) (Fin 2) ℂ) - (a : ℂ) • 1)
      ((B : Matrix (Fin 2) (Fin 2) ℂ) - (b : ℂ) • 1)‖ := by
  by_contra hlt
  obtain ⟨tA, qA⟩ := sub_smul_one_spec hA
  obtain ⟨tB, qB⟩ := sub_smul_one_spec hB
  obtain ⟨p, p1, p2⟩ := exists_point_sinh_le tA tB qA qB ha hb (add_sub_cancel _ _).symm
    (add_sub_cancel _ _).symm
    (ε := (τ ^ 2 - ‖dot ((A : Matrix (Fin 2) (Fin 2) ℂ) - (a : ℂ) • 1)
      ((B : Matrix (Fin 2) (Fin 2) ℂ) - (b : ℂ) • 1)‖ / 2) / 2) (by linarith)
  exact hfar ⟨p, lt_of_pow_lt_pow_left₀ 2 hτ (by linarith),
    lt_of_pow_lt_pow_left₀ 2 hτ (by linarith)⟩

/-- **Rigidity of a block.** -/
theorem exists_radius_rigidity {τ : ℝ} (hτ : 0 < τ) :
    ∃ η > 0, ∀ c : Fin 4 → Fin 4 → ℝ, (∀ i j, c j i = c i j) →
      (∀ i j, |c i j - 1| < η ∧ c i j ≤ 1) → ∀ M : Fin 4 → Fin 4 → SL(2, ℂ),
      (∀ i j, i ≠ j → (M i j : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 * c i j) →
      (∀ i j, i ≠ j → moebius (M i j * M j i) = 1) →
      (∀ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 →
        moebius (M (σ 0) (σ 1) * M (σ 0) (σ 2) * M (σ 0) (σ 3)) = 1) →
      (∀ i j l, i ≠ j → i ≠ l → j ≠ l → ¬ ∃ p : UpperHalfSpace,
        Real.sinh (dist p (M i j • p) / 2) < τ ∧ Real.sinh (dist p (M i l • p) / 2) < τ) →
      ∀ (n : Fin 4 → Fin 4 → ℝ) (hn : ∀ i, minkowskiPairing (n i) (n i) = -1),
        (∀ i j, i ≠ j → normalCos n i j = c i j) →
        ∃ Φ : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ i j, i ≠ j →
          Φ * moebius (M i j) * Φ⁻¹ = moebius (normalRotation n hn i j) := by
  obtain ⟨η₂, hη₂, hfold⟩ := exists_radius_nondegenerate
  refine ⟨min η₂ (min (1 / 2) (τ ^ 2 / 4)), by positivity, ?_⟩
  intro c hsym hc M htr hinv hcorner hfar n hn hcos
  have hb : ∀ i j, |c i j - 1| < η₂ ∧ |c i j - 1| < 1 / 2 ∧ |c i j - 1| < τ ^ 2 / 4 := fun i j => by
    have := (hc i j).1
    simp only [lt_min_iff] at this
    exact this
  have hpos : ∀ i j, 0 < c i j := fun i j => by linarith [abs_lt.1 (hb i j).2.1]
  have hsq : ∀ i j, c i j ^ 2 ≤ 1 := fun i j => by
    nlinarith [hpos i j, (hc i j).2]
  set W : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
    (M i j : Matrix (Fin 2) (Fin 2) ℂ) - (c i j : ℂ) • 1 with hW
  have hMW : ∀ i j, (M i j : Matrix (Fin 2) (Fin 2) ℂ) = (c i j : ℂ) • 1 + W i j := fun i j => by
    simp [hW]
  have hblock : IsBlockSystem W fun i j => (c i j : ℂ) := by
    refine isBlockSystem_of_moebius hsym (fun i j _ => hpos i j) htr hinv hcorner
      fun i j l hij hil hjl m _ _ _ => ?_
    refine lt_of_lt_of_le ?_ (two_mul_sq_le_norm_dot hτ.le (htr i j hij) (htr i l hil) (hsq i j)
      (hsq i l) (hfar i j l hij hil hjl))
    have ha := abs_lt.1 (hb i j).2.2
    have hb' := abs_lt.1 (hb i l).2.2
    have he := abs_lt.1 (hb i m).2.2
    have := (hc i j).2
    have := (hc i l).2
    have := (hc i m).2
    have := hpos i j
    have := hpos i l
    rw [abs_lt]
    constructor <;> nlinarith
  have hmodelBlock : IsBlockSystem (normalAxis n) fun i j => (c i j : ℂ) :=
    (isBlockSystem_normalAxis hn).congr_cos fun i j hij => by
      rw [hcos i j hij]
  obtain ⟨hgram, hne⟩ := hfold c fun i j => (hb i j).1
  obtain ⟨g, hg⟩ := hblock.exists_conj_or_conj_map hmodelBlock (by simp)
    (by exact_mod_cast hne.ne') (by rw [blockGram_ofReal, ofReal_re]; exact hgram)
  have hfinish : ∀ i j, i ≠ j → ∀ (X : SL(2, ℂ)),
      (X : Matrix (Fin 2) (Fin 2) ℂ) = (c i j : ℂ) • 1 +
        (g⁻¹ : SL(2, ℂ)) * normalAxis n i j * (g : Matrix (Fin 2) (Fin 2) ℂ) →
      g * X * g⁻¹ = normalRotation n hn i j := fun i j hij X hX => by
    have h1 : (g : Matrix (Fin 2) (Fin 2) ℂ) * (g⁻¹ : SL(2, ℂ)) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    refine Subtype.ext ?_
    rw [coe_normalRotation, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hX,
      hcos i j hij, mul_add, add_mul]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, h1, ← mul_assoc, one_mul]
    simp only [mul_assoc, h1, mul_one]
  have hback : ∀ {X Y : Matrix (Fin 2) (Fin 2) ℂ}, (g : Matrix (Fin 2) (Fin 2) ℂ) * X = Y * g →
      X = (g⁻¹ : SL(2, ℂ)) * Y * (g : Matrix (Fin 2) (Fin 2) ℂ) := fun e => by
    rw [mul_assoc, ← e, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul]
  rcases hg with hg | hg
  · refine ⟨moebius g, fun i j hij => ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, hfinish i j hij _ (by rw [hMW, hback (hg i j hij)])]
  · refine ⟨moebius g * reflection, fun i j hij => ?_⟩
    rw [_root_.mul_inv_rev,
      show reflection⁻¹ = reflection from inv_eq_of_mul_eq_one_right reflection_mul_reflection, ← hfinish i j hij
      (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) (M i j)) (by
        rw [← hback (hg i j hij)]
        ext a b
        have := congrFun (congrFun (hMW i j) a) b
        rw [show Matrix.SpecialLinearGroup.map (starRingEnd ℂ) (M i j) a b = conj (M i j a b) from rfl,
          this]
        fin_cases a <;> fin_cases b <;> simp),
      map_mul, map_mul, map_inv, ← reflection_mul_moebius_mul_reflection]
    simp only [mul_assoc]

end Turnover

end Hyperbolic
