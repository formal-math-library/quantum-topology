/-
Bump functions that move with pieces: stretched metrics and secondary perturbations.
-/
import Canon.InstantonFloer.CobordismOperator
import Canon.Lemmas.InstantonFloer.PerturbationSpace
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Bumps that move with pieces

For pieces that start at the times `τ i` and last one unit of time, `pieceBump I τ` is a smooth
function of the time that is positive only shortly before and after a piece of `I`, and vanishes
while a piece is in progress.  Its products with a holonomy perturbation vary smoothly in a Banach
space of perturbations.  The factor `pieceFactor ρ I τ` grows by `ρ i` during the piece `i`.

## Main results

* `SingularInstanton.contDiff_pieceBump`, `SingularInstanton.pieceBump_eq_zero`,
  `SingularInstanton.pieceBump_add`: it is smooth, vanishes where pieces are in progress, and moves
  with the pieces.
* `SingularInstanton.pieceBump_union`: pieces that come much earlier or later have no influence.
* `SingularInstanton.IsHolonomyPerturbation.exists_contDiff_mul`: the products with a perturbation.
* `SingularInstanton.contDiff_pieceFactor`, `SingularInstanton.pieceFactor_add`: the factor is
  smooth and moves with the pieces.
-/

open scoped ContDiff Quaternion

noncomputable section

namespace SingularInstanton

variable {N : ℕ} (I J : Finset (Fin N)) (τ : Fin N → ℝ) (t : ℝ)

/-- A smooth function that is zero on `[0, 1]` and one at a distance of a quarter and more. -/
def awayFromPiece (s : ℝ) : ℝ :=
  Real.smoothTransition (-(4 * s)) + Real.smoothTransition (4 * (s - 1))

/-- The function is one a quarter before and after the piece. -/
theorem awayFromPiece_eq_one {s : ℝ} (h : s ≤ -(1 / 4) ∨ 5 / 4 ≤ s) : awayFromPiece s = 1 := by
  unfold awayFromPiece
  rcases h with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), zero_add]

/-- The function is zero on the piece. -/
theorem awayFromPiece_eq_zero {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : awayFromPiece s = 0 := by
  unfold awayFromPiece
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]

/-- The bump of a collar vanishes outside the collar. -/
theorem endBump_eq_zero {s : ℝ} (h : s ≤ 1 / 4 ∨ 3 / 4 ≤ s) : endBump s = 0 := by
  unfold endBump
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 3 - 4 * s) (by linarith), mul_zero]

/-- The bump of a collar is one in its middle. -/
theorem endBump_half : endBump (1 / 2) = 1 := by
  norm_num [endBump, Real.smoothTransition.one_of_one_le]

/-- The bump of a collar is smooth. -/
theorem contDiff_endBump : ContDiff ℝ ∞ endBump :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- The sum of the bumps in the collars before and after the pieces of `I`, cut off where a piece of
`I` is in progress. -/
def pieceBump : ℝ :=
  (∑ i ∈ I, (endBump (τ i - t) + endBump (t - τ i - 1))) * ∏ j ∈ I, awayFromPiece (t - τ j)

/-- The function is smooth in the times of the pieces and the time. -/
theorem contDiff_pieceBump : ContDiff ℝ ∞ fun p : (Fin N → ℝ) × ℝ => pieceBump I p.1 p.2 := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h (i : Fin N) : ContDiff ℝ ∞ fun p : (Fin N → ℝ) × ℝ => p.2 - p.1 i :=
    contDiff_snd.sub ((contDiff_apply ℝ ℝ i).comp contDiff_fst)
  refine (ContDiff.sum fun i _ => ?_).mul (contDiff_prod fun j _ => ?_)
  · exact (contDiff_endBump.comp (((contDiff_apply ℝ ℝ i).comp contDiff_fst).sub contDiff_snd)).add
      (contDiff_endBump.comp ((h i).sub contDiff_const))
  · exact (hs.comp (contDiff_const.mul (h j)).neg).add
      (hs.comp (contDiff_const.mul ((h j).sub contDiff_const)))

variable {I J τ t}

/-- The function vanishes where a piece is in progress. -/
theorem pieceBump_eq_zero {j : Fin N} (hj : j ∈ I) (h0 : τ j ≤ t) (h1 : t ≤ τ j + 1) :
    pieceBump I τ t = 0 := by
  rw [pieceBump, Finset.prod_eq_zero hj (awayFromPiece_eq_zero (by linarith) (by linarith)),
    mul_zero]

/-- The function vanishes except in the units of time before and after a piece. -/
theorem pieceBump_outside (h : ∀ i ∈ I, t + 1 ≤ τ i ∨ τ i + 2 ≤ t) : pieceBump I τ t = 0 := by
  rw [pieceBump, Finset.sum_eq_zero fun i hi => ?_, zero_mul]
  rw [endBump_eq_zero ((h i hi).symm.imp (fun h => by linarith) fun h => by linarith),
    endBump_eq_zero ((h i hi).imp (fun h => by linarith) fun h => by linarith), add_zero]

/-- The function moves with the pieces. -/
theorem pieceBump_add {τ' : Fin N → ℝ} {c : ℝ} (h : ∀ i ∈ I, τ' i = τ i + c) :
    pieceBump I τ' (t + c) = pieceBump I τ t := by
  unfold pieceBump
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by
      rw [h i hi, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  · exact Finset.prod_congr rfl fun i hi => by rw [h i hi, add_sub_add_right_eq_sub]

/-- The bumps before and after one piece. -/
theorem pieceBump_singleton (i : Fin N) :
    pieceBump {i} τ t = endBump (τ i - t) + endBump (t - τ i - 1) := by
  rw [pieceBump, Finset.sum_singleton, Finset.prod_singleton]
  by_cases h : t - τ i ≤ -(1 / 4) ∨ 5 / 4 ≤ t - τ i
  · rw [awayFromPiece_eq_one h, mul_one]
  · rw [not_or, not_le, not_le] at h
    rw [endBump_eq_zero (.inl (by linarith)), endBump_eq_zero (.inl (by linarith)), add_zero,
      zero_mul]

/-- Pieces that start one unit of time later, or ended one unit of time before, have no
influence. -/
theorem pieceBump_union (hd : Disjoint I J) (h : ∀ j ∈ J, t + 1 ≤ τ j ∨ τ j + 2 ≤ t) :
    pieceBump (I ∪ J) τ t = pieceBump I τ t := by
  unfold pieceBump
  rw [Finset.sum_union hd, Finset.prod_union hd, Finset.sum_eq_zero (s := J) fun j hj => ?_,
    add_zero, Finset.prod_eq_one (s := J) fun j hj => awayFromPiece_eq_one
      ((h j hj).imp (fun h => by linarith) fun h => by linarith), mul_one]
  rw [endBump_eq_zero ((h j hj).symm.imp (fun h => by linarith) fun h => by linarith),
    endBump_eq_zero ((h j hj).imp (fun h => by linarith) fun h => by linarith), add_zero]

/-- Multiples of holonomy perturbations are holonomy perturbations. -/
theorem IsHolonomyPerturbation.const_mul {V : Set ℍ[ℝ]} {G : Gram} {M : Form} {p : Form → ℝ}
    (hp : IsHolonomyPerturbation V G M p) (r : ℝ) :
    IsHolonomyPerturbation V G M fun B => r * p B := by
  obtain ⟨F, C, hF, π, hπ, rfl⟩ := hp
  have hs : Summable fun i => C i * |π i| := hπ
  refine ⟨F, C, hF, fun i => r * π i, (hs.mul_left |r|).congr fun i => ?_, funext fun B => ?_⟩
  · rw [abs_mul]
    ring
  · simp_rw [mul_assoc]
    exact tsum_mul_left.symm

/-- The products of a holonomy perturbation with a smooth function lie in one Banach space of
perturbations, and vary smoothly there. -/
theorem IsHolonomyPerturbation.exists_contDiff_mul {V : Set ℍ[ℝ]} {G : Gram} {M : Form}
    {p : Form → ℝ} (hp : IsHolonomyPerturbation V G M p) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : E → ℝ} (hk : ContDiff ℝ ∞ k) :
    ∃ F C, IsPerturbationSpace V G M F C ∧ ∃ π : E → lp (fun _ : ℕ => ℝ) 1, ContDiff ℝ ∞ π ∧
      ∀ z, (k z = 0 → π z = 0) ∧ ∀ B ∈ configurationSpace V G M,
        HasSum (fun i => π z i / C i * F i B) (k z * p B) := by
  obtain ⟨F, C, hF, π, hπ, rfl⟩ := hp
  have hs : Summable fun i => C i * |π i| := hπ
  let x : lp (fun _ : ℕ => ℝ) 1 := ⟨fun i => C i * π i, memℓp_gen (by
    simpa [abs_mul, abs_of_pos (hF.1 _)] using hs)⟩
  refine ⟨F, C, hF, fun z => k z • x, hk.smul contDiff_const, fun z =>
    ⟨fun h => (congrArg (· • x) h).trans (zero_smul ℝ x), fun B hB => ?_⟩⟩
  refine ((hF.summable_mul hπ hB).of_abs.hasSum.mul_left (k z)).congr_fun fun i => ?_
  have := (hF.1 i).ne'
  simp only [x, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- The value at a connection is a continuous linear function on a Banach space of perturbations. -/
theorem IsPerturbationSpace.exists_value {V : Set ℍ[ℝ]} {G : Gram} {M : Form}
    {F : ℕ → Form → ℝ} {C : ℕ → ℝ} (h : IsPerturbationSpace V G M F C) {B : Form}
    (hB : B ∈ configurationSpace V G M) :
    ∃ L : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] ℝ, ∀ π, L π = ∑' k, π k / C k * F k B := by
  obtain ⟨K, hK0, hK⟩ := h.exists_abs_le
  have hs (π : lp (fun _ : ℕ => ℝ) 1) : Summable fun k => |π k| := by
    simpa using (lp.memℓp π).summable (by norm_num)
  have hb (π : lp (fun _ : ℕ => ℝ) 1) (k : ℕ) : |π k / C k * F k B| ≤ K * |π k| := by
    have h1 := hK k B hB
    have h2 := h.1 k
    rw [abs_mul, abs_div, abs_of_pos h2, div_mul_eq_mul_div, div_le_iff₀ h2]
    nlinarith [abs_nonneg (π k)]
  have hs' (π : lp (fun _ : ℕ => ℝ) 1) : Summable fun k => π k / C k * F k B :=
    Summable.of_abs (((hs π).mul_left K).of_nonneg_of_le (fun _ => abs_nonneg _) (hb π))
  have hn (π : lp (fun _ : ℕ => ℝ) 1) : ‖π‖ = ∑' k, |π k| := by
    simpa using lp.norm_eq_tsum_rpow (p := 1) (by norm_num) π
  let L : lp (fun _ : ℕ => ℝ) 1 →ₗ[ℝ] ℝ :=
    { toFun := fun π => ∑' k, π k / C k * F k B
      map_add' := fun π π' => by
        rw [← (hs' π).tsum_add (hs' π')]
        exact tsum_congr fun k => by rw [lp.coeFn_add, Pi.add_apply, add_div, add_mul]
      map_smul' := fun r π => by
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun k => by
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_assoc] }
  refine ⟨L.mkContinuous K fun π => ?_, fun π => rfl⟩
  rw [hn, ← tsum_mul_left]
  exact tsum_of_norm_bounded ((hs π).mul_left K).hasSum (hb π)

/-! ### Factors that grow during the pieces -/

section Factor

variable (ρ : Fin N → ℍ[ℝ] → ℝ)

/-- A factor that grows by `ρ i` during the piece `i`, for the pieces of `I`. -/
def pieceFactor (I : Finset (Fin N)) (τ : Fin N → ℝ) (t : ℝ) (x : ℍ[ℝ]) : ℝ :=
  ∑ i ∈ I, Real.smoothTransition (t - τ i) * ρ i x

variable {ρ}

/-- The factor is smooth. -/
theorem contDiff_pieceFactor (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (I : Finset (Fin N)) (τ : Fin N → ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => pieceFactor ρ I τ p.1 p.2 :=
  ContDiff.sum fun i _ => (Real.smoothTransition.contDiff.comp
    (contDiff_fst.sub contDiff_const)).mul ((hρ i).comp contDiff_snd)

/-- The factor is not negative. -/
theorem pieceFactor_nonneg (hρ : ∀ i x, 0 ≤ ρ i x) (I : Finset (Fin N)) (τ : Fin N → ℝ) (t : ℝ)
    (x : ℍ[ℝ]) : 0 ≤ pieceFactor ρ I τ t x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Real.smoothTransition.nonneg _) (hρ i x)

/-- Where no piece is in progress the factor is the sum for the pieces that are over. -/
theorem pieceFactor_eq_sum (h : ∀ i ∈ I, t ≤ τ i ∨ τ i + 1 ≤ t) (x : ℍ[ℝ]) :
    pieceFactor ρ I τ t x = ∑ i ∈ I with τ i < t, ρ i x := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases h i hi with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, if_neg h.not_gt]
  · rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul, if_pos (by linarith)]

/-- The factor moves with the pieces. -/
theorem pieceFactor_add {τ' : Fin N → ℝ} {t' : ℝ} {x : ℍ[ℝ]}
    (h : ∀ i ∈ I, ρ i x ≠ 0 → t' - τ' i = t - τ i) :
    pieceFactor ρ I τ' t' x = pieceFactor ρ I τ t x := by
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hx : ρ i x = 0
  · rw [hx, mul_zero, mul_zero]
  · rw [h i hi hx]

end Factor

end SingularInstanton
