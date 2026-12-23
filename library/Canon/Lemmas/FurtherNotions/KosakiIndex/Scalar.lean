/-
The value of the inverse of a conditional expectation at the identity.
-/
import Canon.Lemmas.FurtherNotions.KosakiIndex.Unique
import Canon.Lemmas.VonNeumann.NormalMap
import Canon.Subfactor.Factor
import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-!
# The value at the identity is a scalar

A lower semicontinuous quadratic form `q` with values in `[0, ∞]` that is invariant under the
unitaries of a factor and of its commutant is a multiple `r ‖ξ‖²` of the square of the norm, with
`r` in `[0, ∞]`. For every `ξ` there is a unique `η` with the least value of `q η + ‖η - ξ‖²`. It
depends linearly on `ξ`, so it is a multiple of `ξ`, and this determines `q`.

In particular the inverse `T` of a conditional expectation of a factor has a scalar `T 1`, the index
of Kosaki, also when it is infinite.

## Main results

* `FurtherNotions.kosakiIndex.IsExtendedPositive.exists_eq_mul_enorm_sq`: invariant forms.
* `FurtherNotions.kosakiIndex.IsInverseWeight.apply_one`: the value of the inverse at `1`.
-/

open scoped InnerProductSpace Topology ENNReal NNReal
open Filter VonNeumannAlgebra

noncomputable section

namespace FurtherNotions.kosakiIndex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {q : H → ℝ≥0∞}

omit [CompleteSpace H] in
/-- The parallelogram law for the extended norm. -/
theorem enorm_add_sq_add_enorm_sub_sq (x y : H) :
    ‖x + y‖ₑ ^ 2 + ‖x - y‖ₑ ^ 2 = 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  have h : ∀ z : H, ‖z‖ₑ ^ 2 = ((‖z‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := fun z => by
    rw [enorm_eq_nnnorm, ENNReal.coe_pow]
  rw [h, h, h, h]
  norm_cast
  ext
  push_cast
  have := parallelogram_law_with_norm ℂ x y
  nlinarith

/-- An operator that commutes with the unitaries of a von Neumann algebra is in its commutant. -/
theorem mem_commutant_of_forall_unitary (A : VonNeumannAlgebra H) {x : H →L[ℂ] H}
    (h : ∀ u ∈ A, u ∈ unitary (H →L[ℂ] H) → Commute x u) : x ∈ A.commutant := by
  have := A.isClosed_toStarSubalgebra
  refine mem_commutant_iff.mpr fun y hy => ?_
  have h1 : (⟨y, hy⟩ : A.toStarSubalgebra) ∈
      Submodule.span ℂ (unitary A.toStarSubalgebra : Set A.toStarSubalgebra) :=
    CStarAlgebra.span_unitary A.toStarSubalgebra ▸ Submodule.mem_top
  suffices h2 : ∀ z : A.toStarSubalgebra, z ∈ Submodule.span ℂ
      (unitary A.toStarSubalgebra : Set A.toStarSubalgebra) → Commute x z from (h2 _ h1).eq.symm
  intro z hz
  induction hz using Submodule.span_induction with
  | zero => exact Commute.zero_right x
  | add a b _ _ ha hb => exact ha.add_right hb
  | smul c a _ ha => exact ha.smul_right c
  | mem u hu => exact h u u.2 ⟨congrArg Subtype.val hu.1, congrArg Subtype.val hu.2⟩

/-- The form `q` together with the squared distance from `ξ`. -/
def penalty (q : H → ℝ≥0∞) (ξ η : H) : ℝ≥0∞ := q η + ‖η - ξ‖ₑ ^ 2

namespace IsExtendedPositive

variable (hq : IsExtendedPositive M q)
include hq

/-- The form is homogeneous. -/
theorem map_smul (c : ℂ) (ξ : H) : q (c • ξ) = ‖c‖ₑ ^ 2 * q ξ := hq.1 c ξ

/-- The form vanishes at `0`. -/
theorem map_zero : q 0 = 0 := by simpa using hq.map_smul 0 0

/-- The parallelogram law for the penalty. -/
theorem penalty_add_sub (ξ ξ' p d : H) :
    penalty q (ξ + ξ') (p + d) + penalty q (ξ - ξ') (p - d) =
      2 * penalty q ξ p + 2 * penalty q ξ' d := by
  have h1 := hq.2.1 p d
  have h2 := enorm_add_sq_add_enorm_sub_sq (p - ξ) (d - ξ')
  rw [show p - ξ + (d - ξ') = p + d - (ξ + ξ') by abel,
    show p - ξ - (d - ξ') = p - d - (ξ - ξ') by abel] at h2
  rw [penalty, penalty, penalty, penalty, add_add_add_comm, h1, h2, add_add_add_comm, mul_add,
    mul_add]

/-- Two vectors with a small penalty are close to each other. -/
theorem enorm_sub_sq_le {ξ η η' : H} :
    2 * (⨅ ζ, penalty q ξ ζ) + 2 * ‖(2⁻¹ : ℂ) • (η - η')‖ₑ ^ 2 ≤
      penalty q ξ η + penalty q ξ η' := by
  have h := hq.penalty_add_sub ξ 0 ((2⁻¹ : ℂ) • (η + η')) ((2⁻¹ : ℂ) • (η - η'))
  rw [add_zero, sub_zero, show (2⁻¹ : ℂ) • (η + η') + (2⁻¹ : ℂ) • (η - η') = η by module,
    show (2⁻¹ : ℂ) • (η + η') - (2⁻¹ : ℂ) • (η - η') = η' by module] at h
  rw [h]
  gcongr
  · exact iInf_le _ _
  · rw [penalty, sub_zero]
    exact le_add_self

/-- There is a vector with the least penalty. -/
theorem exists_minimizer (ξ : H) : ∃ a, ∀ η, penalty q ξ a ≤ penalty q ξ η := by
  set m := ⨅ ζ, penalty q ξ ζ with hm
  have hmtop : m ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (iInf_le _ 0)
    simp [penalty, hq.map_zero]
  have h1 : ∀ n : ℕ, ∃ η, penalty q ξ η < m + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n =>
    iInf_lt_iff.mp (ENNReal.lt_add_right hmtop (by simpa using by positivity))
  choose η hη using h1
  have hdist : ∀ n k N : ℕ, N ≤ n → N ≤ k → dist (η n) (η k) ≤ 2 * √(1 / ((N : ℝ) + 1)) := by
    intro n k N hn hk
    have h2 : ∀ n, N ≤ n → penalty q ξ (η n) ≤ m + ENNReal.ofReal (1 / ((N : ℝ) + 1)) :=
      fun n hn => (hη n).le.trans (by gcongr)
    have h3 := (hq.enorm_sub_sq_le (ξ := ξ)).trans (add_le_add (h2 n hn) (h2 k hk))
    rw [← two_mul, mul_add] at h3
    have h4 := (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp
      ((ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hmtop)).mp h3)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    have h5 := Real.le_sqrt_of_sq_le h4
    rw [norm_smul, norm_inv, Complex.norm_ofNat] at h5
    rw [dist_eq_norm]
    linarith
  have hlim : Tendsto (fun N : ℕ => 2 * √(1 / ((N : ℝ) + 1))) atTop (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul 2
    rwa [Real.sqrt_zero, mul_zero] at this
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 _ hdist hlim)
  have hlsc : LowerSemicontinuous (penalty q ξ) := hq.2.2.1.add
    (Continuous.lowerSemicontinuous (by fun_prop))
  refine ⟨a, fun ζ => le_trans (le_of_not_gt fun h => ?_) (iInf_le _ ζ)⟩
  obtain ⟨y, hy, hya⟩ := exists_between h
  have h2 := ha.eventually (hlsc a y hya)
  have h3 : Tendsto (fun n : ℕ => m + ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 m) := by
    have := (ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).const_add m
    rwa [ENNReal.ofReal_zero, add_zero] at this
  exact hy.not_ge (ge_of_tendsto h3 (h2.mono fun n hn => (hn.trans (hη n)).le))

/-- There is only one vector with the least penalty. -/
theorem minimizer_unique {ξ a b : H} (ha : ∀ η, penalty q ξ a ≤ penalty q ξ η)
    (hb : ∀ η, penalty q ξ b ≤ penalty q ξ η) : a = b := by
  have h1 : ∀ c, (∀ η, penalty q ξ c ≤ penalty q ξ η) →
      penalty q ξ c = ⨅ ζ, penalty q ξ ζ := fun c hc => (le_iInf hc).antisymm (iInf_le _ c)
  have h2 := hq.enorm_sub_sq_le (ξ := ξ) (η := a) (η' := b)
  have h3 : (⨅ ζ, penalty q ξ ζ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (iInf_le _ 0)
    simp [penalty, hq.map_zero]
  rw [h1 a ha, h1 b hb, ← two_mul] at h2
  have h4 : 2 * ‖(2⁻¹ : ℂ) • (a - b)‖ₑ ^ 2 = 0 := by
    have := ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2)) h3
    exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left this).mp (by simpa using h2))
  simpa [sub_eq_zero] using h4

/-- A form with values in `[0, ∞]` that is invariant under the unitaries of a factor and of its
commutant is a multiple of the square of the norm. -/
theorem exists_eq_mul_enorm_sq (hM : M.IsFactorB) (hq' : IsExtendedPositive M.commutant q) :
    ∃ r : ℝ≥0∞, ∀ ξ, q ξ = r * ‖ξ‖ₑ ^ 2 := by
  choose a ha using hq.exists_minimizer
  have huniq : ∀ {ξ b}, (∀ η, penalty q ξ b ≤ penalty q ξ η) → a ξ = b := fun hb =>
    hq.minimizer_unique (ha _) hb
  have hzero : ∀ ξ, penalty q ξ 0 = ‖ξ‖ₑ ^ 2 := fun ξ => by
    rw [penalty, hq.map_zero, zero_add, zero_sub, enorm_neg]
  have htop : ∀ ξ, penalty q ξ (a ξ) ≠ ⊤ := fun ξ =>
    ne_top_of_le_ne_top (by simp [hzero]) (ha ξ 0)
  have hadd : ∀ ξ ξ', a (ξ + ξ') = a ξ + a ξ' := by
    intro ξ ξ'
    refine huniq fun η => ?_
    have h1 := hq.penalty_add_sub ξ ξ' ((2⁻¹ : ℂ) • (η + a (ξ - ξ')))
      ((2⁻¹ : ℂ) • (η - a (ξ - ξ')))
    rw [show (2⁻¹ : ℂ) • (η + a (ξ - ξ')) + (2⁻¹ : ℂ) • (η - a (ξ - ξ')) = η by module,
      show (2⁻¹ : ℂ) • (η + a (ξ - ξ')) - (2⁻¹ : ℂ) • (η - a (ξ - ξ')) = a (ξ - ξ') by module]
      at h1
    have h2 := hq.penalty_add_sub ξ ξ' (a ξ) (a ξ')
    refine (ENNReal.add_le_add_iff_right (htop (ξ - ξ'))).mp ?_
    rw [h1]
    refine le_trans ?_ (add_le_add (mul_le_mul_right (ha ξ _) 2) (mul_le_mul_right (ha ξ' _) 2))
    rw [← h2]
    exact add_le_add_right (ha (ξ - ξ') _) _
  have hsmul : ∀ (c : ℂ) ξ, a (c • ξ) = c • a ξ := by
    intro c ξ
    have h1 : ∀ η, penalty q (c • ξ) (c • η) = ‖c‖ₑ ^ 2 * penalty q ξ η := fun η => by
      rw [penalty, penalty, hq.map_smul, ← smul_sub, enorm_smul, mul_pow, mul_add]
    refine huniq fun η => ?_
    rcases eq_or_ne c 0 with rfl | hc
    · simp [hzero]
    · rw [← smul_inv_smul₀ hc η, h1, h1]
      gcongr
      exact ha ξ _
  have hnorm : ∀ ξ, ‖a ξ‖ ≤ 2 * ‖ξ‖ := by
    intro ξ
    have h1 : ‖a ξ - ξ‖ₑ ^ 2 ≤ ‖ξ‖ₑ ^ 2 := le_add_self.trans ((ha ξ 0).trans_eq (hzero ξ))
    have h2 := enorm_le_iff_norm_le.mp ((ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.mp h1)
    have h3 := norm_add_le (a ξ - ξ) ξ
    rw [sub_add_cancel] at h3
    linarith
  let A : H →L[ℂ] H := LinearMap.mkContinuous ⟨⟨a, hadd⟩, hsmul⟩ 2 hnorm
  have hunit : ∀ u : H →L[ℂ] H, u ∈ unitary (H →L[ℂ] H) → (∀ ξ, q (u ξ) = q ξ) → Commute A u := by
    intro u hu hqu
    have h1 : ∀ ξ η, penalty q (u ξ) (u η) = penalty q ξ η := fun ξ η => by
      rw [penalty, penalty, hqu, ← map_sub, ← ofReal_norm, ← ofReal_norm,
        ContinuousLinearMap.norm_map_of_mem_unitary hu]
    refine ContinuousLinearMap.ext fun ξ => huniq fun η => ?_
    have h2 : u (star u η) = η :=
      congrArg (fun T : H →L[ℂ] H => T η) (Unitary.mul_star_self_of_mem hu)
    change penalty q (u ξ) (u (a ξ)) ≤ penalty q (u ξ) η
    rw [← h2, h1, h1]
    exact ha ξ _
  obtain ⟨c, hc⟩ : ∃ c : ℂ, A = c • (1 : H →L[ℂ] H) := by
    refine hM A ?_ (mem_commutant_of_forall_unitary M fun u hu huu => hunit u huu
      (hq'.2.2.2 u (by rwa [M.commutant_commutant]) huu))
    rw [← M.commutant_commutant]
    exact mem_commutant_of_forall_unitary M.commutant fun u hu huu => hunit u huu
      (hq.2.2.2 u hu huu)
  have hac : ∀ ξ η, penalty q ξ (c • ξ) ≤ penalty q ξ η := fun ξ η =>
    (congrArg (fun T : H →L[ℂ] H => penalty q ξ (T ξ)) hc).ge.trans (ha ξ η)
  -- the value on a vector where the form is finite
  have key : ∀ ξ, ξ ≠ 0 → q ξ ≠ ⊤ → c ≠ 0 ∧ q ξ = ENNReal.ofReal (c.re⁻¹ - 1) * ‖ξ‖ₑ ^ 2 := by
    intro ξ hξ hqξ
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0, q ξ = Q := ⟨(q ξ).toNNReal, (ENNReal.coe_toNNReal hqξ).symm⟩
    have hn : 0 < ‖ξ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hξ) 2
    have h1 : ∀ t : ℂ, penalty q ξ (t • ξ) =
        ENNReal.ofReal (‖t‖ ^ 2 * Q + ‖t - 1‖ ^ 2 * ‖ξ‖ ^ 2) := fun t => by
      rw [penalty, hq.map_smul, show t • ξ - ξ = (t - 1) • ξ by module, enorm_smul, mul_pow, hQ,
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
        ofReal_norm, ofReal_norm, ENNReal.ofReal_coe_nnreal]
    have hS : 0 < Q + ‖ξ‖ ^ 2 := by positivity
    set t : ℝ := ‖ξ‖ ^ 2 / (Q + ‖ξ‖ ^ 2) with ht
    have hSt : (Q + ‖ξ‖ ^ 2) * t = ‖ξ‖ ^ 2 := by rw [ht]; field_simp
    have h2 := hac ξ ((t : ℂ) • ξ)
    rw [h1, h1, ENNReal.ofReal_le_ofReal_iff (by positivity), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply] at h2
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im] at h2
    have h3 : (Q + ‖ξ‖ ^ 2) * (c.re - t) ^ 2 ≤ 0 := by
      nlinarith [mul_nonneg hS.le (sq_nonneg c.im)]
    have h4 : c.re = t := by
      have := nonpos_of_mul_nonpos_right h3 hS
      nlinarith [sq_nonneg (c.re - t)]
    have htpos : 0 < t := by positivity
    refine ⟨fun hc0 => by rw [hc0, Complex.zero_re] at h4; linarith, ?_⟩
    have h5 : (Q : ℝ) = (t⁻¹ - 1) * ‖ξ‖ ^ 2 := by
      rw [ht]
      field_simp
      ring
    rw [h4, hQ, ← ENNReal.ofReal_coe_nnreal, h5, ENNReal.ofReal_mul', ENNReal.ofReal_pow
      (norm_nonneg _), ofReal_norm]
    positivity
  by_cases h : ∃ ξ, ξ ≠ 0 ∧ q ξ ≠ ⊤
  · obtain ⟨ξ₀, hξ₀, hq₀⟩ := h
    have hc0 := (key ξ₀ hξ₀ hq₀).1
    refine ⟨ENNReal.ofReal (c.re⁻¹ - 1), fun ξ => ?_⟩
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [hq.map_zero]
    refine (key ξ hξ ?_).2
    have h1 := le_self_add.trans ((hac (c⁻¹ • ξ) 0).trans_eq (hzero _))
    rw [smul_inv_smul₀ hc0] at h1
    exact ne_top_of_le_ne_top (by simp) h1
  · push Not at h
    refine ⟨⊤, fun ξ => ?_⟩
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [hq.map_zero]
    · rw [h ξ hξ, ENNReal.top_mul (by simpa using hξ)]

end IsExtendedPositive

/-- An operator-valued weight of a factor's commutant has a scalar value at the identity. -/
theorem IsOperatorValuedWeight.exists_apply_one_eq (hM : M.IsFactorB) {P : VonNeumannAlgebra H}
    {T : (H →L[ℂ] H) → H → ℝ≥0∞} (hT : IsOperatorValuedWeight M.commutant P T) :
    ∃ r : ℝ≥0∞, ∀ ξ, T 1 ξ = r * ‖ξ‖ₑ ^ 2 := by
  obtain ⟨-, hpos, -, hconj, -⟩ := hT
  have h := hpos 1 (one_mem P) zero_le_one
  refine IsExtendedPositive.exists_eq_mul_enorm_sq (M := M)
    ⟨h.1, h.2.1, h.2.2.1, fun u hu huu ξ => ?_⟩ hM h
  rw [← hconj u hu 1 (one_mem P) zero_le_one, mul_one, Unitary.star_mul_self_of_mem huu]

/-- **The value at the identity** of the inverse of a conditional expectation of a factor onto a
subfactor is the index, also when this is infinite. -/
theorem IsInverseWeight.apply_one [Nontrivial H] (hN : N.IsFactorB) (hM : M.IsFactorB)
    {T : (H →L[ℂ] H) → H → ℝ≥0∞} (hT : IsInverseWeight N M E T) (ξ : H) :
    T 1 ξ = kosakiIndex N M E * ‖ξ‖ₑ ^ 2 := by
  obtain ⟨r, hr⟩ := IsOperatorValuedWeight.exists_apply_one_eq hM hT.2.2.2.1
  suffices h : kosakiIndex N M E = r by rw [h, hr]
  refine le_antisymm (sInf_le ⟨inferInstance, hN, hM, T, hT, hr⟩)
    (le_sInf fun s ⟨_, _, _, T', hT', hs⟩ => ?_)
  obtain ⟨ζ, hζ⟩ := exists_ne (0 : H)
  have h1 := hr ζ
  rw [hT.eq_inverseWeight (one_mem _) zero_le_one, ← hT'.eq_inverseWeight (one_mem _) zero_le_one,
    hs] at h1
  exact ((ENNReal.mul_left_inj (pow_ne_zero 2 (enorm_ne_zero.2 hζ)) (by simp)).1 h1).ge

end FurtherNotions.kosakiIndex
