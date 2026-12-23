/-
Elements with one attracting point on a surface with geodesic boundary.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.GeodesicBoundary.Ends

/-!
# Elements with a common attracting point

Two deck transformations of a compact hyperbolic surface with geodesic boundary that attract to the
same point have a common positive power.

## Main statement

* `GarsideBaxter.HigherTeichmuller.IsGeodesicUniformization.exists_pow_eq_pow`
-/

open Filter Function Set Topology Matrix Teichmuller
open scoped MatrixGroups UpperHalfPlane

namespace GarsideBaxter.HigherTeichmuller

open Anosov

variable {Γ : Type*} [Group Γ] {ρ ρ₀ : Γ →* PSL(2, ℝ)} {Δ Δ₀ : Subgroup SL(2, ℝ)} {γ δ : Γ}
  {v w a b : Fin 2 → ℝ} {ι S : Type*} [TopologicalSpace S] {P : ι → SL(2, ℝ)}
  {p : withoutHalfDiscs P → S}

/-- The powers of a matrix on an eigenvector. -/
theorem pow_mulVec {M : SL(2, ℝ)} {lam : ℝ}
    (h : (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v) (n : ℕ) :
    ((M ^ n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul,
      pow_succ']

/-- The positive powers of an element attract to its attracting point. -/
theorem IsFreeRep.isEnd_pow (h : IsFreeRep ρ Δ) (hv : IsEnd ρ γ v) {n : ℕ} (hn : 0 < n) :
    IsEnd ρ (γ ^ n) v := by
  obtain ⟨hv0, h1, M, lam, hM, hlam, hMv⟩ := hv
  refine ⟨hv0, fun h2 => h1 ?_, M ^ n, lam ^ n, by rw [map_pow, ← hM]; rfl, ?_, pow_mulVec hMv n⟩
  · rw [h.eq_one_of_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.2
      ⟨n, hn, h.injective (h2.trans (map_one ρ).symm)⟩), map_one]
  · rw [abs_pow]
    exact one_le_pow₀ hlam

/-- Upper triangular matrices that commute with a given one are bounded when their eigenvalues are,
if the given matrix has two eigenvalues. -/
theorem abs_le_of_commute {T X : SL(2, ℝ)} (hT : T 0 0 ≠ T 1 1) (hX1 : X 1 0 = 0)
    (hc : Commute T X) {B : ℝ} (hX : |X 0 0| ∈ Icc 1 B) (i j : Fin 2) :
    |X i j| ≤ B + 1 + |T 0 1| * (B + 1) / |T 0 0 - T 1 1| := by
  have hc' := congrArg (fun g : SL(2, ℝ) => g 0 1) hc.eq
  have hd := sl2_det X
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hc'
  rw [hX1, mul_zero, sub_zero] at hd
  have h11 : |X 1 1| ≤ 1 := by
    have := congrArg abs hd
    rw [abs_mul, abs_one] at this
    exact (le_mul_of_one_le_left (abs_nonneg _) hX.1).trans_eq this
  have h01 : |X 0 1| ≤ |T 0 1| * (B + 1) / |T 0 0 - T 1 1| := by
    rw [le_div_iff₀ (abs_pos.2 (sub_ne_zero.2 hT)), ← abs_mul,
      show X 0 1 * (T 0 0 - T 1 1) = T 0 1 * (X 0 0 - X 1 1) by linear_combination hc', abs_mul]
    gcongr
    exact (abs_sub _ _).trans (add_le_add hX.2 h11)
  have hB : 0 ≤ B := (abs_nonneg _).trans hX.2
  have h3 : 0 ≤ |T 0 1| * (B + 1) / |T 0 0 - T 1 1| := by positivity
  fin_cases i <;> fin_cases j
  · exact hX.2.trans (by linarith)
  · exact h01.trans (by linarith)
  · exact (abs_eq_zero.2 hX1).trans_le (by linarith)
  · exact h11.trans (by linarith)

namespace IsGeodesicUniformization

/-- **Elements with a common attracting point** have a common positive power. -/
theorem exists_pow_eq_pow [CompactSpace S] (hp : IsGeodesicUniformization P Δ p)
    (h : IsFreeRep ρ Δ) (hγ : IsEnd ρ γ v) (hδ : IsEnd ρ δ v) (z : withoutHalfDiscs P) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ γ ^ m = δ ^ n := by
  have := h.discreteTopology
  obtain ⟨M, hMΔ, hM⟩ := h.exists_mem γ
  obtain ⟨N, hNΔ, hN⟩ := h.exists_mem δ
  obtain ⟨a, ha, hMv⟩ := hp.exists_one_lt_abs h hγ z hMΔ hM
  obtain ⟨b, hb, hNv⟩ := hp.exists_one_lt_abs h hδ z hNΔ hN
  obtain ⟨w, hw⟩ := exists_crossValue_eq_one hγ.1
  have hframe : ∀ {A : SL(2, ℝ)} {c : ℝ}, (A : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = c • v →
      ((ofColumns v w hw)⁻¹ * A * ofColumns v w hw) 0 0 = c ∧
        ((ofColumns v w hw)⁻¹ * A * ofColumns v w hw) 1 0 = 0 ∧ crossValue v
          ((A : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) = 0 := fun {A c} hA => by
    rw [ofColumns_conj, hA]
    simp only [crossValue] at hw
    refine ⟨?_, ?_, ?_⟩ <;> simp [crossValue]
    · linear_combination c * hw
    · ring
    · ring
  set F := ofColumns v w hw
  set T := F⁻¹ * M * F
  obtain ⟨hT0, hT1, hMv'⟩ := hframe hMv
  choose l hl hl' using fun n : ℕ => exists_nat_pow_near (one_le_pow₀ ha.le : 1 ≤ |a| ^ n) hb
  let f : ℕ → SL(2, ℝ) := fun n => (N ^ l n)⁻¹ * M ^ n
  have hfΔ : ∀ n, f n ∈ Δ := fun n => mul_mem (inv_mem (pow_mem hNΔ _)) (pow_mem hMΔ n)
  have hb0 : b ≠ 0 := fun h0 => by norm_num [h0] at hb
  have hfv : ∀ n, (f n : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = (a ^ n / b ^ l n) • v := fun n => by
    rw [Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec, pow_mulVec hMv,
      show a ^ n • v = (a ^ n / b ^ l n) • (((N ^ l n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)
        by rw [pow_mulVec hNv, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ hb0)], mulVec_smul,
      mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mulVec]
  have hTd := sl2_det T
  rw [hT0, hT1, mul_zero, sub_zero] at hTd
  have hdiff : T 0 0 ≠ T 1 1 := fun h0 => by
    rw [← h0, hT0, ← abs_mul_abs_self] at hTd
    nlinarith
  set C := |b| + 1 + |T 0 1| * (|b| + 1) / |T 0 0 - T 1 1|
  have hK : ∀ n, f n ∈ (Δ : Set SL(2, ℝ)) ∩ (fun g => F * g * F⁻¹) ''
      {g : SL(2, ℝ) | ∀ i j, |g.1 i j| ≤ C} := fun n => by
    refine ⟨hfΔ n, F⁻¹ * f n * F, ?_, by simp only; group⟩
    obtain ⟨h0, h1, hv'⟩ := hframe (hfv n)
    have hc : Commute T (F⁻¹ * f n * F) := by
      have := congrArg (fun g => F⁻¹ * g * F) (commute_of_mulVec hMΔ (hfΔ n) hγ.1 hMv' hv').eq
      simpa [T, mul_assoc, Commute, SemiconjBy] using this
    refine abs_le_of_commute hdiff h1 hc ?_
    have hpos := pow_pos (zero_lt_one.trans hb) (l n)
    rw [h0, abs_div, abs_pow, abs_pow, mem_Icc, one_le_div hpos, div_le_iff₀ hpos, ← pow_succ']
    exact ⟨hl n, (hl' n).le⟩
  obtain ⟨i, j, hij, he⟩ := (finite_inter_of_isCompact ((isCompact_setOf_abs_le C).image
    (f := fun g => F * g * F⁻¹) (by fun_prop))).exists_lt_map_eq_of_forall_mem hK
  have hlt : l i < l j := by
    have h1 := smul_left_injective ℝ hγ.1 ((hfv i).symm.trans (he ▸ hfv j))
    have h2 := congrArg abs h1
    have hpos := fun k => pow_pos (zero_lt_one.trans hb) k
    rw [abs_div, abs_div, abs_pow, abs_pow, abs_pow, abs_pow,
      div_eq_div_iff (hpos _).ne' (hpos _).ne'] at h2
    refine (pow_lt_pow_iff_right₀ hb).1 (lt_of_mul_lt_mul_left ?_ (abs_nonneg (a ^ i)))
    rw [abs_pow, h2]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ ha hij) (hpos _)
  have hMi : M ^ i = N ^ l i * ((N ^ l j)⁻¹ * M ^ j) := eq_mul_of_inv_mul_eq he
  refine ⟨j - i, l j - l i, Nat.sub_pos_of_lt hij, Nat.sub_pos_of_lt hlt, h.injective ?_⟩
  rw [map_pow, map_pow, ← hM, ← hN]
  refine congrArg (QuotientGroup.mk (s := Subgroup.center SL(2, ℝ)))
    (show M ^ (j - i) = N ^ (l j - l i) from ?_)
  rw [pow_sub M hij.le, pow_sub N hlt.le, hMi]
  group

/-- **The attracting points of another structure.**  Two elements that attract to one point for the
structure with geodesic boundary do so for every other structure. -/
theorem crossValue_eq_zero_of_isEnd [CompactSpace S] (hp : IsGeodesicUniformization P Δ p)
    (h : IsFreeRep ρ Δ) (h₀ : IsFreeRep ρ₀ Δ₀) (hγ : IsEnd ρ γ v) (hδ : IsEnd ρ δ w)
    (ha : IsEnd ρ₀ γ a) (hb : IsEnd ρ₀ δ b) (z : withoutHalfDiscs P) (hvw : crossValue v w = 0) :
    crossValue a b = 0 := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_of_crossValue_eq_zero hγ.1 hvw
  obtain ⟨m, n, hm, hn, he⟩ := hp.exists_pow_eq_pow h
    (hγ.smul fun hc => hδ.1 (by rw [hc, zero_smul])) hδ z
  exact h₀.crossValue_eq_zero (he ▸ h₀.isEnd_pow ha hm) (h₀.isEnd_pow hb hn)

end IsGeodesicUniformization

end GarsideBaxter.HigherTeichmuller
