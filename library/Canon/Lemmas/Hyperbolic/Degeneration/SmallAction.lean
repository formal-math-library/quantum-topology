/-
Almost common axes in discrete groups of isometries of hyperbolic 3-space.
-/
import Canon.Lemmas.Geometry.Metric.RescaledLimit
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.GeodesicLine
import Canon.Lemmas.Hyperbolic.Jorgensen
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Small actions on limit trees

Two elements of a discrete torsion-free subgroup of `SL(2, ℂ)` that move two points `a`, `b` by
little compared with the distance from `a` to `b` commute: seen from the middle of the segment both
are nearly diagonal, so their commutator is close to the identity and the inequality of Jørgensen
makes it commute with both. In a rescaled limit of discrete faithful representations this says
that the stabiliser of two points is abelian: the action on the limit tree is small.

## Main results

* `Hyperbolic.commute_of_dist_smul_le`: the quantitative statement in hyperbolic space.
* `Hyperbolic.commute_of_fixed_pair`: the stabiliser of two distinct points of a rescaled limit of
  discrete faithful representations of a torsion-free group is abelian.
-/

open Matrix MatrixGroups Filter Topology

namespace Hyperbolic

open Jorgensen UpperHalfSpace

/-- The entries of a product of two `2 × 2` matrices are at most twice the product of bounds for
the entries of the factors. -/
theorem norm_mul_apply_le {X Y : Matrix (Fin 2) (Fin 2) ℂ} {x y : ℝ}
    (hX : ∀ i j, ‖X i j‖ ≤ x) (hY : ∀ i j, ‖Y i j‖ ≤ y) (i j : Fin 2) :
    ‖(X * Y) i j‖ ≤ 2 * x * y := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have h : ∀ k, ‖X i k * Y k j‖ ≤ x * y := fun k => by
    rw [norm_mul]
    exact mul_le_mul (hX i k) (hY k j) (norm_nonneg _) ((norm_nonneg _).trans (hX i k))
  calc _ ≤ ‖X i 0 * Y 0 j‖ + ‖X i 1 * Y 1 j‖ := norm_add_le _ _
    _ ≤ 2 * x * y := by linarith [h 0, h 1]

/-- The entries of an inverse in `SL(2, ℂ)` obey the bounds of the entries of the matrix. -/
theorem norm_inv_apply_le {A : SL(2, ℂ)} {x : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ x) (i j : Fin 2) :
    ‖A⁻¹ i j‖ ≤ x := by
  obtain ⟨h00, h01, h10, h11⟩ := inv_apply_two A
  fin_cases i <;> fin_cases j <;>
    simp [h00, h01, h10, h11, hA 0 0, hA 0 1, hA 1 0, hA 1 1]

/-- If `A` and `B` have bounded entries and nearly commute, their commutator is close to the
identity. -/
theorem norm_entry_commutator_sub_one_le {A B : SL(2, ℂ)} {x y z : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ x)
    (hB : ∀ i j, ‖B i j‖ ≤ y) (h : ∀ i j, ‖(A.val * B.val - B.val * A.val) i j‖ ≤ z)
    (i j : Fin 2) :
    ‖((A * B * A⁻¹ * B⁻¹ : SL(2, ℂ)).val - 1) i j‖ ≤ 4 * x * y * z := by
  have h1 : (B * A * (A⁻¹ * B⁻¹) : SL(2, ℂ)).val = 1 := by
    rw [show B * A * (A⁻¹ * B⁻¹) = (1 : SL(2, ℂ)) by group, SpecialLinearGroup.coe_one]
  have e : (A * B * A⁻¹ * B⁻¹ : SL(2, ℂ)).val - 1 =
      (A.val * B.val - B.val * A.val) * (A⁻¹).val * (B⁻¹).val := by
    rw [← h1]
    simp only [SpecialLinearGroup.coe_mul]
    noncomm_ring
  rw [e]
  refine (norm_mul_apply_le (norm_mul_apply_le h (norm_inv_apply_le hA)) (norm_inv_apply_le hB)
    i j).trans (le_of_eq ?_)
  ring

/-- A point of the axis is moved by `g` as the base point is moved by a diagonal conjugate, so
the entries of `g` are bounded by the exponential of the displacement, with weights. -/
theorem norm_entries_le_of_dist_axisPoint {g : SL(2, ℂ)} {r ε : ℝ}
    (h : dist (Geodesic.axisPoint r) (g • Geodesic.axisPoint r) ≤ ε) :
    ‖g 0 0‖ ≤ 2 * Real.exp ε ∧ ‖g 0 1‖ ≤ 2 * Real.exp ε * Real.exp r ∧
      ‖g 1 0‖ ≤ 2 * Real.exp ε * Real.exp (-r) ∧ ‖g 1 1‖ ≤ 2 * Real.exp ε := by
  set D : SL(2, ℂ) := affineMatrix (r : ℂ) 0 with hD
  have hDp : D • basePoint = Geodesic.axisPoint r := by
    refine UpperHalfSpace.ext ?_ ?_
    · simp [hD, affineMatrix_smul_z, basePoint_z, Geodesic.axisPoint]
    · simp [hD, affineMatrix_smul_t, basePoint_t, Geodesic.axisPoint]
  set M : SL(2, ℂ) := D⁻¹ * g * D with hM
  have hε : 0 ≤ ε := dist_nonneg.trans h
  have hd : dist basePoint (M • basePoint) ≤ ε := by
    rw [← dist_smul D, hM, mul_smul, mul_smul, smul_inv_smul, hDp]
    exact h
  have hsum := UpperHalfSpace.normSq_entries_eq M
  have hcosh : 2 * Real.cosh (dist basePoint (M • basePoint)) ≤ (2 * Real.exp ε) ^ 2 := by
    have h1 : Real.cosh (dist basePoint (M • basePoint)) ≤ Real.cosh ε :=
      Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hε])
    have h2 : Real.cosh ε ≤ Real.exp ε := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.2 (show -ε ≤ ε by linarith)]
    nlinarith [Real.one_le_exp hε]
  simp only [Complex.normSq_eq_norm_sq] at hsum
  have hbd : ∀ i j, ‖M i j‖ ≤ 2 * Real.exp ε := fun i j => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
      nlinarith [sq_nonneg ‖M 0 0‖, sq_nonneg ‖M 0 1‖, sq_nonneg ‖M 1 0‖, sq_nonneg ‖M 1 1‖]
  obtain ⟨d00, d01, d10, d11⟩ := affineMatrix_apply (r : ℂ) 0
  obtain ⟨i00, i01, i10, i11⟩ := inv_apply_two D
  rw [← hD] at d00 d01 d10 d11
  have e : ∀ i j, M i j =
      (D⁻¹ i 0 * g 0 0 + D⁻¹ i 1 * g 1 0) * D 0 j +
        (D⁻¹ i 0 * g 0 1 + D⁻¹ i 1 * g 1 1) * D 1 j := fun i j => by
    rw [hM, mul_apply_two, mul_apply_two, mul_apply_two]
  have hne : ∀ u : ℂ, Complex.exp u * Complex.exp (-u) = 1 := fun u => by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have n00 : M 0 0 = g 0 0 := by
    rw [e, i00, i01, d00, d01, d10, d11]
    linear_combination g 0 0 * hne ((r : ℂ) / 2)
  have n11 : M 1 1 = g 1 1 := by
    rw [e, i10, i11, d00, d01, d10, d11]
    linear_combination g 1 1 * hne ((r : ℂ) / 2)
  have n01 : ‖M 0 1‖ = ‖g 0 1‖ * Real.exp (-r) := by
    rw [e, i00, i01, d01, d11]
    simp only [zero_mul, neg_zero, mul_zero, zero_add, add_zero]
    rw [norm_mul, norm_mul, Complex.norm_exp, mul_comm (Real.exp _) ‖g 0 1‖, mul_assoc,
      ← Real.exp_add]
    congr 2
    simp
    ring
  have n10 : ‖M 1 0‖ = ‖g 1 0‖ * Real.exp r := by
    rw [e, i10, i11, d00, d10]
    simp only [zero_mul, neg_zero, mul_zero, zero_add, add_zero]
    rw [norm_mul, norm_mul, Complex.norm_exp, mul_comm (Real.exp _) ‖g 1 0‖, mul_assoc,
      ← Real.exp_add]
    norm_num
  refine ⟨n00 ▸ hbd 0 0, ?_, ?_, n11 ▸ hbd 1 1⟩
  · have := hbd 0 1
    rw [n01, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos r)] at this
    exact this
  · have := hbd 1 0
    rw [n10, ← le_div_iff₀ (Real.exp_pos r)] at this
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact this

/-- Two points lie symmetrically about the base point on the image of the vertical axis. -/
theorem exists_smul_axisPoint_eq (a b : UpperHalfSpace) :
    ∃ (P : SL(2, ℂ)) (β : ℝ), |β| = dist a b / 2 ∧ P • Geodesic.axisPoint β = a ∧
      P • Geodesic.axisPoint (-β) = b := by
  obtain ⟨g, ⟨a', ha', hga⟩, ⟨b', hb', hgb⟩⟩ := Geodesic.exists_image_axis_mem_mem a b
  obtain ⟨s, rfl⟩ : ∃ s, Geodesic.axisPoint s = a' :=
    Set.mem_range.1 (Geodesic.range_axisPoint ▸ ha')
  obtain ⟨t, rfl⟩ : ∃ t, Geodesic.axisPoint t = b' :=
    Set.mem_range.1 (Geodesic.range_axisPoint ▸ hb')
  simp only at hga hgb
  have hshift : ∀ u r : ℝ,
      affineMatrix (u : ℂ) 0 • Geodesic.axisPoint r = Geodesic.axisPoint (r + u) := fun u r => by
    refine UpperHalfSpace.ext ?_ ?_
    · simp [affineMatrix_smul_z, Geodesic.axisPoint]
    · simp [affineMatrix_smul_t, Geodesic.axisPoint, Real.exp_add, mul_comm]
  refine ⟨g * affineMatrix (((s + t) / 2 : ℝ) : ℂ) 0, (s - t) / 2, ?_, ?_, ?_⟩
  · rw [← hga, ← hgb, dist_smul, Geodesic.dist_axisPoint, abs_div, abs_two]
  · rw [mul_smul, hshift, show (s - t) / 2 + (s + t) / 2 = s by ring, hga]
  · rw [mul_smul, hshift, show -((s - t) / 2) + (s + t) / 2 = t by ring, hgb]

/-- In the frame of the middle of a segment, an element that moves both end points by at most `ε`
is nearly diagonal. -/
theorem norm_entries_le_of_dist_axisPoint_pair {g : SL(2, ℂ)} {β ε : ℝ}
    (h1 : dist (Geodesic.axisPoint β) (g • Geodesic.axisPoint β) ≤ ε)
    (h2 : dist (Geodesic.axisPoint (-β)) (g • Geodesic.axisPoint (-β)) ≤ ε) :
    (∀ i j, ‖g i j‖ ≤ 2 * Real.exp ε) ∧
      ‖g 0 1‖ ≤ 2 * Real.exp ε * Real.exp (-|β|) ∧ ‖g 1 0‖ ≤ 2 * Real.exp ε * Real.exp (-|β|) := by
  obtain ⟨p00, p01, p10, p11⟩ := norm_entries_le_of_dist_axisPoint h1
  obtain ⟨-, q01, q10, -⟩ := norm_entries_le_of_dist_axisPoint h2
  rw [neg_neg] at q10
  have key : ‖g 0 1‖ ≤ 2 * Real.exp ε * Real.exp (-|β|) ∧
      ‖g 1 0‖ ≤ 2 * Real.exp ε * Real.exp (-|β|) := by
    rcases abs_choice β with hc | hc <;> rw [hc]
    · exact ⟨q01, p10⟩
    · rw [neg_neg]
      exact ⟨p01, q10⟩
  have hle : 2 * Real.exp ε * Real.exp (-|β|) ≤ 2 * Real.exp ε :=
    mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg β)))
  refine ⟨fun i j => ?_, key⟩
  fin_cases i <;> fin_cases j
  exacts [p00, key.1.trans hle, key.2.trans hle, p11]

/-- Two nearly diagonal matrices nearly commute. -/
theorem norm_sub_swap_le {A B : SL(2, ℂ)} {x w : ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ x) (hB : ∀ i j, ‖B i j‖ ≤ x) (a01 : ‖A 0 1‖ ≤ w) (a10 : ‖A 1 0‖ ≤ w)
    (b01 : ‖B 0 1‖ ≤ w) (b10 : ‖B 1 0‖ ≤ w) (i j : Fin 2) :
    ‖(A.val * B.val - B.val * A.val) i j‖ ≤ 4 * (w * x) := by
  have small : ∀ {u v : ℂ}, ‖u‖ ≤ w → ‖v‖ ≤ x → ‖u * v‖ ≤ w * x := fun {u v} hu hv => by
    rw [norm_mul]
    exact mul_le_mul hu hv (norm_nonneg v) ((norm_nonneg u).trans hu)
  have four : ∀ {p q r s : ℂ}, ‖p‖ ≤ w * x → ‖q‖ ≤ w * x → ‖r‖ ≤ w * x → ‖s‖ ≤ w * x →
      ‖p + q - r - s‖ ≤ 4 * (w * x) := fun {p q r s} hp hq hr hs => by
    linarith [norm_sub_le (p + q - r) s, norm_sub_le (p + q) r, norm_add_le p q]
  have z : ‖(0 : ℂ)‖ ≤ w * x := by
    rw [norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans a01) ((norm_nonneg _).trans (hA 0 0))
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one]
  · rw [show A 0 0 * B 0 0 + A 0 1 * B 1 0 - (B 0 0 * A 0 0 + B 0 1 * A 1 0) =
      A 0 1 * B 1 0 + 0 - B 0 1 * A 1 0 - 0 by ring]
    exact four (small a01 (hB 1 0)) z (small b01 (hA 1 0)) z
  · rw [show A 0 0 * B 0 1 + A 0 1 * B 1 1 - (B 0 0 * A 0 1 + B 0 1 * A 1 1) =
      B 0 1 * A 0 0 + A 0 1 * B 1 1 - A 0 1 * B 0 0 - B 0 1 * A 1 1 by ring]
    exact four (small b01 (hA 0 0)) (small a01 (hB 1 1)) (small a01 (hB 0 0))
      (small b01 (hA 1 1))
  · rw [show A 1 0 * B 0 0 + A 1 1 * B 1 0 - (B 1 0 * A 0 0 + B 1 1 * A 1 0) =
      A 1 0 * B 0 0 + B 1 0 * A 1 1 - B 1 0 * A 0 0 - A 1 0 * B 1 1 by ring]
    exact four (small a10 (hB 0 0)) (small b10 (hA 1 1)) (small b10 (hA 0 0))
      (small a10 (hB 1 1))
  · rw [show A 1 0 * B 0 1 + A 1 1 * B 1 1 - (B 1 0 * A 0 1 + B 1 1 * A 1 1) =
      A 1 0 * B 0 1 + 0 - B 1 0 * A 0 1 - 0 by ring]
    exact four (small a10 (hB 0 1)) z (small b10 (hA 0 1)) z

/-- In a discrete torsion-free group, an element whose distance from the identity is tiny compared
with the size of another one commutes with it. -/
theorem commute_of_norm_sub_one_le {H : Subgroup SL(2, ℂ)} [DiscreteTopology H]
    (htf : ∀ g ∈ H, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1 ∨ g = -1) {K C : SL(2, ℂ)} (hK : K ∈ H)
    (hC : C ∈ H) {x n : ℝ} (hx : 1 ≤ x) (hKn : ∀ i j, ‖(K.val - 1) i j‖ ≤ n)
    (hCb : ∀ i j, ‖C i j‖ ≤ x) (hsmall : 76 * x ^ 2 * n < 1) : Commute K C := by
  refine commute_of_jorgensen_lt htf hK hC ?_
  have h0 : 0 ≤ n := (norm_nonneg _).trans (hKn 0 0)
  have hn : n ≤ x ^ 2 * n := le_mul_of_one_le_left h0 (one_le_pow₀ hx)
  have hKb : ∀ i j, ‖K i j‖ ≤ 2 := fun i j => by
    have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ 1 := by
      fin_cases i <;> fin_cases j <;> simp
    calc ‖K i j‖ = ‖(K.val - 1) i j + (1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ := by simp
      _ ≤ _ := (norm_add_le _ _).trans (by linarith [hKn i j])
  have hsub : ∀ i j, ‖(K.val * C.val - C.val * K.val) i j‖ ≤ 4 * x * n := fun i j => by
    rw [show K.val * C.val - C.val * K.val = (K.val - 1) * C.val - C.val * (K.val - 1) by
      noncomm_ring, Matrix.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_mul_apply_le hKn hCb i j, norm_mul_apply_le hCb hKn i j]
  have hc := norm_entry_commutator_sub_one_le hKb hCb hsub
  have t1 : ‖(K * C * K⁻¹ * C⁻¹ : SL(2, ℂ)).val.trace - 2‖ ≤ 64 * x ^ 2 * n := by
    have a0 := hc 0 0
    have a1 := hc 1 1
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at a0 a1
    rw [Matrix.trace_fin_two]
    generalize (K * C * K⁻¹ * C⁻¹ : SL(2, ℂ)).val 0 0 = u at a0 ⊢
    generalize (K * C * K⁻¹ * C⁻¹ : SL(2, ℂ)).val 1 1 = v at a1 ⊢
    rw [show u + v - 2 = (u - 1) + (v - 1) by ring]
    linarith [norm_add_le (u - 1) (v - 1)]
  have t2 : ‖K.val.trace - 2‖ ≤ 2 * n := by
    have a0 := hKn 0 0
    have a1 := hKn 1 1
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at a0 a1
    rw [Matrix.trace_fin_two, show K 0 0 + K 1 1 - 2 = (K 0 0 - 1) + (K 1 1 - 1) by ring]
    linarith [norm_add_le (K 0 0 - 1) (K 1 1 - 1)]
  have t3 : ‖K.val.trace ^ 2 - 4‖ ≤ 12 * n := by
    rw [show K.val.trace ^ 2 - 4 = (K.val.trace - 2) * ((K.val.trace - 2) + 4) by ring, norm_mul]
    have h4 : ‖(K.val.trace - 2) + 4‖ ≤ 6 := by
      refine (norm_add_le _ _).trans ?_
      norm_num
      linarith
    linarith [mul_le_mul t2 h4 (norm_nonneg _) (by linarith : (0 : ℝ) ≤ 2 * n)]
  linarith

/-- Two elements of a discrete torsion-free subgroup of `SL(2, ℂ)` that move both end points of a
segment by at most `ε` commute, once the segment is longer than `12 ε + 24`. -/
theorem commute_of_dist_smul_le {H : Subgroup SL(2, ℂ)} [DiscreteTopology H]
    (htf : ∀ g ∈ H, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1) {g h : SL(2, ℂ)} (hg : g ∈ H)
    (hh : h ∈ H) {a b : UpperHalfSpace} {ε : ℝ} (hga : dist a (g • a) ≤ ε)
    (hgb : dist b (g • b) ≤ ε) (hha : dist a (h • a) ≤ ε) (hhb : dist b (h • b) ≤ ε)
    (hlong : 12 * ε + 24 ≤ dist a b) : Commute g h := by
  obtain ⟨P, β, hβ, rfl, rfl⟩ := exists_smul_axisPoint_eq a b
  refine commute_of_conj (P := P⁻¹) ?_
  have := discreteTopology_map_conj H P⁻¹
  have htf' := torsionFree_map_conj (fun g hg k hk h => .inl (htf g hg k hk h)) P⁻¹
  have hε : 0 ≤ ε := dist_nonneg.trans hga
  have move : ∀ {f : SL(2, ℂ)} (r : ℝ),
      dist (P • Geodesic.axisPoint r) (f • P • Geodesic.axisPoint r) ≤ ε →
      dist (Geodesic.axisPoint r) (MulAut.conj P⁻¹ f • Geodesic.axisPoint r) ≤ ε :=
    fun {f} r hf => by
      rw [← dist_smul P, MulAut.conj_apply, inv_inv, mul_smul, mul_smul, smul_inv_smul]
      exact hf
  obtain ⟨gb, g01, g10⟩ := norm_entries_le_of_dist_axisPoint_pair (move β hga) (move (-β) hgb)
  obtain ⟨kb, k01, k10⟩ := norm_entries_le_of_dist_axisPoint_pair (move β hha) (move (-β) hhb)
  have hgH : MulAut.conj P⁻¹ g ∈ H.map (MulAut.conj P⁻¹).toMonoidHom := ⟨g, hg, rfl⟩
  have hkH : MulAut.conj P⁻¹ h ∈ H.map (MulAut.conj P⁻¹).toMonoidHom := ⟨h, hh, rfl⟩
  generalize MulAut.conj P⁻¹ g = A at gb g01 g10 hgH ⊢
  generalize MulAut.conj P⁻¹ h = B at kb k01 k10 hkH ⊢
  have hKn := norm_entry_commutator_sub_one_le gb kb (norm_sub_swap_le gb kb g01 g10 k01 k10)
  have hx : 1 ≤ 2 * Real.exp ε := by linarith [Real.one_le_exp hε]
  have hsmall : 76 * (2 * Real.exp ε) ^ 2 * (4 * (2 * Real.exp ε) * (2 * Real.exp ε) *
      (4 * (2 * Real.exp ε * Real.exp (-|β|) * (2 * Real.exp ε)))) < 1 := by
    have h12 : (77824 : ℝ) < Real.exp 12 := by
      rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact lt_of_lt_of_le (by norm_num : (77824 : ℝ) < (2.7 : ℝ) ^ 12)
        (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 12)
    have h1 : Real.exp ε ^ 6 * Real.exp (-|β|) ≤ Real.exp (-12) := by
      rw [hβ, ← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by push_cast; linarith)
    have h2 : Real.exp 12 * Real.exp (-12) = 1 := by rw [← Real.exp_add]; norm_num
    calc _ = 77824 * (Real.exp ε ^ 6 * Real.exp (-|β|)) := by ring
      _ ≤ 77824 * Real.exp (-12) := by linarith
      _ < 1 := h2 ▸ mul_lt_mul_of_pos_right h12 (Real.exp_pos _)
  have hKH := mul_mem (mul_mem (mul_mem hgH hkH) (inv_mem hgH)) (inv_mem hkH)
  by_cases hK1 : A * B * A⁻¹ * B⁻¹ = 1
  · exact commutatorElement_eq_one_iff_commute.1 hK1
  · have hK2 : A * B * A⁻¹ * B⁻¹ ≠ -1 := fun h2 => by
      obtain ⟨k, hk, hkK⟩ := hKH
      have := htf k hk 2 two_pos ((MulAut.conj P⁻¹).injective (by
        rw [map_pow, show MulAut.conj P⁻¹ k = -1 from hkK.trans h2, map_one, neg_one_sq]))
      rw [this] at hkK
      exact hK1 (hkK.symm.trans (map_one (MulAut.conj P⁻¹)))
    exact commute_of_commute_of_ne hK1 hK2
      (commute_of_norm_sub_one_le htf' hKH hgH hx hKn gb hsmall)
      (commute_of_norm_sub_one_le htf' hKH hkH hx hKn kb hsmall)

/-- **Small action**: in a rescaled limit of discrete faithful representations of a torsion-free
group, two elements that fix two distinct points commute. -/
theorem commute_of_fixed_pair {G : Type*} [Group G]
    (htf : ∀ g : G, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1) (ρ : ℕ → G →* SL(2, ℂ))
    (hinj : ∀ n, Function.Injective (ρ n)) (hdisc : ∀ n, DiscreteTopology (ρ n).range)
    {U : Ultrafilter ℕ} {o : ℕ → UpperHalfSpace} {lam : ℕ → ℝ} {hlam : ∀ n, 0 < lam n}
    (hU : Tendsto lam U atTop)
    (hρ : ∀ g, ∃ C, ∀ n, dist (o n) (moebius.comp (ρ n) g (o n)) ≤ C * lam n)
    {g h : G} {p q : RescaledLimit.Space U o lam hlam} (hpq : p ≠ q)
    (hgp : RescaledLimit.action (fun n => moebius.comp (ρ n)) hρ g p = p)
    (hgq : RescaledLimit.action (fun n => moebius.comp (ρ n)) hρ g q = q)
    (hhp : RescaledLimit.action (fun n => moebius.comp (ρ n)) hρ h p = p)
    (hhq : RescaledLimit.action (fun n => moebius.comp (ρ n)) hρ h q = q) : Commute g h := by
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
  have hmove : ∀ (f : G) (z : RescaledLimit.Pre U o lam hlam),
      RescaledLimit.action (fun n => moebius.comp (ρ n)) hρ f (SeparationQuotient.mk z) =
        SeparationQuotient.mk z →
      ∀ η > 0, ∀ᶠ n in (U : Filter ℕ), dist (z.1 n) (ρ n f • z.1 n) ≤ η * lam n := by
    intro f z hfix η hη
    rw [RescaledLimit.action_mk, SeparationQuotient.mk_eq_mk, Metric.inseparable_iff,
      dist_comm] at hfix
    have h1 := RescaledLimit.tendsto_dist_pre z
      (RescaledLimit.preMap (fun n => moebius.comp (ρ n) f) (hρ f) z)
    rw [hfix] at h1
    filter_upwards [h1.eventually (eventually_le_nhds hη)] with n hn
    exact (div_le_iff₀ (hlam n)).1 hn
  set L := dist x y with hL
  have hL0 : 0 < L := by
    rw [hL]
    refine lt_of_le_of_ne dist_nonneg fun h0 => hpq ?_
    exact SeparationQuotient.mk_eq_mk.2 (Metric.inseparable_iff.2 h0.symm)
  have hxy : ∀ᶠ n in (U : Filter ℕ), L / 2 * lam n ≤ dist (x.1 n) (y.1 n) := by
    filter_upwards [(RescaledLimit.tendsto_dist_pre x y).eventually
      (eventually_ge_nhds (show L / 2 < L by linarith))] with n hn
    exact (le_div_iff₀ (hlam n)).1 hn
  have hη : (0 : ℝ) < L / 48 := by positivity
  obtain ⟨n, h1, h2, h3, h4, h5, h6⟩ := ((hmove g x hgp _ hη).and <|
    (hmove g y hgq _ hη).and <| (hmove h x hhp _ hη).and <| (hmove h y hhq _ hη).and <|
    hxy.and (hU.eventually_ge_atTop (96 / L))).exists
  have := hdisc n
  have htf' : ∀ a ∈ (ρ n).range, ∀ k : ℕ, 0 < k → a ^ k = 1 → a = 1 := by
    rintro _ ⟨a, rfl⟩ k hk hak
    rw [htf a k hk (hinj n (by rw [map_pow, map_one, hak])), map_one]
  have hc := commute_of_dist_smul_le htf' ⟨g, rfl⟩ ⟨h, rfl⟩ h1 h2 h3 h4 (by
    have : 96 ≤ lam n * L := (div_le_iff₀ hL0).1 h6
    nlinarith)
  exact hinj n (by rw [map_mul, map_mul]; exact hc)

end Hyperbolic
