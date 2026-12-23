/-
The lift of the developing map of the model deformation of a cusp pins its complex lengths.
-/
import Canon.Lemmas.Analysis.ContinuousExpLift
import Canon.Lemmas.Hyperbolic.CuspDeformationPath

/-!
# Complex lengths of the model deformation of a cusp, read from a lift

For `w ≠ 0` the developing map `Hyperbolic.cuspDev w` of the model deformation of a cusp wraps a
horoball around the geodesic from `-1 / w` to `∞`, and the holonomy of the horizontal translation
by `c` is the isometry of complex length `w c` along this geodesic. The holonomy alone gives the
angle of rotation `im (w c)` only up to multiples of `2 π`. A continuous logarithm of the complex
coordinate of the developed point about the geodesic, on a neighbourhood of the end, removes this
ambiguity.

* `Hyperbolic.eq_or_eq_neg_of_continuousOn_log_cuspDev`: on a set between two horoballs that the
  translation by `a` maps into itself, if the translations by `a` and `b` add `L₁` and `L₂` to
  such a logarithm, in a frame in which their holonomies have complex lengths `L₁` and `L₂`
  along the vertical geodesic over `0`, then `(L₁, L₂)` is `(w a, w b)` or `(-w a, -w b)`.
* `Hyperbolic.diagonal_or_antidiagonal_of_forall_smul_eq`: two frames of the axis of a nontrivial
  isometry differ by a diagonal or an antidiagonal matrix.
* `Hyperbolic.exists_forall_segment_mem`: a set between two horoballs that a horizontal
  translation maps into itself contains horizontal segments.
* `Hyperbolic.eq_of_exp_eq_of_segment_subset`: a function with a constant exponential takes the
  same value at the two ends of a segment on which it is continuous.
-/

noncomputable section

namespace Hyperbolic

open Complex ComplexConjugate Matrix

/-- A horizontal segment of the upper half-space, as a continuous map of the unit interval. -/
theorem continuous_mk_add_mul (p : UpperHalfSpace) (c : ℂ) :
    Continuous fun s : unitInterval =>
      UpperHalfSpace.mk (p.z + ((s : ℝ) : ℂ) * c) p.t p.t_pos := by
  rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
  show Continuous fun s : unitInterval => ((p.z + ((s : ℝ) : ℂ) * c, p.t) : ℂ × ℝ)
  fun_prop

/-- A function with a constant exponential, continuous on a set that contains a horizontal
segment, takes the same value at the two ends of the segment. -/
theorem eq_of_exp_eq_of_segment_subset {N : Set UpperHalfSpace} {D : UpperHalfSpace → ℂ}
    (hD : ContinuousOn D N) {κ : ℂ} (hκ : ∀ p ∈ N, Complex.exp (D p) = κ) (p : UpperHalfSpace)
    (c : ℂ) (hseg : ∀ s : unitInterval,
      UpperHalfSpace.mk (p.z + ((s : ℝ) : ℂ) * c) p.t p.t_pos ∈ N) :
    D (UpperHalfSpace.mk (p.z + c) p.t p.t_pos) = D p := by
  have hf : Continuous fun s : unitInterval =>
      D (UpperHalfSpace.mk (p.z + ((s : ℝ) : ℂ) * c) p.t p.t_pos) :=
    hD.comp_continuous (continuous_mk_add_mul p c) hseg
  have h := Complex.eq_of_forall_exp_eq_exp hf
    (continuous_const (y := D (UpperHalfSpace.mk (p.z + (((0 : unitInterval) : ℝ) : ℂ) * c) p.t
      p.t_pos)))
    (fun s => by rw [hκ _ (hseg s), hκ _ (hseg 0)]) (x₀ := 0) rfl
  have h1 := congrFun h 1
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero, Complex.ofReal_one, Complex.ofReal_zero,
    one_mul, zero_mul, add_zero] at h1
  exact h1

/-- A matrix that conjugates a nontrivial isometry with the vertical geodesic over `0` as axis
to an isometry with the same axis, up to their action on the upper half-space, is diagonal or
antidiagonal: it maps this geodesic onto itself. -/
theorem diagonal_or_antidiagonal_of_forall_smul_eq (K : SpecialLinearGroup (Fin 2) ℂ) {u L : ℂ}
    (hL : Complex.exp L ≠ 1)
    (h : ∀ p : UpperHalfSpace, (affineMatrix u 0 * K) • p = (K * affineMatrix L 0) • p) :
    (K 0 1 = 0 ∧ K 1 0 = 0) ∨ (K 0 0 = 0 ∧ K 1 1 = 0) := by
  have hdet := HalfSpaceAux.det_entries K
  have hff : Complex.exp (L / 2) * Complex.exp (-(L / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hee : Complex.exp (u / 2) * Complex.exp (-(u / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hne : Complex.exp (L / 2) ≠ Complex.exp (-(L / 2)) := by
    intro h0
    apply hL
    have : Complex.exp L = Complex.exp (L / 2) * Complex.exp (L / 2) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [this]
    nth_rewrite 2 [h0]
    exact hff
  -- the four entry equations, with a sign `σ`
  have main : ∀ σ : ℂ, σ * σ = 1 →
      Complex.exp (u / 2) * K 0 0 = σ * (K 0 0 * Complex.exp (L / 2)) →
      Complex.exp (u / 2) * K 0 1 = σ * (K 0 1 * Complex.exp (-(L / 2))) →
      Complex.exp (-(u / 2)) * K 1 0 = σ * (K 1 0 * Complex.exp (L / 2)) →
      Complex.exp (-(u / 2)) * K 1 1 = σ * (K 1 1 * Complex.exp (-(L / 2))) →
      (K 0 1 = 0 ∧ K 1 0 = 0) ∨ (K 0 0 = 0 ∧ K 1 1 = 0) := by
    intro σ hσ e00 e01 e10 e11
    have hσ0 : σ ≠ 0 := by
      rintro rfl
      simp at hσ
    by_cases h00 : K 0 0 = 0
    · right
      refine ⟨h00, ?_⟩
      have h01 : K 0 1 ≠ 0 := by
        intro h0
        rw [h00, h0, zero_mul, zero_mul, sub_zero] at hdet
        exact zero_ne_one hdet
      have he : Complex.exp (u / 2) = σ * Complex.exp (-(L / 2)) :=
        mul_right_cancel₀ h01 (by rw [e01]; ring)
      have he' : Complex.exp (-(u / 2)) = σ * Complex.exp (L / 2) := by
        have : Complex.exp (u / 2) * Complex.exp (-(u / 2)) =
            Complex.exp (u / 2) * (σ * Complex.exp (L / 2)) := by
          rw [hee, he]
          have e2 : σ * Complex.exp (-(L / 2)) * (σ * Complex.exp (L / 2)) =
              σ * σ * (Complex.exp (L / 2) * Complex.exp (-(L / 2))) := by ring
          rw [e2, hσ, hff, one_mul]
        exact mul_left_cancel₀ (Complex.exp_ne_zero _) this
      have : K 1 1 * (σ * (Complex.exp (L / 2) - Complex.exp (-(L / 2)))) = 0 := by
        rw [he'] at e11
        linear_combination e11
      rcases mul_eq_zero.1 this with h0 | h0
      · exact h0
      · exact absurd (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hσ0)) hne
    · left
      have he : Complex.exp (u / 2) = σ * Complex.exp (L / 2) :=
        mul_right_cancel₀ h00 (by rw [e00]; ring)
      have he' : Complex.exp (-(u / 2)) = σ * Complex.exp (-(L / 2)) := by
        have : Complex.exp (u / 2) * Complex.exp (-(u / 2)) =
            Complex.exp (u / 2) * (σ * Complex.exp (-(L / 2))) := by
          rw [hee, he]
          have e2 : σ * Complex.exp (L / 2) * (σ * Complex.exp (-(L / 2))) =
              σ * σ * (Complex.exp (L / 2) * Complex.exp (-(L / 2))) := by ring
          rw [e2, hσ, hff, one_mul]
        exact mul_left_cancel₀ (Complex.exp_ne_zero _) this
      constructor
      · have : K 0 1 * (σ * (Complex.exp (L / 2) - Complex.exp (-(L / 2)))) = 0 := by
          rw [he] at e01
          linear_combination e01
        rcases mul_eq_zero.1 this with h0 | h0
        · exact h0
        · exact absurd (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hσ0)) hne
      · have : K 1 0 * (σ * (Complex.exp (-(L / 2)) - Complex.exp (L / 2))) = 0 := by
          rw [he'] at e10
          linear_combination e10
        rcases mul_eq_zero.1 this with h0 | h0
        · exact h0
        · exact absurd (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hσ0)).symm hne
  have key := eq_or_eq_neg_of_forall_smul_eq _ _ h
  rw [affineMatrix_mul_coe, mul_affineMatrix_coe] at key
  rcases key with k | k
  · have e00 := congrFun (congrFun k 0) 0
    have e01 := congrFun (congrFun k 0) 1
    have e10 := congrFun (congrFun k 1) 0
    have e11 := congrFun (congrFun k 1) 1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero, mul_zero, zero_add] at e00 e01 e10 e11
    exact main 1 (one_mul 1) (by rw [one_mul]; exact e00) (by rw [one_mul]; exact e01)
      (by rw [one_mul]; exact e10) (by rw [one_mul]; exact e11)
  · have e00 := congrFun (congrFun k 0) 0
    have e01 := congrFun (congrFun k 0) 1
    have e10 := congrFun (congrFun k 1) 0
    have e11 := congrFun (congrFun k 1) 1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.neg_apply, zero_mul, add_zero, mul_zero, zero_add]
      at e00 e01 e10 e11
    exact main (-1) (by ring) (by rw [e00]; ring) (by rw [e01]; ring) (by rw [e10]; ring)
      (by rw [e11]; ring)

/-- A diagonal matrix multiplies the complex coordinate by a constant. -/
theorem smul_z_of_diagonal (M : SpecialLinearGroup (Fin 2) ℂ) (h01 : M 0 1 = 0)
    (h10 : M 1 0 = 0) (x : UpperHalfSpace) : (M • x).z = M 0 0 / M 1 1 * x.z := by
  have hdet := HalfSpaceAux.det_entries M
  have h11 : M 1 1 ≠ 0 := by
    intro h0
    rw [h0, h01, mul_zero, zero_mul, sub_zero] at hdet
    exact zero_ne_one hdet
  have h11' : conj (M 1 1) ≠ 0 := (map_ne_zero _).2 h11
  rw [smul_z_eq, h01, h10, zero_mul, zero_add, map_zero, mul_zero, zero_mul, add_zero, add_zero,
    normSq_zero, zero_mul, add_zero, normSq_eq_conj_mul_self]
  field_simp

/-- An antidiagonal matrix acts on the complex coordinate as the inversion in the vertical
geodesic over `0`, up to a constant factor. -/
theorem smul_z_of_antidiagonal (M : SpecialLinearGroup (Fin 2) ℂ) (h00 : M 0 0 = 0)
    (h11 : M 1 1 = 0) (x : UpperHalfSpace) :
    (M • x).z = M 0 1 / M 1 0 * (conj x.z / ((normSq x.z + x.t ^ 2 : ℝ) : ℂ)) := by
  have hdet := HalfSpaceAux.det_entries M
  have h10 : M 1 0 ≠ 0 := by
    intro h0
    rw [h0, h00, mul_zero, zero_mul, sub_zero] at hdet
    exact zero_ne_one hdet
  have h10' : conj (M 1 0) ≠ 0 := (map_ne_zero _).2 h10
  have hpos : (0 : ℝ) < normSq x.z + x.t ^ 2 := by
    have := normSq_nonneg x.z
    have := x.t_pos
    positivity
  have hpos' : ((normSq x.z + x.t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
  rw [smul_z_eq, h00, h11, zero_mul, zero_add, add_zero, zero_mul, zero_mul, add_zero]
  have e : ((normSq (M 1 0 * x.z) + normSq (M 1 0) * x.t ^ 2 : ℝ) : ℂ) =
      conj (M 1 0) * M 1 0 * ((normSq x.z + x.t ^ 2 : ℝ) : ℂ) := by
    rw [normSq_mul, ← mul_add, Complex.ofReal_mul, normSq_eq_conj_mul_self]
  rw [e, map_mul]
  field_simp

/-- A matrix that does not fix the point `∞` sends high points to low points. -/
theorem smul_t_le_one_div_mul_of_lower_left_ne_zero (g : SpecialLinearGroup (Fin 2) ℂ)
    (hc : g 1 0 ≠ 0) (p : UpperHalfSpace) : (g • p).t ≤ 1 / (normSq (g 1 0) * p.t) := by
  have hc' : 0 < normSq (g 1 0) := normSq_pos.2 hc
  have ht := p.t_pos
  have h0 := normSq_nonneg (g 1 0 * p.z + g 1 1)
  rw [smul_t_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg h0 (mul_pos hc' ht).le]

/-- A matrix that does not fix the point `∞` sends the points of height at least one into a
bounded set of complex coordinates. -/
theorem norm_smul_z_sub_mul_le_of_lower_left_ne_zero (g : SpecialLinearGroup (Fin 2) ℂ)
    (hc : g 1 0 ≠ 0) (p : UpperHalfSpace) (hp : 1 ≤ p.t) :
    ‖(g • p).z - g 0 0 / g 1 0‖ * normSq (g 1 0) ≤ 1 := by
  have hdet := HalfSpaceAux.det_entries g
  have hc' : 0 < normSq (g 1 0) := normSq_pos.2 hc
  have hcn : 0 < ‖g 1 0‖ := norm_pos_iff.2 hc
  set D : ℝ := normSq (g 1 0 * p.z + g 1 1) + normSq (g 1 0) * p.t ^ 2 with hD
  have hDpos : 0 < D := by
    have := normSq_nonneg (g 1 0 * p.z + g 1 1)
    have := p.t_pos
    positivity
  have hD' : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hDpos.ne'
  have key : (g • p).z - g 0 0 / g 1 0 = -(conj (g 1 0 * p.z + g 1 1) / (g 1 0 * (D : ℂ))) := by
    have e1 : (D : ℂ) = (g 1 0 * p.z + g 1 1) * conj (g 1 0 * p.z + g 1 1) +
        g 1 0 * conj (g 1 0) * (p.t : ℂ) ^ 2 := by
      rw [hD]
      push_cast
      rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
      ring
    rw [smul_z_eq, ← hD]
    obtain ⟨W, hW⟩ : ∃ W, W = conj (g 1 0 * p.z + g 1 1) := ⟨_, rfl⟩
    obtain ⟨C, hC⟩ : ∃ C, C = conj (g 1 0) := ⟨_, rfl⟩
    rw [← hW, ← hC] at e1 ⊢
    rw [sub_eq_iff_eq_add, div_eq_iff hD']
    field_simp
    rw [e1]
    linear_combination (-W) * hdet
  rw [key, norm_neg, norm_div, norm_mul, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg hDpos.le, normSq_eq_norm_sq]
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  have h1 : normSq (g 1 0 * p.z + g 1 1) = ‖g 1 0 * p.z + g 1 1‖ ^ 2 := normSq_eq_norm_sq _
  have h2 : normSq (g 1 0) = ‖g 1 0‖ ^ 2 := normSq_eq_norm_sq _
  have h3 : D = ‖g 1 0 * p.z + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * p.t ^ 2 := by rw [hD, h1, h2]
  rw [h3]
  have hn := norm_nonneg (g 1 0 * p.z + g 1 1)
  have hsq : 0 ≤ (‖g 1 0 * p.z + g 1 1‖ - ‖g 1 0‖ * p.t) ^ 2 := sq_nonneg _
  have ht1 : ‖g 1 0‖ ≤ ‖g 1 0‖ * p.t := le_mul_of_one_le_right hcn.le hp
  nlinarith [mul_nonneg hn hcn.le, mul_nonneg (mul_nonneg hn hcn.le) (sub_nonneg.2 ht1)]

/-- A set between two horoballs that a nontrivial horizontal translation maps into itself
contains a point together with every horizontal segment from it: the horoballs are centred at
the point `∞`. -/
theorem exists_forall_segment_mem {g₁ g₂ : SpecialLinearGroup (Fin 2) ℂ} {N : Set UpperHalfSpace}
    (h1 : horoball g₂ ⊆ N) (h2 : N ⊆ horoball g₁) {a : ℂ} (ha : a ≠ 0)
    (hNa : ∀ p ∈ N, UpperHalfSpace.mk (p.z + a) p.t p.t_pos ∈ N) :
    ∃ p ∈ N, ∀ (c : ℂ) (s : unitInterval),
      UpperHalfSpace.mk (p.z + ((s : ℝ) : ℂ) * c) p.t p.t_pos ∈ N := by
  have hmem : ∀ q : UpperHalfSpace, 1 < q.t → g₂ • q ∈ N := fun q hq => h1 ⟨q, hq, rfl⟩
  -- the inner horoball is centred at `∞`
  have hc2 : g₂ 1 0 = 0 := by
    by_contra hc2
    have hc2' : 0 < normSq (g₂ 1 0) := normSq_pos.2 hc2
    by_cases hc1 : g₁ 1 0 = 0
    · -- the outer horoball is bounded below in height, the inner one is not
      have hdet := HalfSpaceAux.det_entries g₁
      have h11 : g₁ 1 1 ≠ 0 := by
        intro h0
        rw [h0, hc1, mul_zero, mul_zero, sub_zero] at hdet
        exact zero_ne_one hdet
      have h11' : 0 < normSq (g₁ 1 1) := normSq_pos.2 h11
      set T : ℝ := 1 + normSq (g₁ 1 1) / normSq (g₂ 1 0) with hT
      have hT1 : 1 < T := by
        have : 0 < normSq (g₁ 1 1) / normSq (g₂ 1 0) := div_pos h11' hc2'
        linarith
      have hq := hmem (UpperHalfSpace.mk 0 T (by linarith)) hT1
      obtain ⟨x, hx, hxq⟩ := h2 hq
      have e1 := smul_t_le_one_div_mul_of_lower_left_ne_zero g₂ hc2
        (UpperHalfSpace.mk 0 T (by linarith))
      have e2 := Geodesic.smul_t_of_lower_left_eq_zero g₁ hc1 x
      have hx' : (1 : ℝ) < x.t := hx
      have hxq' : (g₁ • x).t = (g₂ • UpperHalfSpace.mk 0 T (by linarith)).t :=
        congrArg UpperHalfSpace.t hxq
      rw [e2] at hxq'
      rw [← hxq', UpperHalfSpace.mk_t] at e1
      have e3 : 1 / normSq (g₁ 1 1) < x.t / normSq (g₁ 1 1) :=
        div_lt_div_of_pos_right hx' h11'
      have e4 : 1 / (normSq (g₂ 1 0) * T) ≤ 1 / normSq (g₁ 1 1) := by
        rw [div_le_div_iff₀ (by positivity) h11', hT]
        field_simp
        nlinarith
      linarith
    · -- the outer horoball is bounded in the complex coordinate, the translates are not
      have hc1' : 0 < normSq (g₁ 1 0) := normSq_pos.2 hc1
      set q₀ : UpperHalfSpace := g₂ • UpperHalfSpace.mk 0 2 two_pos with hq₀
      have hq₀N : q₀ ∈ N := hmem _ (by rw [UpperHalfSpace.mk_t]; norm_num)
      have hk : ∀ k : ℕ, UpperHalfSpace.mk (q₀.z + k * a) q₀.t q₀.t_pos ∈ N := by
        intro k
        induction k with
        | zero =>
          have : UpperHalfSpace.mk (q₀.z + ((0 : ℕ) : ℂ) * a) q₀.t q₀.t_pos = q₀ :=
            UpperHalfSpace.ext (by simp) (by simp)
          rw [this]
          exact hq₀N
        | succ k ih =>
          have := hNa _ ih
          have e : UpperHalfSpace.mk (q₀.z + ((k + 1 : ℕ) : ℂ) * a) q₀.t q₀.t_pos =
              UpperHalfSpace.mk ((UpperHalfSpace.mk (q₀.z + (k : ℂ) * a) q₀.t q₀.t_pos).z + a)
                (UpperHalfSpace.mk (q₀.z + (k : ℂ) * a) q₀.t q₀.t_pos).t
                (UpperHalfSpace.mk (q₀.z + (k : ℂ) * a) q₀.t q₀.t_pos).t_pos :=
            UpperHalfSpace.ext (by simp; ring) (by simp)
          rw [e]
          exact this
      have hbound : ∀ k : ℕ, ‖(q₀.z + k * a) - g₁ 0 0 / g₁ 1 0‖ * normSq (g₁ 1 0) ≤ 1 := by
        intro k
        obtain ⟨x, hx, hxq⟩ := h2 (hk k)
        have hx' : (1 : ℝ) < x.t := hx
        have := norm_smul_z_sub_mul_le_of_lower_left_ne_zero g₁ hc1 x hx'.le
        have hz : (g₁ • x).z = q₀.z + k * a := by
          have := congrArg UpperHalfSpace.z hxq
          simpa using this
        rwa [hz] at this
      have han : 0 < ‖a‖ := norm_pos_iff.2 ha
      obtain ⟨k, hk'⟩ := exists_nat_gt (2 / (normSq (g₁ 1 0) * ‖a‖))
      have b0 := hbound 0
      have bk := hbound k
      simp only [Nat.cast_zero, zero_mul, add_zero] at b0
      have tri : ‖(k : ℂ) * a‖ ≤ ‖(q₀.z + k * a) - g₁ 0 0 / g₁ 1 0‖ +
          ‖q₀.z - g₁ 0 0 / g₁ 1 0‖ := by
        have h := norm_sub_le ((q₀.z + k * a) - g₁ 0 0 / g₁ 1 0) (q₀.z - g₁ 0 0 / g₁ 1 0)
        have e : ((q₀.z + k * a) - g₁ 0 0 / g₁ 1 0) - (q₀.z - g₁ 0 0 / g₁ 1 0) = (k : ℂ) * a := by
          ring
        rwa [e] at h
      rw [norm_mul, Complex.norm_natCast] at tri
      have hk'' : 2 < (k : ℝ) * (normSq (g₁ 1 0) * ‖a‖) := by
        rwa [div_lt_iff₀ (by positivity)] at hk'
      nlinarith [norm_nonneg ((q₀.z + k * a) - g₁ 0 0 / g₁ 1 0),
        norm_nonneg (q₀.z - g₁ 0 0 / g₁ 1 0)]
  -- the inner horoball contains horizontal segments
  have hdet := HalfSpaceAux.det_entries g₂
  have h00 : g₂ 0 0 ≠ 0 := by
    intro h0
    rw [h0, hc2, zero_mul, mul_zero, sub_zero] at hdet
    exact zero_ne_one hdet
  have h11 : g₂ 1 1 ≠ 0 := by
    intro h0
    rw [h0, hc2, mul_zero, mul_zero, sub_zero] at hdet
    exact zero_ne_one hdet
  refine ⟨g₂ • UpperHalfSpace.mk 0 2 two_pos, hmem _ (by rw [UpperHalfSpace.mk_t]; norm_num),
    fun c s => ?_⟩
  have e : UpperHalfSpace.mk ((g₂ • UpperHalfSpace.mk 0 2 two_pos).z + ((s : ℝ) : ℂ) * c)
      (g₂ • UpperHalfSpace.mk 0 2 two_pos).t (g₂ • UpperHalfSpace.mk 0 2 two_pos).t_pos =
      g₂ • UpperHalfSpace.mk (((s : ℝ) : ℂ) * c * g₂ 1 1 / g₂ 0 0) 2 two_pos := by
    refine UpperHalfSpace.ext ?_ ?_
    · rw [UpperHalfSpace.mk_z, Geodesic.smul_z_of_lower_left_eq_zero g₂ hc2,
        Geodesic.smul_z_of_lower_left_eq_zero g₂ hc2,
        UpperHalfSpace.mk_z, UpperHalfSpace.mk_z]
      field_simp
      ring
    · rw [UpperHalfSpace.mk_t, Geodesic.smul_t_of_lower_left_eq_zero g₂ hc2,
        Geodesic.smul_t_of_lower_left_eq_zero g₂ hc2,
        UpperHalfSpace.mk_t, UpperHalfSpace.mk_t]
  rw [e]
  exact hmem _ (by rw [UpperHalfSpace.mk_t]; norm_num)

/-- The isometry with the vertical geodesic over `0` as axis is the action of a diagonal
matrix. -/
theorem axial_eq_affineMatrix_smul (u : ℂ) (p : UpperHalfSpace) :
    UpperHalfSpace.axial u p = affineMatrix u 0 • p :=
  UpperHalfSpace.ext (by rw [affineMatrix_smul_z, add_zero]; rfl)
    (by rw [affineMatrix_smul_t]; rfl)

/-- In the frame of its axis, the developing map of the model deformation of a cusp intertwines
the horizontal translation by `c` with the isometry of complex length `w c` along the vertical
geodesic over `0`. -/
theorem inv_smul_cuspDev_mk_add {w : ℂ} (hw : w ≠ 0) (c : ℂ) (p : UpperHalfSpace) :
    (affineMatrix 0 (-1 / w))⁻¹ • cuspDev w (UpperHalfSpace.mk (p.z + c) p.t p.t_pos) =
      UpperHalfSpace.axial (w * c) ((affineMatrix 0 (-1 / w))⁻¹ • cuspDev w p) := by
  have h := moebius_cuspHolMatrix_smul_axial hw c ((affineMatrix 0 (-1 / w))⁻¹ • cuspDev w p)
  rw [smul_inv_smul] at h
  have h' : cuspHolMatrix w c • cuspDev w p = affineMatrix 0 (-1 / w) •
      UpperHalfSpace.axial (w * c) ((affineMatrix 0 (-1 / w))⁻¹ • cuspDev w p) := h
  rw [cuspDev_shift, h', inv_smul_smul]

/-- **The lift pins the complex lengths of the model deformation of a cusp.** Let `w ≠ 0` and
let the translations by `a ≠ 0` and `b` have holonomies that are not both trivial. Suppose that
on a set `N` between two horoballs, mapped into itself by the translation by `a`, the complex
coordinate of the developed point in a frame `g` has a continuous logarithm `ζ`, that the two
translations add `L₁` and `L₂` to `ζ`, and that in the frame `g` the holonomies of the two
translations are the isometries of complex lengths `L₁` and `L₂` along the vertical geodesic over
`0`. Then `(L₁, L₂)` is `(w a, w b)` or `(-w a, -w b)`: no multiple of `2 π i` can be added. -/
theorem eq_or_eq_neg_of_continuousOn_log_cuspDev {w a b : ℂ} (hw : w ≠ 0) (ha : a ≠ 0)
    (hne : Complex.exp (w * a) ≠ 1 ∨ Complex.exp (w * b) ≠ 1)
    {g₁ g₂ g : SpecialLinearGroup (Fin 2) ℂ} {N : Set UpperHalfSpace} {ζ : UpperHalfSpace → ℂ}
    {L₁ L₂ : ℂ} (h1 : horoball g₂ ⊆ N) (h2 : N ⊆ horoball g₁)
    (hNa : ∀ p ∈ N, UpperHalfSpace.mk (p.z + a) p.t p.t_pos ∈ N)
    (hax : ∀ p, moebius (cuspHolMatrix w a) (g • p) = g • UpperHalfSpace.axial L₁ p ∧
      moebius (cuspHolMatrix w b) (g • p) = g • UpperHalfSpace.axial L₂ p)
    (hζc : ContinuousOn ζ N) (hζe : ∀ p ∈ N, (g⁻¹ • cuspDev w p).z = Complex.exp (ζ p))
    (hζs : ∀ p ∈ N, ζ (UpperHalfSpace.mk (p.z + a) p.t p.t_pos) = ζ p + L₁ ∧
      ζ (UpperHalfSpace.mk (p.z + b) p.t p.t_pos) = ζ p + L₂) :
    (L₁ = w * a ∧ L₂ = w * b) ∨ (L₁ = -(w * a) ∧ L₂ = -(w * b)) := by
  obtain ⟨M, hM⟩ : ∃ M : SpecialLinearGroup (Fin 2) ℂ, M = g⁻¹ * affineMatrix 0 (-1 / w) :=
    ⟨_, rfl⟩
  -- the developed point in the frame of the model and in the frame `g`
  have hX : ∀ p : UpperHalfSpace,
      g⁻¹ • cuspDev w p = M • ((affineMatrix 0 (-1 / w))⁻¹ • cuspDev w p) := fun p => by
    rw [hM, mul_smul, smul_inv_smul]
  -- `M` conjugates the holonomies in the two frames
  have hconj : ∀ c L : ℂ,
      (∀ p, moebius (cuspHolMatrix w c) (g • p) = g • UpperHalfSpace.axial L p) →
      ∀ x : UpperHalfSpace, (affineMatrix L 0 * M) • x = (M * affineMatrix (w * c) 0) • x := by
    intro c L h x
    have h' := h (M • x)
    have e1 : g • M • x = affineMatrix 0 (-1 / w) • x := by
      rw [hM, ← mul_smul, mul_inv_cancel_left]
    rw [e1, moebius_cuspHolMatrix_smul_axial hw c x] at h'
    have h'' : g⁻¹ • affineMatrix 0 (-1 / w) • UpperHalfSpace.axial (w * c) x =
        UpperHalfSpace.axial L (M • x) := by
      rw [h', inv_smul_smul]
    calc (affineMatrix L 0 * M) • x = UpperHalfSpace.axial L (M • x) := by
          rw [mul_smul, axial_eq_affineMatrix_smul]
      _ = g⁻¹ • affineMatrix 0 (-1 / w) • UpperHalfSpace.axial (w * c) x := h''.symm
      _ = (M * affineMatrix (w * c) 0) • x := by
          rw [axial_eq_affineMatrix_smul, hM, mul_smul, mul_smul]
  have hdiag : (M 0 1 = 0 ∧ M 1 0 = 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0) := by
    rcases hne with h | h
    · exact diagonal_or_antidiagonal_of_forall_smul_eq M h (hconj a L₁ fun p => (hax p).1)
    · exact diagonal_or_antidiagonal_of_forall_smul_eq M h (hconj b L₂ fun p => (hax p).2)
  have hdet := HalfSpaceAux.det_entries M
  obtain ⟨p₀, hp₀, hseg⟩ := exists_forall_segment_mem h1 h2 ha hNa
  have hcont : Continuous (cuspTubeLog w) := continuous_cuspTubeLog hw
  rcases hdiag with ⟨h01, h10⟩ | ⟨h00, h11⟩
  · -- same direction of the axis
    left
    have h00 : M 0 0 ≠ 0 := by
      intro h0
      rw [h0, h01, zero_mul, zero_mul, sub_zero] at hdet
      exact zero_ne_one hdet
    have h11 : M 1 1 ≠ 0 := by
      intro h0
      rw [h0, h01, mul_zero, zero_mul, sub_zero] at hdet
      exact zero_ne_one hdet
    have hD : ContinuousOn (fun p => ζ p - cuspTubeLog w p) N := hζc.sub hcont.continuousOn
    have hκ : ∀ p ∈ N, Complex.exp (ζ p - cuspTubeLog w p) = M 0 0 / M 1 1 := by
      intro p hp
      rw [Complex.exp_sub, ← hζe p hp, hX, smul_z_of_diagonal M h01 h10, inv_smul_cuspDev_z hw,
        mul_div_assoc, div_self (Complex.exp_ne_zero _), mul_one]
    have key : ∀ c : ℂ, ζ (UpperHalfSpace.mk (p₀.z + c) p₀.t p₀.t_pos) - ζ p₀ = w * c := by
      intro c
      have h := eq_of_exp_eq_of_segment_subset hD hκ p₀ c (hseg c)
      rw [cuspTubeLog_mk_add] at h
      linear_combination h
    exact ⟨by rw [← key a, (hζs p₀ hp₀).1]; ring, by rw [← key b, (hζs p₀ hp₀).2]; ring⟩
  · -- opposite direction of the axis
    right
    have h01 : M 0 1 ≠ 0 := by
      intro h0
      rw [h0, h00, zero_mul, zero_mul, sub_zero] at hdet
      exact zero_ne_one hdet
    have h10 : M 1 0 ≠ 0 := by
      intro h0
      rw [h0, h00, mul_zero, zero_mul, sub_zero] at hdet
      exact zero_ne_one hdet
    obtain ⟨X, hXdef⟩ : ∃ X : UpperHalfSpace → UpperHalfSpace,
        X = fun p => (affineMatrix 0 (-1 / w))⁻¹ • cuspDev w p := ⟨_, rfl⟩
    have hXap : ∀ p, (affineMatrix 0 (-1 / w))⁻¹ • cuspDev w p = X p := fun p => by rw [hXdef]
    have hXc : Continuous X := by
      rw [hXdef]
      exact (continuous_const_smul (affineMatrix 0 (-1 / w))⁻¹).comp (continuous_cuspDev w)
    have hXz : ∀ p, (X p).z = Complex.exp (cuspTubeLog w p) := fun p => by
      rw [← hXap]
      exact inv_smul_cuspDev_z hw p
    have hQpos : ∀ p, (0 : ℝ) < normSq (X p).z + (X p).t ^ 2 := fun p => by
      have := normSq_nonneg (X p).z
      have := (X p).t_pos
      positivity
    obtain ⟨E, hEdef⟩ : ∃ E : UpperHalfSpace → ℂ, E = fun p =>
        conj (cuspTubeLog w p) - (Real.log (normSq (X p).z + (X p).t ^ 2) : ℝ) := ⟨_, rfl⟩
    have hEap : ∀ p, E p =
        conj (cuspTubeLog w p) - (Real.log (normSq (X p).z + (X p).t ^ 2) : ℝ) := fun p => by
      rw [hEdef]
    have hEc : Continuous E := by
      have hz : Continuous fun p => (X p).z :=
        (continuous_fst.comp UpperHalfSpace.continuous_coords).comp hXc
      have ht : Continuous fun p => (X p).t :=
        (continuous_snd.comp UpperHalfSpace.continuous_coords).comp hXc
      rw [hEdef]
      refine (Complex.continuous_conj.comp hcont).sub (Complex.continuous_ofReal.comp
        (Real.continuousOn_log.comp_continuous ?_ fun p => (hQpos p).ne'))
      exact (Complex.continuous_normSq.comp hz).add (ht.pow 2)
    have hEexp : ∀ p, Complex.exp (E p) =
        conj (X p).z / ((normSq (X p).z + (X p).t ^ 2 : ℝ) : ℂ) := by
      intro p
      rw [hEap, Complex.exp_sub, Complex.exp_conj, ← Complex.ofReal_exp, Real.exp_log (hQpos p),
        hXz p]
    have hD : ContinuousOn (fun p => ζ p - E p) N := hζc.sub hEc.continuousOn
    have hκ : ∀ p ∈ N, Complex.exp (ζ p - E p) = M 0 1 / M 1 0 := by
      intro p hp
      have hne0 : conj (X p).z / ((normSq (X p).z + (X p).t ^ 2 : ℝ) : ℂ) ≠ 0 := by
        rw [← hEexp]
        exact Complex.exp_ne_zero _
      rw [Complex.exp_sub, ← hζe p hp, hX, hXap, smul_z_of_antidiagonal M h00 h11, hEexp,
        mul_div_assoc, div_self hne0, mul_one]
    have hE : ∀ c : ℂ, E (UpperHalfSpace.mk (p₀.z + c) p₀.t p₀.t_pos) = E p₀ - w * c := by
      intro c
      have hXs : X (UpperHalfSpace.mk (p₀.z + c) p₀.t p₀.t_pos) =
          UpperHalfSpace.axial (w * c) (X p₀) := by
        rw [← hXap, ← hXap]
        exact inv_smul_cuspDev_mk_add hw c p₀
      have hz : (UpperHalfSpace.axial (w * c) (X p₀)).z = Complex.exp (w * c) * (X p₀).z := rfl
      have ht : (UpperHalfSpace.axial (w * c) (X p₀)).t = Real.exp (w * c).re * (X p₀).t := rfl
      have hQ : normSq (Complex.exp (w * c) * (X p₀).z) + (Real.exp (w * c).re * (X p₀).t) ^ 2 =
          Real.exp (w * c).re ^ 2 * (normSq (X p₀).z + (X p₀).t ^ 2) := by
        rw [normSq_mul, normSq_eq_norm_sq, Complex.norm_exp]
        ring
      rw [hEap, hEap, hXs, hz, ht, hQ, Real.log_mul (by positivity) (hQpos p₀).ne', Real.log_pow,
        Real.log_exp, cuspTubeLog_mk_add, map_add]
      have hc : w * c + conj (w * c) = 2 * ((w * c).re : ℂ) := by
        rw [Complex.add_conj]
        push_cast
        ring
      push_cast
      linear_combination hc
    have key : ∀ c : ℂ, ζ (UpperHalfSpace.mk (p₀.z + c) p₀.t p₀.t_pos) - ζ p₀ = -(w * c) := by
      intro c
      have h := eq_of_exp_eq_of_segment_subset hD hκ p₀ c (hseg c)
      rw [hE] at h
      linear_combination h
    exact ⟨by rw [← key a, (hζs p₀ hp₀).1]; ring, by rw [← key b, (hζs p₀ hp₀).2]; ring⟩

end Hyperbolic
