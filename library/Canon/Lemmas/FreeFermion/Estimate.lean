import Canon.Lemmas.FreeFermion.Localizer

/-!
# The gap of the spectral localizer

The convolution by the coefficients of a gapped family is bounded below on vectors supported away
from the ends of the window, a banded compression is bounded by its largest weight, and so the
block operator is invertible as soon as the weights vary slowly.
-/

namespace FreeFermion

open Matrix Finset

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)}
  {n : Type} [Fintype n] [DecidableEq n] {R : Rep G n} {e : G.ι → ℤˣ} {N M : ℕ}
  {a : ℤ → X → Matrix n n ℂ}

/-- The Laurent polynomial with the given coefficients. -/
noncomputable def lau (N : ℕ) (a : ℤ → X → Matrix n n ℂ) (x : X) (z : Circle) : Matrix n n ℂ :=
  ∑ d ∈ Icc (-(N : ℤ)) N, (z : ℂ) ^ d • a d x

/-- Parseval's identity on the window. -/
lemma parseval_site (M : ℕ) (g : Site M → ℂ) :
    ∑ j : ZMod (2 * M + 1), ‖∑ i : Site M, (ZMod.toCircle j : ℂ) ^ i.pos * g i‖ ^ 2 =
      (2 * M + 1 : ℕ) * ∑ i : Site M, ‖g i‖ ^ 2 := by
  set g' : ℤ → ℂ := fun i => if h : i ∈ Icc (-(M : ℤ)) M then g ⟨i, h⟩ else 0
  have hg : ∀ i : Site M, g' i.pos = g i := fun i => dif_pos i.2
  have h := parseval M g'
  rw [← sum_coe_sort (Icc (-(M : ℤ)) M) fun i => ‖g' i‖ ^ 2] at h
  simp only [Site.pos] at hg
  simp only [hg] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_coe_sort (Icc (-(M : ℤ)) M) fun i => (ZMod.toCircle j : ℂ) ^ i * g' i]
  simp only [hg]

/-- The convolution by a gapped family is bounded below on vectors supported away from the ends of
the window. -/
lemma conv_lower_bound (ha : IsCoef R τ e N a) {x : X} {m : ℝ} (hm : 0 ≤ m)
    (hlow : ∀ z v, m * nrm v ≤ nrm (lau N a x z *ᵥ v)) (u : n × Site M → ℂ)
    (hu : ∀ b i, (M : ℤ) < |i.pos| + N → u (b, i) = 0) :
    m * nrm u ≤ nrm (locMat a (fun _ _ => 1) x *ᵥ u) := by
  set g := locMat a (fun _ _ => 1) x *ᵥ u with hg
  set uhat : ZMod (2 * M + 1) → n → ℂ := fun j b =>
    ∑ i : Site M, (ZMod.toCircle j : ℂ) ^ i.pos * u (b, i)
  have key : ∀ j s, ∑ i : Site M, (ZMod.toCircle j : ℂ) ^ i.pos * g (s, i) =
      (lau N a x (ZMod.toCircle j) *ᵥ uhat j) s := fun j s => by
    set z : ℂ := (ZMod.toCircle j : ℂ)
    have hz : z ≠ 0 := Circle.coe_ne_zero _
    simp only [hg, mulVec, dotProduct, Fintype.sum_prod_type, locMat, of_apply, Complex.ofReal_one,
      one_mul, lau, uhat, mul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : (M : ℤ) < |l.pos| + N
    · simp [hu b l hl]
    rw [sum_coe_sort (Icc (-(M : ℤ)) M) fun i => z ^ i * (a (i - l.pos) x s b * u (b, l))]
    have hsub : (Icc (-(N : ℤ)) N).map (addRightEmbedding l.pos) ⊆ Icc (-(M : ℤ)) M := by
      intro i hi
      simp only [mem_map, mem_Icc, addRightEmbedding_apply] at hi ⊢
      obtain ⟨d, hd, rfl⟩ := hi
      rw [not_lt] at hl
      have := abs_le.1 (show |l.pos| ≤ (M : ℤ) - N by omega)
      omega
    rw [← sum_subset hsub, sum_map]
    · refine sum_congr rfl fun d _ => ?_
      rw [addRightEmbedding_apply, add_sub_cancel_right, zpow_add₀ hz]
      ring
    · intro i _ hi
      have : (N : ℤ) < |i - l.pos| := by
        by_contra h
        apply hi
        rw [mem_map]
        exact ⟨i - l.pos, mem_Icc.2 (abs_le.1 (not_lt.1 h)), by simp⟩
      simp [ha.band _ x this]
  refine (sq_le_sq₀ (mul_nonneg hm (nrm_nonneg u)) (nrm_nonneg g)).1 ?_
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (2 * M + 1 : ℕ) by positivity)
  rw [mul_pow, nrm_sq, nrm_sq, Fintype.sum_prod_type, Fintype.sum_prod_type, mul_left_comm,
    mul_sum, mul_sum, mul_sum]
  simp only [← parseval_site, key]
  rw [← mul_sum, sum_comm, mul_sum, sum_comm (f := fun (s : n) (j : ZMod (2 * M + 1)) =>
    ‖(lau N a x (ZMod.toCircle j) *ᵥ uhat j) s‖ ^ 2)]
  refine sum_le_sum fun j _ => ?_
  change m ^ 2 * ∑ b, ‖uhat j b‖ ^ 2 ≤ ∑ s, ‖(lau N a x (ZMod.toCircle j) *ᵥ uhat j) s‖ ^ 2
  rw [← nrm_sq, ← nrm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hm (nrm_nonneg _)) (hlow _ _) 2

/-- The number of sites within distance `N` of a site is at most `2 N + 1`. -/
lemma card_band_le (i : Site M) :
    (univ.filter fun l : Site M => |i.pos - l.pos| ≤ (N : ℤ)).card ≤ 2 * N + 1 := by
  calc (univ.filter fun l : Site M => |i.pos - l.pos| ≤ (N : ℤ)).card
      ≤ (Icc (-(N : ℤ)) N).card := by
        refine card_le_card_of_injOn (fun l : Site M => i.pos - l.pos)
          (fun l hl => mem_coe.2 (mem_Icc.2 (abs_le.1 (mem_filter.1 hl).2)))
          fun l _ l' _ h => Subtype.ext (sub_right_injective h)
    _ = 2 * N + 1 := by simp; omega

/-- A banded compression is bounded by its largest weight. -/
lemma nrm_locMat_le (ha : IsCoef R τ e N a) {x : X} {C η : ℝ} (hη : 0 ≤ η)
    (hC : ∀ d s t, ‖a d x s t‖ ≤ C) {w : Site M → Site M → ℝ}
    (hw : ∀ i l, |i.pos - l.pos| ≤ (N : ℤ) → |w i l| ≤ η) (v : n × Site M → ℂ) :
    nrm (locMat a w x *ᵥ v) ≤ Fintype.card n * (2 * N + 1) * C * η * nrm v := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim (locMat a w x *ᵥ v) 0]; simp
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Classical.arbitrary n) (Classical.arbitrary n))
  have hentry : ∀ s i t l, ‖locMat a w x (s, i) (t, l)‖ ≤
      if |i.pos - l.pos| ≤ (N : ℤ) then C * η else 0 := fun s i t l => by
    simp only [locMat, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    split_ifs with h
    · rw [mul_comm C η]
      exact mul_le_mul (hw i l h) (hC _ _ _) (norm_nonneg _) hη
    · simp [ha.band _ x (not_le.1 h)]
  have hsum : ∀ i : Site M, ∑ _t : n, ∑ l : Site M,
      (if |i.pos - l.pos| ≤ (N : ℤ) then C * η else 0) ≤
        Fintype.card n * (2 * N + 1) * C * η := fun i => by
    rw [sum_const, card_univ, ← sum_filter, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h := card_band_le (N := N) i
    calc (Fintype.card n : ℝ) * (((univ.filter fun l : Site M => |i.pos - l.pos| ≤ (N : ℤ)).card :
          ℝ) * (C * η)) ≤ Fintype.card n * ((2 * N + 1 : ℕ) * (C * η)) := by gcongr
      _ = _ := by push_cast; ring
  refine nrm_mulVec_le _ (by positivity) (fun p => ?_) (fun q => ?_) v
  · rw [Fintype.sum_prod_type]
    exact (sum_le_sum fun t _ => sum_le_sum fun l _ => hentry _ _ _ _).trans (hsum p.2)
  · rw [Fintype.sum_prod_type]
    refine (sum_le_sum fun t _ => sum_le_sum fun l _ => hentry _ _ _ _).trans ?_
    simp only [abs_sub_comm _ q.2.pos]
    exact hsum q.2

/-- Clipping at `η` a number bounded by `η + c` moves it by at most `c`. -/
lemma abs_sub_clip_le {x η c : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η) (h : |x| ≤ η + c) :
    |x - max (-η) (min η x)| ≤ c := by
  rw [abs_le] at h ⊢
  rcases max_choice (-η) (min η x) with e₁ | e₁ <;> rcases min_choice η x with e₂ | e₂ <;>
    constructor <;> linarith [le_max_left (-η) (min η x), le_max_right (-η) (min η x),
      min_le_left η x, min_le_right η x]

/-- The localizer is invertible if the weights vary slowly: they are close to `θ l` at site `l`,
up to a multiple of the profile, and the profile is nearly constant where the weights live. -/
lemma isUnit_localizer (ha : IsCoef R τ e N a) {x : X} {m C η b₀ : ℝ} (hm : 0 < m) (hη : 0 ≤ η)
    (hb₀ : 0 ≤ b₀) (hlow : ∀ z v, m * nrm v ≤ nrm (lau N a x z *ᵥ v))
    (hC : ∀ d s t, ‖a d x s t‖ ≤ C) {w : Site M → Site M → ℝ} (hw : IsWeight w)
    {δ θ : Site M → ℝ} (hsupp : ∀ i, (M : ℤ) < |i.pos| + N → θ i = 0)
    (hnear : ∀ i l, |i.pos - l.pos| ≤ (N : ℤ) → |w i l - θ l| ≤ η + b₀ * |δ l|)
    (hslow : ∀ i l, |i.pos - l.pos| ≤ (N : ℤ) → |(δ i - δ l) * w i l| ≤ η)
    (hcover : ∀ i, 1 ≤ |θ i| + |δ i|) {ρ : ℝ} (hρ : ρ = Fintype.card n * (2 * N + 1) * C)
    (hη₁ : ρ * η ≤ m / 2)
    (hη₂ : 2 * ((2 / m) ^ 2 + (2 * (ρ * b₀ + m) / m) ^ 2) * (ρ * η) < 1) :
    IsUnit (fromBlocks (locMat a w x) (posMat n δ) (posMat n δ) (-locMat a w x)) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact isUnit_of_injective fun v _ => Subsingleton.elim _ _
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Classical.arbitrary n) (Classical.arbitrary n))
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  refine isUnit_fromBlocks (ha.isHermitian_locMat hw x) (isHermitian_posMat δ)
    (mul_nonneg hρ0 hη) (fun v => ?_) (fun v => ?_) hη₂
  · set F := locMat a (fun _ _ => 1) x with hF
    set u : n × Site M → ℂ := fun p => (θ p.2 : ℂ) * v p with hu
    have h1 : m * nrm u ≤ nrm (F *ᵥ u) :=
      conv_lower_bound ha hm.le hlow u fun b i hi => by simp [hu, hsupp i hi]
    set u₁ : Site M → Site M → ℝ := fun i l => max (-η) (min η (w i l - θ l))
    set u₂ : Site M → Site M → ℝ := fun i l => (w i l - θ l - u₁ i l) / δ l
    have hsplit : ∀ i l, |i.pos - l.pos| ≤ (N : ℤ) →
        |u₁ i l| ≤ η ∧ |u₂ i l| ≤ b₀ ∧ w i l - θ l = u₁ i l + u₂ i l * δ l := fun i l hil => by
      have hu₁ : |u₁ i l| ≤ η := abs_le.2 ⟨le_max_left _ _,
        max_le (by linarith) (min_le_left _ _)⟩
      have hrest : |w i l - θ l - u₁ i l| ≤ b₀ * |δ l| := by
        have h0 : 0 ≤ b₀ * |δ l| := by positivity
        exact abs_sub_clip_le h0 hη (hnear i l hil)
      refine ⟨hu₁, ?_, ?_⟩
      · rcases eq_or_ne (δ l) 0 with h0 | h0
        · simp [u₂, h0, hb₀]
        · rw [abs_div, div_le_iff₀ (abs_pos.2 h0)]; exact hrest
      · rcases eq_or_ne (δ l) 0 with h0 | h0
        · rw [h0, mul_zero, add_zero]
          rw [h0, abs_zero, mul_zero, abs_nonpos_iff] at hrest
          linarith
        · simp only [u₂]; field_simp; ring
    have h2 : F *ᵥ u = locMat a w x *ᵥ v -
        (locMat a u₁ x *ᵥ v + locMat a u₂ x *ᵥ (posMat n δ *ᵥ v)) := by
      rw [mulVec_mulVec, ← add_mulVec, ← sub_mulVec]
      funext p
      simp only [mulVec, dotProduct]
      refine sum_congr rfl fun q _ => ?_
      simp only [hu, hF, posMat, Matrix.sub_apply, Matrix.add_apply, mul_diagonal, locMat, of_apply]
      by_cases hpq : |p.2.pos - q.2.pos| ≤ (N : ℤ)
      · obtain ⟨-, -, h⟩ := hsplit p.2 q.2 hpq
        have h' : (θ q.2 : ℂ) = (w p.2 q.2 : ℂ) - ((u₁ p.2 q.2 : ℂ) + u₂ p.2 q.2 * δ q.2) := by
          exact_mod_cast (by linarith :
            θ q.2 = w p.2 q.2 - (u₁ p.2 q.2 + u₂ p.2 q.2 * δ q.2))
        rw [h', Complex.ofReal_one]; ring
      · simp [ha.band _ x (not_le.1 hpq)]
    have h3 : nrm (F *ᵥ u) ≤ nrm (locMat a w x *ᵥ v) + ρ * η * nrm v +
        ρ * b₀ * nrm (posMat n δ *ᵥ v) := by
      rw [h2, sub_eq_add_neg, add_assoc, hρ]
      refine (nrm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [nrm_neg]
      exact (nrm_add_le _ _).trans (add_le_add
        (nrm_locMat_le ha hη hC (fun i l h => (hsplit i l h).1) v)
        (nrm_locMat_le ha hb₀ hC (fun i l h => (hsplit i l h).2.1) _))
    have h4 : nrm v ≤ nrm u + nrm (posMat n δ *ᵥ v) := by
      set α : Site M → ℝ := fun i => min 1 |θ i|
      have hα : ∀ i, 0 ≤ α i ∧ α i ≤ |θ i| ∧ α i ≤ 1 ∧ 1 - α i ≤ |δ i| := fun i =>
        ⟨le_min zero_le_one (abs_nonneg _), min_le_right _ _, min_le_left _ _, by
          rcases le_total 1 |θ i| with h | h
          · simp [α, h]
          · simp only [α, min_eq_right h]; linarith [hcover i]⟩
      calc nrm v = nrm ((fun p => (α p.2 : ℂ) * v p) + fun p => ((1 - α p.2 : ℝ) : ℂ) * v p) := by
            congr 1; funext p; simp; ring
        _ ≤ _ := (nrm_add_le _ _).trans (add_le_add (nrm_mono fun p => ?_) (nrm_mono fun p => ?_))
      · simp only [hu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hα p.2).1]
        exact mul_le_mul_of_nonneg_right (hα p.2).2.1 (norm_nonneg _)
      · simp only [posMat, mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (by linarith [(hα p.2).2.2.1])]
        exact mul_le_mul_of_nonneg_right (hα p.2).2.2.2 (norm_nonneg _)
    have n0 := nrm_nonneg v
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hm]
    nlinarith [mul_le_mul_of_nonneg_left h4 hm.le, mul_le_mul_of_nonneg_right hη₁ n0]
  · rw [show posMat n δ * locMat a w x - locMat a w x * posMat n δ =
        locMat a (fun i l => (δ i - δ l) * w i l) x by
      ext p q; simp [posMat, locMat, mul_diagonal, diagonal_mul]; ring]
    rw [hρ]
    exact nrm_locMat_le ha hη hC hslow v

end FreeFermion
