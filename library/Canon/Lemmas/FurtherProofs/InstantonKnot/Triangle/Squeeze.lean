/-
The tube about the middle circle of latitude is squeezed into a neighbourhood of a disc.
-/
import Canon.Lemmas.Port.Analysis.FibreDiffeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.LatitudeMotion
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Squeezing the tube about the middle circle of latitude

A diffeomorphism of the triangle in which the parts of the coordinates vary is the shadow of one of
the projective plane which multiplies the coordinates by positive numbers.  So the tube about the
middle circle of latitude is squeezed into any neighbourhood of a small solid torus of dimension
three in it.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.exists_squeeze`: the diffeomorphism.
-/

open scoped Manifold ContDiff
open Set Manifold
open Kirby (ProjectivePlane)

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

/-- A diffeomorphism of the plane along the second coordinate which carries the numbers up to `b`
below `a`. -/
private theorem exists_fibreSqueeze {l a b m X X' : ℝ} (hla : l < a) (hbm : b < m) (hX : 0 < X)
    (hX' : X < X') : ∃ Φ : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ), (∀ y, (Φ y).1 = y.1) ∧
      (∀ y, |y.1| ≤ X → y.2 ≤ b → (Φ y).2 ≤ a ∧ (Φ y).2 ≤ b) ∧
      ∀ y, Φ y = y ∨ |y.1| < X' ∧ y.2 ∈ Ioo l m ∧ (Φ y).2 ∈ Ioo l m := by
  rcases le_or_gt b a with hab | hab
  · exact ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun y _ hy => ⟨hy.trans hab, hy⟩,
      fun _ => Or.inl rfl⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨X, X', hX, hX'⟩
  obtain ⟨Φ, h1, h2, h3, h4⟩ := Port.exists_diffeomorph_shift (s := fun x => (a - b) * χ x)
    (contDiff_const.mul χ.contDiff) (S := b - a) (fun x => by
      rw [abs_mul, abs_sub_comm, abs_of_pos (sub_pos.2 hab), abs_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_right (sub_pos.2 hab).le χ.le_one) hla hbm
  refine ⟨Φ, h1, fun y hy hyb => ?_, fun y => ?_⟩
  · have h5 : χ y.1 = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy)
    have h6 := h3 y.1 b ⟨hab.le, le_rfl⟩ (by
      rw [h5, mul_one, add_sub_cancel]
      exact ⟨le_rfl, hab.le⟩)
    rw [h5, mul_one, add_sub_cancel] at h6
    have h7 : (Φ y).2 ≤ (Φ (y.1, b)).2 := (h2 y.1).monotone hyb
    rw [h6] at h7
    exact ⟨h7, h7.trans hab.le⟩
  · by_cases h5 : |y.1| < X' ∧ y.2 ∈ Ioo l m
    · refine Or.inr ⟨h5.1, h5.2, ?_, ?_⟩
      · have h6 : (Φ (y.1, l)).2 < (Φ y).2 := h2 y.1 h5.2.1
        rwa [h4 y.1 l (Or.inr fun h => h.1.false)] at h6
      · have h6 : (Φ y).2 < (Φ (y.1, m)).2 := h2 y.1 h5.2.2
        rwa [h4 y.1 m (Or.inr fun h => h.2.false)] at h6
    · refine Or.inl (h4 y.1 y.2 ?_)
      rw [not_and_or, not_lt] at h5
      refine h5.imp_left fun h6 => ?_
      rw [χ.zero_of_le_dist (by rwa [dist_zero_right]), mul_zero]

/-- A positive function which is the identity from `c` on. -/
private def positive (c x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x / c - 1) * x + (1 - Real.smoothTransition (2 * x / c - 1))

private theorem contDiff_positive (c : ℝ) : ContDiff ℝ ∞ (positive c) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (2 * x / c - 1) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact (h1.mul contDiff_id).add (contDiff_const.sub h1)

private theorem positive_pos {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 < positive c x := by
  have h0 := Real.smoothTransition.nonneg (2 * x / c - 1)
  have h1 := Real.smoothTransition.le_one (2 * x / c - 1)
  rcases le_or_gt x 0 with h | h
  · rw [positive, Real.smoothTransition.zero_of_nonpos]
    · norm_num
    · have h2 : 2 * x / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
      linarith
  · rw [positive]
    rcases h1.lt_or_eq with h1 | h1
    · nlinarith
    · rw [h1]
      linarith

private theorem positive_eq {c x : ℝ} (hc : 0 < c) (h : c ≤ x) : positive c x = x := by
  rw [positive, Real.smoothTransition.one_of_one_le]
  · ring
  · rw [le_sub_iff_add_le, le_div_iff₀ hc]
    linarith

/-- The place of a point in the triangle of the parts of the coordinates. -/
private def spot (p : ProjectivePlane) : ℝ × ℝ := ((share 1 p - share 0 p) / 2, share 2 p)

/-- The parts of the coordinates at a place in the triangle. -/
private def piece (y : ℝ × ℝ) : Fin 3 → ℝ := ![(1 - y.2) / 2 - y.1, (1 - y.2) / 2 + y.1, y.2]

private theorem piece_zero (y : ℝ × ℝ) : piece y 0 = (1 - y.2) / 2 - y.1 := rfl

private theorem piece_one (y : ℝ × ℝ) : piece y 1 = (1 - y.2) / 2 + y.1 := rfl

private theorem piece_two (y : ℝ × ℝ) : piece y 2 = y.2 := rfl

private theorem piece_spot (p : ProjectivePlane) (j : Fin 3) : piece (spot p) j = share j p := by
  have h1 := sum_share p
  rw [Fin.sum_univ_three] at h1
  fin_cases j
  · show (1 - share 2 p) / 2 - (share 1 p - share 0 p) / 2 = share 0 p
    linarith
  · show (1 - share 2 p) / 2 + (share 1 p - share 0 p) / 2 = share 1 p
    linarith
  · rfl

private theorem sum_piece (y : ℝ × ℝ) : ∑ j, piece y j = 1 := by
  rw [Fin.sum_univ_three, piece_zero, piece_one, piece_two]
  ring

private theorem spot_eq {p : ProjectivePlane} {y : ℝ × ℝ} (h : ∀ j, share j p = piece y j) :
    spot p = y := by
  rw [spot, h, h, h, piece_zero, piece_one, piece_two]
  exact Prod.ext (by ring) rfl

private theorem contMDiff_spot : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ × ℝ) ∞ spot := by
  have h1 : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ => ((x.1.1 - x.1.2) / 2, x.2) := by fun_prop
  exact h1.contMDiff.comp (((contMDiff_share 1).prodMk_space (contMDiff_share 0)).prodMk_space
    (contMDiff_share 2))

/-- The homogeneous coordinates are multiplied by positive numbers which depend on their parts. -/
private def IsShadowed (σ : ProjectivePlane → ProjectivePlane) : Prop :=
  ∃ r : (Fin 3 → ℝ) → Fin 3 → ℝ, ∀ p, σ p = monomial (Equiv.refl _) (r fun j => share j p) p

private theorem IsShadowed.comp {σ σ' : ProjectivePlane → ProjectivePlane} (h' : IsShadowed σ')
    (h : IsShadowed σ) : IsShadowed fun p => σ' (σ p) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  refine ⟨fun x j => r' (fun i => Real.exp (r x i) ^ 2 * x i / ∑ l, Real.exp (r x l) ^ 2 * x l) j +
    r x j, fun p => ?_⟩
  simp only [hr', hr, monomial_monomial, share_monomial, Equiv.refl_apply, Equiv.refl_trans]

/-- A relation of the parts which is kept by compositions: they are equal, or not small. -/
private def Near (c : ℝ) (y y' : ℝ × ℝ) : Prop :=
  ∀ j, piece y j = piece y' j ∨ c ≤ piece y j ∧ c ≤ piece y' j

/-- The logarithms of the factors which change the parts. -/
private def factor (c : ℝ) (y y' : ℝ × ℝ) (j : Fin 3) : ℝ :=
  (Real.log (positive c (piece y' j)) - Real.log (positive c (piece y j))) / 2

private theorem contDiff_factor {c : ℝ} (hc : 0 < c) {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ fun y => factor c y (G y) := by
  have h1 (j : Fin 3) : ContDiff ℝ ∞ fun y => piece y j := by
    fin_cases j <;> simp [piece] <;> fun_prop
  have h2 (j : Fin 3) : ContDiff ℝ ∞ fun y => Real.log (positive c (piece y j)) :=
    ((contDiff_positive c).comp (h1 j)).log fun _ => (positive_pos hc _).ne'
  exact contDiff_pi.2 fun j => (((h2 j).comp hG).sub (h2 j)).div_const 2

private theorem exp_factor_mul {c : ℝ} (hc : 0 < c) {y y' : ℝ × ℝ} (h : Near c y y') (j : Fin 3) :
    Real.exp (factor c y y' j) ^ 2 * piece y j = piece y' j := by
  rw [factor, sq, ← Real.exp_add, add_halves]
  obtain h | ⟨h1, h2⟩ := h j
  · rw [h, sub_self, Real.exp_zero, one_mul]
  · rw [positive_eq hc h1, positive_eq hc h2, Real.exp_sub, Real.exp_log (hc.trans_le h1),
      Real.exp_log (hc.trans_le h2), div_mul_cancel₀ _ (hc.trans_le h1).ne']

/-- A diffeomorphism of the triangle is the shadow of one of the projective plane. -/
private theorem exists_diffeomorph_of_spot {c : ℝ} (hc : 0 < c) (G : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ))
    (hG : ∀ y, Near c y (G y)) : ∃ σ : ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane,
      IsShadowed σ ∧ (∀ p, spot (σ p) = G (spot p)) ∧ ∀ p, G (spot p) = spot p → σ p = p := by
  have h1 (G : ℝ × ℝ → ℝ × ℝ) (hG : ∀ y, Near c y (G y)) (p : ProjectivePlane) :
      spot (monomial (Equiv.refl _) (factor c (spot p) (G (spot p))) p) = G (spot p) := by
    refine spot_eq fun j => ?_
    rw [share_monomial]
    simp only [Equiv.refl_apply, ← piece_spot p, exp_factor_mul hc (hG (spot p)), sum_piece,
      div_one]
  have h2 (G : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) : ContMDiff (𝓡 4) (𝓡 4) ∞ fun p : ProjectivePlane =>
      monomial (Equiv.refl _) (factor c (spot p) (G (spot p))) p :=
    (contMDiff_monomial _).comp (((contDiff_factor hc G.contDiff).contMDiff.comp
      contMDiff_spot).prodMk contMDiff_id)
  have h3 (y : ℝ × ℝ) : Near c y (G.symm y) := fun j => by
    have h4 := hG (G.symm y) j
    rw [G.apply_symm_apply] at h4
    exact h4.imp Eq.symm And.symm
  have h4 (y y' : ℝ × ℝ) : (fun j => factor c y y' j + factor c y' y j) = fun _ => 0 :=
    funext fun j => by
      rw [factor, factor]
      ring
  refine ⟨⟨⟨fun p => monomial (Equiv.refl _) (factor c (spot p) (G (spot p))) p,
    fun p => monomial (Equiv.refl _) (factor c (spot p) (G.symm (spot p))) p, fun p => ?_,
    fun p => ?_⟩, h2 G, h2 G.symm⟩,
    ⟨fun x => factor c ((x 1 - x 0) / 2, x 2) (G ((x 1 - x 0) / 2, x 2)), fun _ => rfl⟩, h1 G hG,
    fun p hp => ?_⟩
  · simp only [h1 G hG, G.symm_apply_apply, monomial_monomial, Equiv.refl_apply, Equiv.refl_trans,
      h4, monomial_refl]
  · simp only [h1 G.symm h3, G.apply_symm_apply, monomial_monomial, Equiv.refl_apply,
      Equiv.refl_trans, h4, monomial_refl]
  · have h5 : factor c (spot p) (G (spot p)) = fun _ => 0 := funext fun j => by
      rw [hp, factor, sub_self, zero_div]
    exact (congrArg (monomial _ · p) h5).trans monomial_refl

variable {a r : ℝ}

/-- The places near the middle of a side of the triangle. -/
private def Small (r : ℝ) (y : ℝ × ℝ) : Prop := |y.1| < 5 / 8 * r ∧ |y.2| < 3 / 8 * r ^ 2

private theorem near_of_small (hr : r < 1 / 16) {y y' : ℝ × ℝ} (hy : Small r y) (hy' : Small r y')
    (h : y.2 = y'.2 ∨ a ≤ y.2 ∧ a ≤ y'.2) : Near (min a (1 / 4)) y y' := by
  have h0 {y : ℝ × ℝ} (hy : Small r y) : 1 / 4 ≤ piece y 0 ∧ 1 / 4 ≤ piece y 1 := by
    obtain ⟨h1, h2⟩ := hy
    have h3 := abs_lt.1 h1
    have h4 := abs_lt.1 h2
    have h5 : 0 < r := by linarith [abs_nonneg y.1]
    rw [piece_zero, piece_one]
    constructor <;> nlinarith
  obtain ⟨h1, h2⟩ := h0 hy
  obtain ⟨h3, h4⟩ := h0 hy'
  intro j
  fin_cases j
  · exact Or.inr ⟨(min_le_right _ _).trans h1, (min_le_right _ _).trans h3⟩
  · exact Or.inr ⟨(min_le_right _ _).trans h2, (min_le_right _ _).trans h4⟩
  · exact h.imp_right fun h => ⟨(min_le_left _ _).trans h.1, (min_le_left _ _).trans h.2⟩

/-- The squeeze towards the wall from its end. -/
private theorem exists_endSqueeze (ha : 0 < a) (hr0 : 0 < r) (hr : r < 1 / 16) {η : ℝ}
    (hη : 0 < η) :
    ∃ σ : ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane, IsShadowed σ ∧
      (∀ p, (share 2 p ≤ a ∨ ¬Small r (spot p)) → σ p = p) ∧
      ∀ p, |(spot p).1| ≤ 9 / 16 * r → share 2 p ≤ r ^ 2 / 4 → (spot (σ p)).1 = (spot p).1 ∧
        share 2 (σ p) ≤ a + η ∧ share 2 (σ p) ≤ r ^ 2 / 4 := by
  obtain ⟨Φ, h1, h2, h3⟩ := exists_fibreSqueeze (l := a) (a := a + η) (b := r ^ 2 / 4)
    (m := 3 / 8 * r ^ 2) (X := 9 / 16 * r) (X' := 5 / 8 * r) (by linarith) (by nlinarith)
    (by linarith) (by linarith)
  have h4 (y : ℝ × ℝ) : Near (min a (1 / 4)) y (Φ y) := by
    obtain h4 | ⟨h4, h5, h6⟩ := h3 y
    · rw [h4]
      exact fun j => Or.inl rfl
    · refine near_of_small hr ⟨h4, ?_⟩ ⟨(h1 y).symm ▸ h4, ?_⟩ (Or.inr ⟨h5.1.le, h6.1.le⟩)
      · rw [abs_of_pos (ha.trans h5.1)]
        exact h5.2
      · rw [abs_of_pos (ha.trans h6.1)]
        exact h6.2
  obtain ⟨σ, h5, h6, h7⟩ := exists_diffeomorph_of_spot (by positivity) Φ h4
  refine ⟨σ, h5, fun p hp => h7 p ((h3 _).resolve_right ?_), fun p hp hp' => ?_⟩
  · rintro ⟨h8, h9, -⟩
    refine hp.elim (fun h => h.not_gt h9.1) fun h => h ⟨h8, ?_⟩
    rw [abs_of_pos (ha.trans h9.1)]
    exact h9.2
  · have h8 := h2 (spot p) hp hp'
    rw [← h6] at h8
    exact ⟨by rw [h6, h1], h8⟩

/-- The squeeze towards the wall from one side. -/
private theorem exists_sideSqueeze (hr0 : 0 < r) (hr : r < 1 / 16) {η : ℝ} (hη : 0 < η) {s : ℝ}
    (hs : s = 1 ∨ s = -1) : ∃ σ : ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane,
      IsShadowed σ ∧ (∀ p, share 2 (σ p) = share 2 p) ∧
      (∀ p, (s * (spot p).1 ≤ 0 ∨ ¬Small r (spot p)) → σ p = p) ∧
      ∀ p, 0 ≤ s * (spot p).1 → s * (spot p).1 ≤ 9 / 16 * r → share 2 p ≤ r ^ 2 / 4 →
        s * (spot (σ p)).1 ∈ Icc 0 η := by
  have hs1 : s * s = 1 := by obtain rfl | rfl := hs <;> norm_num
  have hs2 (x : ℝ) : |s * x| = |x| := by obtain rfl | rfl := hs <;> simp
  obtain ⟨Φ, h1, h2, h3⟩ := exists_fibreSqueeze (l := 0) (a := η) (b := 9 / 16 * r)
    (m := 5 / 8 * r) (X := r ^ 2 / 4) (X' := 3 / 8 * r ^ 2) hη (by linarith) (by positivity)
    (by nlinarith)
  let e : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) := ⟨⟨fun y => (y.2, s * y.1), fun y => (s * y.2, y.1),
    fun y => Prod.ext (by simp [← mul_assoc, hs1]) rfl,
    fun y => Prod.ext rfl (by simp [← mul_assoc, hs1])⟩,
    (by fun_prop : ContDiff ℝ ∞ fun y : ℝ × ℝ => (y.2, s * y.1)).contMDiff,
    (by fun_prop : ContDiff ℝ ∞ fun y : ℝ × ℝ => (s * y.2, y.1)).contMDiff⟩
  let G := (e.trans Φ).trans e.symm
  have hG (y : ℝ × ℝ) : G y = (s * (Φ (y.2, s * y.1)).2, (Φ (y.2, s * y.1)).1) := rfl
  have h4 (y : ℝ × ℝ) : G y = y ∨ (Small r y ∧ 0 < s * y.1) ∧ Small r (G y) ∧
      0 < (Φ (y.2, s * y.1)).2 := by
    obtain h4 | ⟨h4, h5, h6⟩ := h3 (y.2, s * y.1)
    · refine Or.inl ?_
      rw [hG, h4]
      exact Prod.ext (by simp [← mul_assoc, hs1]) rfl
    · refine Or.inr ⟨⟨⟨?_, h4⟩, h5.1⟩, ⟨?_, ?_⟩, h6.1⟩
      · rw [← hs2, abs_of_pos h5.1]
        exact h5.2
      · rw [hG, hs2, abs_of_pos h6.1]
        exact h6.2
      · rw [hG, h1]
        exact h4
  obtain ⟨σ, h5, h6, h7⟩ := exists_diffeomorph_of_spot (c := min 1 (1 / 4)) (by positivity) G
    fun y => by
      obtain h8 | ⟨⟨h8, -⟩, h9, -⟩ := h4 y
      · rw [h8]
        exact fun j => Or.inl rfl
      · exact near_of_small hr h8 h9 (Or.inl (by rw [hG, h1]))
  refine ⟨σ, h5, fun p => ?_, fun p hp => h7 p ((h4 _).resolve_right ?_), fun p h0 hp hp' => ?_⟩
  · exact (congrArg Prod.snd (h6 p)).trans (h1 _)
  · rintro ⟨⟨h8, h9⟩, -⟩
    exact hp.elim (fun h => h.not_gt h9) fun h => h h8
  · have h8 := h2 (share 2 p, s * (spot p).1) (by
      rw [abs_of_nonneg (share_nonneg 2 p)]
      exact hp') hp
    rw [h6, hG, ← mul_assoc, hs1, one_mul]
    refine ⟨?_, h8.1⟩
    obtain h9 | ⟨-, -, h9⟩ := h3 (share 2 p, s * (spot p).1)
    · exact h0.trans_eq (congrArg Prod.snd h9).symm
    · exact h9.1.le

/-- **The tube about the middle circle of latitude is squeezed** into a neighbourhood of a disc
times a circle.  The factors of the coordinates depend on their parts only. -/
theorem exists_squeeze (ha : 0 < a) (hr0 : 0 < r) (hr : r < 1 / 16) {V : Set ProjectivePlane}
    (hV : IsOpen V) (hVa : ∀ p, share 0 p = share 1 p → share 2 p ≤ a → p ∈ V) :
    ∃ σ : ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane,
      (∃ r : (Fin 3 → ℝ) → Fin 3 → ℝ,
        ∀ p, σ p = monomial (Equiv.refl _) (r fun j => share j p) p) ∧
      (∀ p, share 0 p = share 1 p → share 2 p ≤ a → σ p = p) ∧
      (∀ p, r ^ 2 < (1 / 2 - share 1 p) ^ 2 + share 2 p → σ p = p) ∧
      ∀ p, (1 / 2 - share 1 p) ^ 2 + share 2 p ≤ (r / 2) ^ 2 → σ p ∈ V := by
  have hc : Continuous fun p : ProjectivePlane => max |(spot p).1| ((spot p).2 - a) :=
    (continuous_fst.comp contMDiff_spot.continuous).abs.max
      ((continuous_snd.comp contMDiff_spot.continuous).sub continuous_const)
  obtain ⟨η, hη, hηV⟩ := hV.isClosed_compl.isCompact.exists_forall_le' hc.continuousOn (a := 0)
    fun p hp => by
      by_contra h
      obtain ⟨h1, h2⟩ := max_le_iff.1 (not_lt.1 h)
      have h3 : (share 1 p - share 0 p) / 2 = 0 := abs_nonpos_iff.1 h1
      exact hp (hVa p (by linarith) (sub_nonpos.1 h2))
  obtain ⟨σ₀, h1, h2, h3⟩ := exists_endSqueeze ha hr0 hr (half_pos hη)
  obtain ⟨σ₁, h4, h5, h6, h7⟩ := exists_sideSqueeze hr0 hr (half_pos hη) (Or.inl rfl)
  obtain ⟨σ₂, h8, h9, h10, h11⟩ := exists_sideSqueeze hr0 hr (half_pos hη) (Or.inr rfl)
  have h0 (p : ProjectivePlane) : 1 / 2 - share 1 p = share 2 p / 2 - (spot p).1 := by
    rw [← piece_spot p 1, piece_one]
    show 1 / 2 - ((1 - share 2 p) / 2 + (spot p).1) = _
    ring
  refine ⟨(σ₀.trans σ₁).trans σ₂, h8.comp (h4.comp h1), fun p hp hpa => ?_, fun p hp => ?_,
    fun p hp => ?_⟩
  · have h12 : (spot p).1 = 0 := by
      show (share 1 p - share 0 p) / 2 = 0
      rw [hp, sub_self, zero_div]
    show σ₂ (σ₁ (σ₀ p)) = p
    rw [h2 p (Or.inl hpa), h6 p (Or.inl (by simp [h12])), h10 p (Or.inl (by simp [h12]))]
  · have h12 : ¬Small r (spot p) := by
      rintro ⟨h12, h13⟩
      have h14 := abs_lt.1 h12
      have h15 := abs_lt.1 h13
      change -(3 / 8 * r ^ 2) < share 2 p ∧ share 2 p < 3 / 8 * r ^ 2 at h15
      rw [h0] at hp
      have h16 : (share 2 p / 2 - (spot p).1) ^ 2 ≤ (3 / 4 * r) ^ 2 :=
        sq_le_sq' (by nlinarith) (by nlinarith)
      nlinarith
    show σ₂ (σ₁ (σ₀ p)) = p
    rw [h2 p (Or.inr h12), h6 p (Or.inr h12), h10 p (Or.inr h12)]
  · rw [h0] at hp
    have h12 := share_nonneg 2 p
    have h13 := abs_le.1 (abs_le_of_sq_le_sq (show (share 2 p / 2 - (spot p).1) ^ 2 ≤ (r / 2) ^ 2 by
      linarith) (by linarith))
    have h14 : share 2 p ≤ r ^ 2 / 4 := by nlinarith [sq_nonneg (share 2 p / 2 - (spot p).1)]
    have h15 : |(spot p).1| ≤ 9 / 16 * r := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    obtain ⟨h16, h17, h18⟩ := h3 p h15 h14
    rw [← h16] at h15
    have h19 : |(spot (σ₂ (σ₁ (σ₀ p)))).1| ≤ η / 2 := by
      obtain ⟨h19, h20⟩ := abs_le.1 h15
      rcases le_total 0 (spot (σ₀ p)).1 with h21 | h21
      · have h22 := h7 (σ₀ p) (by rwa [one_mul]) (by rwa [one_mul]) h18
        rw [one_mul] at h22
        rw [h10 _ (Or.inl (by linarith [h22.1])), abs_of_nonneg h22.1]
        exact h22.2
      · rw [h6 _ (Or.inl (by rwa [one_mul]))]
        have h22 := h11 (σ₀ p) (by linarith) (by linarith) h18
        rw [neg_one_mul] at h22
        rw [← abs_neg, abs_of_nonneg h22.1]
        exact h22.2
    by_contra h20
    have h21 := hηV _ h20
    have h22 : (spot (σ₂ (σ₁ (σ₀ p)))).2 = share 2 (σ₀ p) := (h9 _).trans (h5 _)
    refine h21.not_gt (max_lt (h19.trans_lt (by linarith)) ?_)
    show (spot (σ₂ (σ₁ (σ₀ p)))).2 - a < η
    rw [h22]
    linarith

end FurtherProofs.InstantonKnot.Circuit
