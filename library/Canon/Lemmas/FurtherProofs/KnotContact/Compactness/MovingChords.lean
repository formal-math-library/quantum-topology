/-
Converging chords are nondegenerate with common constants.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Isoperimetric
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.MovingCones

/-!
# Converging chords

## Main result

* `KnotContact.Compactness.exists_eventually_isControlled`: chords of converging conical sets that
  converge to a nondegenerate chord are nondegenerate with common constants.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact.Compactness

/-- Where the form `p dq` is small the lines determine the points of a conical set. -/
theorem norm_sub_le_of_abs_inner_le {x y : Phase} {C : ℝ} (hx : ‖x.2‖ = 1) (hy : ‖y.2‖ = 1)
    (h : |⟪y.1 - x.1, y.2⟫| ≤ C * ‖y - x‖ ^ 2) (hC : C * ‖y - x‖ ≤ 1 / 2) :
    ‖y - x‖ ≤ 2 * (1 + 2 * ‖x.1‖) * ‖orientedLine y - orientedLine x‖ := by
  set a := orientedLine y - orientedLine x with ha
  have h1 : y.1 - x.1 = a.1 +
      (⟪y.1 - x.1, y.2⟫ • y.2 + ⟪x.1, y.2 - x.2⟫ • y.2 + ⟪x.1, x.2⟫ • (y.2 - x.2)) := by
    simp only [ha, orientedLine, hx, hy, inv_one, one_smul, Prod.fst_sub, inner_sub_left,
      inner_sub_right]
    module
  have h2 : y.2 - x.2 = a.2 := by simp [ha, orientedLine, hx, hy]
  have h3 : ‖a.1‖ ≤ ‖a‖ := _root_.norm_fst_le a
  have h4 : ‖a.2‖ ≤ ‖a‖ := _root_.norm_snd_le a
  have h5 : ‖y.1 - x.1‖ ≤ (1 + 2 * ‖x.1‖) * ‖a‖ + 1 / 2 * ‖y - x‖ := by
    rw [h1]
    refine (norm_add_le _ _).trans ((add_le_add h3 (norm_add₃_le ..)).trans ?_)
    simp only [norm_smul, hy, mul_one]
    have h6 : ‖⟪x.1, y.2 - x.2⟫‖ ≤ ‖x.1‖ * ‖a‖ :=
      (norm_inner_le_norm _ _).trans (by rw [h2]; gcongr)
    have h7 : ‖⟪x.1, x.2⟫‖ * ‖y.2 - x.2‖ ≤ ‖x.1‖ * ‖a‖ := by
      rw [h2]
      gcongr
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hx, mul_one])
    have h8 : C * ‖y - x‖ ^ 2 ≤ 1 / 2 * ‖y - x‖ := by
      rw [sq, ← mul_assoc]
      gcongr
    rw [Real.norm_eq_abs ⟪y.1 - x.1, y.2⟫]
    linarith
  have h6 : ‖y - x‖ ≤ (1 + 2 * ‖x.1‖) * ‖a‖ + 1 / 2 * ‖y - x‖ := by
    refine max_le h5 ?_
    rw [Prod.snd_sub, h2]
    nlinarith [norm_nonneg x.1, norm_nonneg a, norm_nonneg (y - x)]
  linarith

/-- The change of the position on the line. -/
theorem abs_position_sub_le {x y : Phase} (hx : ‖x.2‖ = 1) (hy : ‖y.2‖ = 1) :
    |⟪y.1 - (orientedLine x).1, y.2⟫ - ⟪x.1, x.2⟫| ≤
      |⟪y.1 - x.1, y.2⟫| + ‖x.1‖ * ‖y - x‖ ^ 2 := by
  have h1 : ⟪y.1 - (orientedLine x).1, y.2⟫ - ⟪x.1, x.2⟫ =
      ⟪y.1 - x.1, y.2⟫ - ⟪x.1, x.2⟫ * (‖y.2 - x.2‖ ^ 2 / 2) := by
    rw [norm_sub_sq_real, hx, hy, real_inner_comm x.2 y.2]
    simp only [orientedLine, hx, inv_one, one_smul, inner_sub_left, real_inner_smul_left]
    ring
  have h2 : ‖y.2 - x.2‖ ≤ ‖y - x‖ := _root_.norm_snd_le (y - x)
  have h3 : |⟪x.1, x.2⟫| ≤ ‖x.1‖ := (abs_real_inner_le_norm _ _).trans_eq (by rw [hx, mul_one])
  rw [h1]
  refine (abs_sub _ _).trans (add_le_add_right ?_ _)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖y.2 - x.2‖ ^ 2 / 2)]
  gcongr
  exact (half_le_self (by positivity)).trans (by gcongr)

/-- The distance from a unit covector after scaling. -/
theorem norm_scaleFibre_inv_norm_sub_le {x y : Phase} (hx : ‖x.2‖ = 1) (hy : y.2 ≠ 0) :
    ‖scaleFibre ‖y.2‖⁻¹ y - x‖ ≤ 2 * relDist y x := by
  have hy0 : 0 < ‖y.2‖ := norm_pos_iff.2 hy
  have h1 : relDist y x = ‖y.1 - x.1‖ + ‖y.2 - x.2‖ := by rw [relDist, hx, inv_one, one_mul]
  have h2 : ‖‖y.2‖⁻¹ • y.2 - y.2‖ = |‖x.2‖ - ‖y.2‖| := by
    nth_rw 3 [← one_smul ℝ y.2]
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, hx, ← abs_of_pos hy0, ← abs_mul, abs_of_pos hy0,
      sub_mul, inv_mul_cancel₀ hy0.ne', one_mul]
  have h3 := abs_norm_sub_norm_le x.2 y.2
  rw [norm_sub_rev x.2] at h3
  have h4 := norm_sub_le_norm_sub_add_norm_sub (‖y.2‖⁻¹ • y.2) y.2 x.2
  rw [h1]
  refine max_le (?_ : ‖y.1 - x.1‖ ≤ _) (?_ : ‖‖y.2‖⁻¹ • y.2 - x.2‖ ≤ _)
  · linarith [norm_nonneg (y.1 - x.1), norm_nonneg (y.2 - x.2)]
  · linarith [norm_nonneg (y.1 - x.1)]

section Points

variable {L : ℕ → Set Phase} {x : ℕ → Phase} {L₀ : Set Phase} {x₀ : Phase}
  (h : ConeTendsto L x L₀ x₀) (hx : ∀ n, ‖(x n).2‖ = 1) (hlim : Tendsto x atTop (𝓝 x₀))

include h hx hlim

/-- The lines determine the points of converging conical sets and their positions up to a common
factor. -/
theorem ConeTendsto.exists_forall : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ᶠ n in atTop, ∀ y ∈ L n,
    ‖y.2‖ = 1 → ‖y - x n‖ ≤ r → ‖y - x n‖ ≤ C * ‖orientedLine y - orientedLine (x n)‖ ∧
      |⟪y.1 - (orientedLine (x n)).1, y.2⟫ - ⟪(x n).1, (x n).2⟫| ≤
        C * ‖orientedLine y - orientedLine (x n)‖ ^ 2 := by
  obtain ⟨C₀, r, hr, h₀⟩ := h.inner_le
  set M := ‖x₀.1‖ + 1 with hM
  set C := |C₀| with hC
  set K := 2 * (1 + 2 * M) with hK
  refine ⟨K + (C + M) * K ^ 2, min r (1 / (2 * (C + 1))), by positivity, by positivity, ?_⟩
  filter_upwards [h₀, hlim.fst_nhds.norm.eventually_le_const (lt_add_one _)]
    with n h₀ hxM y hy hy1 hyr
  have h1 := (h₀ y hy (hyr.trans (min_le_left _ _))).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C₀) (sq_nonneg _))
  have h2 := (le_div_iff₀ (by positivity)).1 (hyr.trans (min_le_right _ _))
  have h3 : ‖y - x n‖ ≤ K * ‖orientedLine y - orientedLine (x n)‖ := by
    refine (norm_sub_le_of_abs_inner_le (hx n) hy1 h1 ?_).trans (by rw [hK]; gcongr)
    linarith [norm_nonneg (y - x n)]
  have h4 := abs_position_sub_le (hx n) hy1
  set N := ‖orientedLine y - orientedLine (x n)‖
  have h5 : (C + M) * ‖y - x n‖ ^ 2 ≤ (C + M) * (K * N) ^ 2 := by gcongr
  constructor
  · refine h3.trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have h6 : ‖(x n).1‖ * ‖y - x n‖ ^ 2 ≤ M * ‖y - x n‖ ^ 2 := by gcongr
    have h7 : 0 ≤ K * N ^ 2 := by positivity
    linarith

/-- The lines through the points of converging conical sets converge with their tangent spaces. -/
theorem ConeTendsto.exists_line (hx₀ : x₀.2 ≠ 0) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ y ∈ L n, ‖y.2‖ = 1 → ‖y - x n‖ ≤ r → ∃ z ∈ L₀, ‖z - x₀‖ ≤ δ ∧
      ‖orientedLine y - orientedLine (x n) - (orientedLine z - orientedLine x₀)‖ ≤
        κ * ‖orientedLine y - orientedLine (x n)‖ := by
  obtain ⟨C, r₁, hC, hr₁, h₁⟩ := h.exists_forall hx hlim
  set D := fderiv ℝ orientedLine x₀
  obtain ⟨κ', hκ', hκ'1, hκ'2⟩ : ∃ κ' > 0, κ' ≤ 1 ∧ κ' * ((3 + ‖D‖) * (C + 1)) ≤ κ :=
    ⟨min 1 (κ / ((3 + ‖D‖) * (C + 1))), by positivity, min_le_left _ _,
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  have h2 := ((contDiffAt_orientedLine hx₀).hasStrictFDerivAt (by simp)).isLittleO.def hκ'
  rw [nhds_prod_eq, eventually_prod_self_iff'] at h2
  obtain ⟨t, ht, h2⟩ := h2
  obtain ⟨ρ, hρ, hρt⟩ := Metric.mem_nhds_iff.1 ht
  obtain ⟨r₂, hr₂, h₃⟩ := h.near κ' hκ'
  refine ⟨min (min r₁ r₂) (min (δ / 2) (ρ / 4)), by positivity, ?_⟩
  filter_upwards [h₁, h₃, hlim.eventually (ball_mem_nhds x₀ (by positivity : 0 < ρ / 4))]
    with n h₁ h₃ hxr y hy hy1 hyr
  simp only [le_min_iff] at hyr
  obtain ⟨⟨hyr₁, hyr₂⟩, hyδ, hyρ⟩ := hyr
  obtain ⟨z, hz, hzy⟩ := h₃ y hy hyr₂
  have h4 := (h₁ y hy hy1 hyr₁).1
  rw [dist_eq_norm] at hxr
  set N := ‖y - x n‖
  have hN : 0 ≤ N := norm_nonneg _
  have h5 : ‖z - x₀‖ ≤ 2 * N := by
    have h6 := norm_le_norm_add_norm_sub (y - x n) (z - x₀)
    nlinarith
  refine ⟨z, hz, by linarith, ?_⟩
  have hm {a : Phase} (ha : ‖a - x₀‖ < ρ) : a ∈ t := hρt (by rwa [mem_ball, dist_eq_norm])
  have h6 : ‖orientedLine y - orientedLine (x n) - D (y - x n)‖ ≤ κ' * N :=
    h2 y (hm (by linarith [norm_sub_le_norm_sub_add_norm_sub y (x n) x₀])) (x n)
      (hm (by linarith))
  have h7 : ‖orientedLine z - orientedLine x₀ - D (z - x₀)‖ ≤ κ' * (2 * N) :=
    (h2 z (hm (by linarith)) x₀ (mem_of_mem_nhds ht)).trans (by gcongr)
  have h8 : ‖D (y - x n - (z - x₀))‖ ≤ ‖D‖ * (κ' * N) :=
    (D.le_opNorm _).trans (by gcongr)
  have h9 : orientedLine y - orientedLine (x n) - (orientedLine z - orientedLine x₀) =
      (orientedLine y - orientedLine (x n) - D (y - x n)) -
        (orientedLine z - orientedLine x₀ - D (z - x₀)) + D (y - x n - (z - x₀)) := by
    rw [map_sub D (y - x n)]
    abel
  rw [h9]
  refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
  calc _ ≤ κ' * (3 + ‖D‖) * N := by linarith
    _ ≤ κ' * (3 + ‖D‖) * ((C + 1) * ‖orientedLine y - orientedLine (x n)‖) := by
      gcongr
      exact h4.trans (by gcongr; linarith)
    _ ≤ _ := by
      rw [← mul_assoc, mul_assoc κ']
      gcongr

end Points

/-- The line of a chord is that of its end. -/
private theorem orientedLine_reebFlow {x : Phase} (hx : ‖x.2‖ = 1) (τ : ℝ) :
    orientedLine (reebFlow τ x) = orientedLine x := by
  have h1 : ⟪x.2, x.2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  refine Prod.ext ?_ rfl
  simp only [orientedLine, reebFlow, hx, inv_one, one_smul, inner_add_left, real_inner_smul_left,
    h1]
  module

/-- The ends of converging chords converge. -/
theorem Chord.tendsto_finish {L : ℕ → Set Phase} {L₀ : Set Phase} {c₀ : Chord L₀}
    {c : ∀ n, Chord (L n)} (hstart : Tendsto (fun n => (c n).start) atTop (𝓝 c₀.start))
    (hlength : Tendsto (fun n => (c n).length) atTop (𝓝 c₀.length)) :
    Tendsto (fun n => reebFlow (c n).length (c n).start) atTop
      (𝓝 (reebFlow c₀.length c₀.start)) :=
  (hstart.fst_nhds.add (hlength.smul hstart.snd_nhds)).prodMk_nhds hstart.snd_nhds

private theorem norm_sub_le_of_near {a b l a₀ b₀ l₀ : Phase} {C κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1)
    (hC : κ + 2 * (|C| * κ) = 1 / 2) (h₁ : ‖a - l - (a₀ - l₀)‖ ≤ κ * ‖a - l‖)
    (h₂ : ‖b - l - (b₀ - l₀)‖ ≤ κ * ‖b - l‖) (h₀ : ‖a₀ - l₀‖ ≤ C * ‖a₀ - b₀‖) :
    ‖a - l‖ ≤ 4 * |C| * ‖a - b‖ := by
  have h3 : ‖b - l‖ ≤ ‖a - b‖ + ‖a - l‖ := by
    rw [norm_sub_rev a b]
    exact norm_sub_le_norm_sub_add_norm_sub b a l
  have h4 : ‖a₀ - b₀‖ ≤ ‖a - b‖ + κ * (2 * ‖a - l‖ + ‖a - b‖) := by
    have h5 : a₀ - b₀ = a - b - (a - l - (a₀ - l₀)) + (b - l - (b₀ - l₀)) := by abel
    have h6 := mul_le_mul_of_nonneg_left h3 hκ0
    rw [h5]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    linarith
  have h5 := h₀.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left h4 (abs_nonneg C)))
  have h6 := norm_le_norm_add_norm_sub' (a - l) (a₀ - l₀)
  have h7 : |C| * κ * ‖a - b‖ ≤ |C| * 1 * ‖a - b‖ := by gcongr
  have h8 : (κ + 2 * (|C| * κ)) * ‖a - l‖ = 1 / 2 * ‖a - l‖ := by rw [hC]
  linarith

/-- **Converging chords are nondegenerate with common constants** if their limit is
nondegenerate. -/
theorem exists_eventually_isControlled {L : ℕ → Set Phase} {L₀ : Set Phase}
    (hL : ∀ᶠ n in atTop, IsLagrangianCone (L n)) {c₀ : Chord L₀} (hc₀ : c₀.IsNondegenerate)
    {c : ∀ n, Chord (L n)} (hstart : Tendsto (fun n => (c n).start) atTop (𝓝 c₀.start))
    (hlength : Tendsto (fun n => (c n).length) atTop (𝓝 c₀.length))
    (h₁ : ConeTendsto L (fun n => (c n).start) L₀ c₀.start)
    (h₂ : ConeTendsto L (fun n => reebFlow (c n).length (c n).start) L₀
      (reebFlow c₀.length c₀.start)) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ᶠ n in atTop, (c n).IsControlled C ε := by
  have hfinish := Chord.tendsto_finish hstart hlength
  have hn (n : ℕ) := (c n).norm_start
  have hn₀ : c₀.start.2 ≠ 0 := norm_ne_zero_iff.1 (c₀.norm_start ▸ one_ne_zero)
  obtain ⟨C₀, ε₀, hε₀, h₀⟩ := hc₀
  obtain ⟨κ, hκ, hκ1, hκC⟩ : ∃ κ > 0, κ ≤ 1 ∧ κ + 2 * (|C₀| * κ) = 1 / 2 := by
    refine ⟨1 / (2 * (1 + 2 * |C₀|)), by positivity, ?_, by field_simp⟩
    rw [div_le_one (by positivity)]
    linarith [abs_nonneg C₀]
  obtain ⟨C₁, r₁, hC₁, hr₁, g₁⟩ := h₁.exists_forall hn hstart
  obtain ⟨C₂, r₂, hC₂, hr₂, g₂⟩ := h₂.exists_forall hn hfinish
  obtain ⟨r₃, hr₃, g₃⟩ := h₁.exists_line hn hstart hn₀ hκ (half_pos hε₀)
  obtain ⟨r₄, hr₄, g₄⟩ := h₂.exists_line hn hfinish hn₀ hκ (half_pos hε₀)
  set M := ‖c₀.start.1‖ + c₀.length + 1
  have hM : 0 ≤ M := by have := c₀.length_pos; positivity
  set C := M + 4 * |C₀| + C₁ + C₂ with hC
  have hC₀ := abs_nonneg C₀
  obtain ⟨ε, hε, ⟨hε₁, hε₂⟩, hε₃, hε₄⟩ :
      ∃ ε > 0, (2 * ε ≤ r₁ ∧ 2 * ε ≤ r₂) ∧ 2 * ε ≤ r₃ ∧ 2 * ε ≤ r₄ := by
    refine ⟨min (min r₁ r₂) (min r₃ r₄) / 2, by positivity, ?_⟩
    rw [mul_div_cancel₀ _ two_ne_zero, ← le_min_iff, ← le_min_iff, ← le_min_iff]
  refine ⟨C, ε, by positivity, by positivity, ?_⟩
  filter_upwards [hL, g₁, g₂, g₃, g₄,
    (hstart.fst_nhds.norm.add hlength).eventually_le_const (lt_add_one _)]
    with n hL g₁ g₂ g₃ g₄ hM
  have hu {y x : Phase} (hy : y ∈ L n) (hyx : relDist y x ≤ ε) (hx : ‖x.2‖ = 1) :
      scaleFibre ‖y.2‖⁻¹ y ∈ L n ∧ ‖(scaleFibre ‖y.2‖⁻¹ y).2‖ = 1 ∧
        ‖scaleFibre ‖y.2‖⁻¹ y - x‖ ≤ 2 * ε ∧
          orientedLine (scaleFibre ‖y.2‖⁻¹ y) = orientedLine y := by
    have hy0 : y.2 ≠ 0 := hL.subset hy
    have hy1 := inv_pos.2 (norm_pos_iff.2 hy0)
    refine ⟨hL.scale_mem y hy _ hy1, ?_, ?_, orientedLine_scaleFibre hy1 y⟩
    · rw [scaleFibre, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
    · exact (norm_scaleFibre_inv_norm_sub_le hx hy0).trans (by gcongr)
  have hst {x : Phase} (hx : ‖x.2‖ = 1) {C' r : ℝ} (hC' : C' ≤ C) (hr : 2 * ε ≤ r)
      (g : ∀ y ∈ L n, ‖y.2‖ = 1 → ‖y - x‖ ≤ r →
        ‖y - x‖ ≤ C' * ‖orientedLine y - orientedLine x‖ ∧
          |⟪y.1 - (orientedLine x).1, y.2⟫ - ⟪x.1, x.2⟫| ≤
            C' * ‖orientedLine y - orientedLine x‖ ^ 2) :
      IsStationaryAt (L n) x C ε := fun y hy hyε => by
    obtain ⟨k₁, k₂, k₃, k₄⟩ := hu hy hyε hx
    have k₅ := (g _ k₁ k₂ (k₃.trans hr)).2
    rw [k₄] at k₅
    rw [hx, inv_one, one_smul]
    exact k₅.trans (by gcongr)
  refine ⟨by linarith, fun y hy w hw hyε hwε => ?_, hst (hn n) (by linarith) hε₁ g₁,
    hst (hn n) (by linarith) hε₂ g₂⟩
  obtain ⟨k₁, k₂, k₃, k₄⟩ := hu hy hyε (hn n)
  obtain ⟨l₁, l₂, l₃, l₄⟩ := hu hw hwε (hn n)
  obtain ⟨z, hz, hzε, hzy⟩ := g₃ _ k₁ k₂ (k₃.trans hε₃)
  obtain ⟨v, hv, hvε, hvw⟩ := g₄ _ l₁ l₂ (l₃.trans hε₄)
  have hrel {x y : Phase} (h : ‖y - x‖ ≤ ε₀ / 2) (hx : ‖x.2‖ = 1) : relDist y x ≤ ε₀ := by
    have h1 := (_root_.norm_fst_le (y - x)).trans h
    have h2 := (_root_.norm_snd_le (y - x)).trans h
    rw [Prod.fst_sub] at h1
    rw [Prod.snd_sub] at h2
    rw [relDist, hx, inv_one, one_mul]
    linarith
  have h3 := h₀ z hz v hv (hrel hzε c₀.norm_start) (hrel hvε c₀.norm_start)
  rw [k₄] at hzy
  rw [l₄, orientedLine_reebFlow (hn n), orientedLine_reebFlow c₀.norm_start] at hvw
  exact (norm_sub_le_of_near hκ.le hκ1 hκC hzy hvw h3).trans (by gcongr; linarith)

end KnotContact.Compactness
