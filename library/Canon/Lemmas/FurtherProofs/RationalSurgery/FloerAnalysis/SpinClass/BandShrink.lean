/-
Small rectangles of bands about finitely many points.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.BandTwist

/-!
# Small rectangles

A band may be made lower without changing its parametrisation.  Rectangles of small width about
two angles of one circle are equal or disjoint, and rectangles of small width and height are in
given open sets about their centres.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.Bands.exists_shrink`
* `FloerAnalysis.SpinClass.LowerFlow.Bands.openRect_eq_of_isAngle`
* `FloerAnalysis.SpinClass.LowerFlow.Bands.eventually_disjoint_rect`
* `FloerAnalysis.SpinClass.LowerFlow.Bands.eventually_rect_subset`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow.Bands

open _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : Bands F L)

omit [T2Space M] in
/-- **Lower bands.** -/
theorem exists_shrink {e : ℝ} (he : 0 < e) :
    ∃ B' : Bands F L, B'.R = B.R ∧ B'.o = B.o ∧ (∀ i, B'.band i ⊆ B.band i) ∧ ∀ i, B'.ε i ≤ e := by
  have hle : ∀ i, min (B.ε i) e ≤ B.ε i := fun i => min_le_left _ _
  have hsub : ∀ i, F.band i (B.R i) (min (B.ε i) e) ⊆ F.band i (B.R i) (B.ε i) := fun i =>
    image_mono (prod_mono (Icc_subset_Icc (neg_le_neg (hle i)) (hle i)) le_rfl)
  exact ⟨⟨B.R, fun i => min (B.ε i) e, B.o, B.isRadius, fun i => lt_min (B.ε_pos i) he,
    fun i => (hle i).trans (B.ε_le i), fun i δ θ h => B.crossing i δ θ (h.trans (hle i)),
    fun i δ θ δ' θ' h h' => B.inj i δ θ δ' θ' (h.trans (hle i)) (h'.trans (hle i)), B.o_eq,
    fun i Y h h' => B.det_pos i Y (h.trans (hle i)) h',
    fun i j hij => (B.disjoint hij).mono (hsub i) (hsub j)⟩, rfl, rfl, hsub,
    fun i => min_le_right _ _⟩

omit [T2Space M] in
/-- Rectangles about one angle are equal. -/
theorem openRect_eq_of_isAngle (i : Fin g) {a b : ℝ} (h : IsAngle a b) (η : ℝ) :
    B.openRect i b η = B.openRect i a η := by
  obtain ⟨n, rfl⟩ := h
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨δ, t⟩, ⟨hδ, ht⟩, rfl⟩
    exact ⟨(δ, t + ((-n : ℤ) : ℝ) * (2 * π)),
      ⟨hδ, by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩,
      F.annulus_add_int i δ t (-n)⟩
  · rintro _ ⟨⟨δ, t⟩, ⟨hδ, ht⟩, rfl⟩
    exact ⟨(δ, t + (n : ℝ) * (2 * π)), ⟨hδ, by linarith [ht.1], by linarith [ht.2]⟩,
      F.annulus_add_int i δ t n⟩

omit [T2Space M] in
/-- **Narrow rectangles about two points are disjoint.** -/
theorem eventually_disjoint_rect (i : Fin g) {a b : ℝ} (h : ¬IsAngle a b) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      Disjoint (F.rect i (B.R i) (B.ε i) a η) (F.rect i (B.R i) (B.ε i) b η) := by
  set x := (b - a) / (2 * π) with hx
  set m := min (Int.fract x) (1 - Int.fract x)
  have hfp : 0 < Int.fract x := (Int.fract_nonneg x).lt_of_ne fun e =>
    not_isInt_of_not_isAngle h ⌊x⌋ (by
      rw [← hx]
      linarith [Int.fract_add_floor x])
  have hm : 0 < m := lt_min hfp (by linarith [Int.fract_lt_one x])
  filter_upwards [Ioo_mem_nhdsGT (mul_pos Real.pi_pos hm)] with η hη
  rw [disjoint_left]
  rintro _ ⟨⟨δ, t⟩, ⟨hδ, ht⟩, rfl⟩ ⟨⟨δ', t'⟩, ⟨hδ', ht'⟩, e⟩
  obtain ⟨-, n, hn⟩ := B.eq_of_param i (p := (δ', t')) (p' := (δ, t)) ⟨hδ', mem_univ _⟩
    ⟨hδ, mem_univ _⟩ e
  simp only at hn
  have hkey : |x + n| * (2 * π) < m * (2 * π) := by
    rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos, hx, add_mul,
      div_mul_cancel₀ _ Real.two_pi_pos.ne', abs_lt]
    constructor <;> nlinarith [ht.1, ht.2, ht'.1, ht'.2, hη.1, hη.2]
  have hlt := lt_of_mul_lt_mul_right hkey Real.two_pi_pos.le
  have hdec : x + n = Int.fract x + ((⌊x⌋ + n : ℤ) : ℝ) := by
    push_cast
    linarith [Int.fract_add_floor x]
  rw [hdec] at hlt
  rcases le_or_gt 0 (⌊x⌋ + n) with hk | hk
  · have hk' : (0 : ℝ) ≤ ((⌊x⌋ + n : ℤ) : ℝ) := by exact_mod_cast hk
    rw [abs_of_nonneg (by linarith)] at hlt
    linarith [min_le_left (Int.fract x) (1 - Int.fract x)]
  · have hk' : ((⌊x⌋ + n : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show ⌊x⌋ + n ≤ -1 by omega)
    rw [abs_of_nonpos (by linarith [Int.fract_lt_one x])] at hlt
    linarith [min_le_right (Int.fract x) (1 - Int.fract x)]

/-- **Small rectangles are near their centres.** -/
theorem eventually_rect_subset (i : Fin g) {θ : ℝ} {W : Set M} (hW : IsOpen W)
    (hθ : B.param i (0, θ) ∈ W) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ δ t, |δ| ≤ r → |t - θ| ≤ r → B.param i (δ, t) ∈ W := by
  have hc : ContinuousAt (B.param i) (0, θ) := (B.continuousOn_param i).continuousAt
    (prod_mem_nhds (Icc_mem_nhds (by linarith [B.ε_pos i]) (B.ε_pos i)) univ_mem)
  obtain ⟨ρ, hρ, hρW⟩ := Metric.eventually_nhds_iff.1 (hc.eventually_mem (hW.mem_nhds hθ))
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr δ t hδ ht
  refine hρW (y := (δ, t)) ?_
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
  exact max_lt (hδ.trans_lt hr.2) (ht.trans_lt hr.2)

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow.Bands
