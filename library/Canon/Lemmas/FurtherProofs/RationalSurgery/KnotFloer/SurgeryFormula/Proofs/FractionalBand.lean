/-
The curve of a fractional slope on the surface of a tube frame from its strands in the band.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.FractionalProfile
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TubeFrame
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.WindingSlope
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.FractionalStrands

/-!
# Curves of fractional slope on a tube frame

On a tube frame strands in the levels of the band of the meridian, of any shape between the slots
beside the radius of the longitude at the two sides, give a curve of the surface: in the middle
of the band it is the strands, and beyond it is read at the angles of the torus, which it reaches
inside the gap about the longitude that carries no lower circle.  So its crossings with the lower
circles in the band are the solutions of `L j θ = x` for their levels `x`, and they are transverse
where the strands have non-zero slope.

## Main definitions

* `KnotFloer.SurgeryFormula.IsBandStrands`: the strands.
* `KnotFloer.SurgeryFormula.angleStrands`: the torus angles along them.
* `KnotFloer.SurgeryFormula.IsSlotGap`: how near the slots must be to the longitude.
* `KnotFloer.SurgeryFormula.IsFractionalCurve`: the curve.

## Main results

* `KnotFloer.SurgeryFormula.exists_isSlotGap`.
* `KnotFloer.SurgeryFormula.exists_isFractionalCurve`.
* `KnotFloer.SurgeryFormula.IsFractionalCurve.band_mem_iff`: its points in the band.
* `KnotFloer.SurgeryFormula.IsFractionalCurve.band_mem_lower_iff`: its crossings there.
* `KnotFloer.SurgeryFormula.IsFractionalCurve.im_conj_velocity_ne_zero`: transversality there.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
open HeegaardFloer (velocity)
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- A cutoff: `1` for `|θ| ≤ r` and `0` for `R ≤ |θ|`. -/
def heightCutoff (r R θ : ℝ) : ℝ :=
  Real.smoothStep (-R) (-r) θ * (1 - Real.smoothStep r R θ)

/-- The cutoff is smooth. -/
theorem contDiff_heightCutoff (r R : ℝ) : ContDiff ℝ ∞ (heightCutoff r R) :=
  (Real.contDiff_smoothStep _ _).mul (contDiff_const.sub (Real.contDiff_smoothStep _ _))

/-- The cutoff lies between zero and one. -/
theorem heightCutoff_mem (r R θ : ℝ) : heightCutoff r R θ ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 (Real.smoothTransition.le_one _)),
    mul_le_one₀ (Real.smoothTransition.le_one _) (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (sub_le_self _ (Real.smoothTransition.nonneg _))⟩

/-- It is one inside. -/
theorem heightCutoff_of_le {r R θ : ℝ} (hrR : r < R) (h : |θ| ≤ r) : heightCutoff r R θ = 1 := by
  rw [heightCutoff, Real.smoothStep_of_ge (by linarith) (abs_le.1 h).1,
    Real.smoothStep_of_le hrR (abs_le.1 h).2, sub_zero, one_mul]

/-- It is zero outside. -/
theorem heightCutoff_of_ge {r R θ : ℝ} (hrR : r < R) (h : R ≤ |θ|) : heightCutoff r R θ = 0 := by
  rcases le_abs'.1 h with h' | h'
  · rw [heightCutoff, Real.smoothStep_of_le (by linarith) h', zero_mul]
  · rw [heightCutoff, Real.smoothStep_of_ge hrR h', sub_self, mul_zero]

/-- The height, cut off inside the band. -/
def clampedHeight (θ : ℝ) : ℝ :=
  θ * heightCutoff (7 / 8) (15 / 16) θ

/-- The cut off height stays in the band. -/
theorem abs_clampedHeight_lt (θ : ℝ) : |clampedHeight θ| < 1 := by
  rcases lt_or_ge |θ| (15 / 16 : ℝ) with h | h
  · rw [clampedHeight, abs_mul, abs_of_nonneg (heightCutoff_mem _ _ θ).1]
    calc |θ| * heightCutoff (7 / 8) (15 / 16) θ ≤ |θ| * 1 :=
          mul_le_mul_of_nonneg_left (heightCutoff_mem _ _ θ).2 (abs_nonneg θ)
      _ < 1 := by linarith
  · rw [clampedHeight, heightCutoff_of_ge (by norm_num) h, mul_zero, abs_zero]
    exact one_pos

/-- *Band strands of slope `N / q`* at the base `b`: levels along the heights of the band,
increasing in the index, in the slots for `3 / 4 ≤ |θ|`, with the shift `N` from left to right. -/
structure IsBandStrands (q : ℕ) (N : ℤ) (ε b : ℝ) (L : ℤ → ℝ → ℝ) : Prop where
  pos : 0 < q
  coprime : IsCoprime (q : ℤ) N
  contDiff : ∀ j, ContDiff ℝ ∞ (L j)
  add_q : ∀ j θ, L (j + q) θ = L j θ + 2 * π
  strictMono : ∀ θ, StrictMono fun j => L j θ
  left : ∀ j θ, θ ≤ -(3 / 4) → L j θ = b + slotLevel q ε j
  right : ∀ j θ, 3 / 4 ≤ θ → L j θ = b + slotLevel q ε (j - N)

/-- Band strands of several turns apart. -/
theorem IsBandStrands.add_mul {q : ℕ} {N : ℤ} {ε b : ℝ} {L : ℤ → ℝ → ℝ}
    (hL : IsBandStrands q N ε b L) (j k : ℤ) (θ : ℝ) :
    L (j + k * q) θ = L j θ + k * (2 * π) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  have hp : Periodic (fun i : ℤ => L i θ - i * (2 * π / q)) (q : ℤ) := fun i => by
    simp only [hL.add_q]
    push_cast
    field_simp
    ring
  have e : L (j + k * q) θ - ((j + k * q : ℤ) : ℝ) * (2 * π / q) = L j θ - j * (2 * π / q) :=
    hp.int_mul k j
  have h2 : (q : ℝ) * (2 * π / q) = 2 * π := mul_div_cancel₀ _ hq
  push_cast at e
  linear_combination e + (k : ℝ) * h2

/-- The torus angles along band strands: those of the levels, moved to the levels themselves
towards the sides. -/
def angleStrands (σ : ℝ × ℝ → ℝ) (L : ℤ → ℝ → ℝ) (j : ℤ) (θ : ℝ) : ℝ :=
  heightCutoff (13 / 16) (7 / 8) θ * σ (L j θ, clampedHeight θ) +
    (1 - heightCutoff (13 / 16) (7 / 8) θ) * L j θ

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y} {S : Type*} [TopologicalSpace S]
  [ChartedSpace ℂ S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}

/-- A tube frame's angle adds a period on a period. -/
theorem angle_add_int_mul (W : IsTubeFrame T φ ι F a₀ δ₀ σ) (s u : ℝ) (k : ℤ) :
    σ (s + k * (2 * π), u) = σ (s, u) + k * (2 * π) := by
  have hp : Periodic (fun x => σ (x, u) - x) (2 * π) := fun x => by
    simp only [W.angle_add_two_pi]
    ring
  have e : σ (s + k * (2 * π), u) - (s + k * (2 * π)) = σ (s, u) - s := hp.int_mul k s
  linarith

/-- **Every angle occurs at every height.** -/
theorem exists_angle_eq (W : IsTubeFrame T φ ι F a₀ δ₀ σ) (θ w : ℝ) : ∃ s, σ (s, θ) = w := by
  set f : ℝ → ℝ := fun s => σ (s, θ)
  have hc : Continuous f := W.contDiff_angle.continuous.comp (by fun_prop)
  obtain ⟨k, hk⟩ := exists_int_gt ((w - f 0) / (2 * π))
  obtain ⟨l, hl⟩ := exists_int_lt ((w - f 0) / (2 * π))
  rw [div_lt_iff₀ Real.two_pi_pos] at hk
  rw [lt_div_iff₀ Real.two_pi_pos] at hl
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hc.continuousOn
    (show w ∈ uIcc (f (0 + l * (2 * π))) (f (0 + k * (2 * π))) by
      simp only [f, angle_add_int_mul W]
      exact Icc_subset_uIcc ⟨by linarith, by linarith⟩)
  exact ⟨s, hs⟩

/-- **Across the band the torus angle increases with the level.** -/
theorem strictMono_angle (W : IsTubeFrame T φ ι F a₀ δ₀ σ) (hι : Injective ι) {u : ℝ}
    (hu : |u| < 1) : StrictMono fun s => σ (s, u) := by
  have hc : Continuous fun s => σ (s, u) := W.contDiff_angle.continuous.comp (by fun_prop)
  have hinj : Injective fun s => σ (s, u) := fun x y e => by
    have h1 : F.band F.μ (x, u) = F.band F.μ (y, u) := hι (by
      rw [W.level_band (x, u) hu, W.level_band (y, u) hu]
      simp only [show σ (x, u) = σ (y, u) from e])
    obtain ⟨-, k, hk⟩ := (F.isBand F.μ).injective (x, u) (y, u) hu hu h1
    simp only at hk e
    have h2 := angle_add_int_mul W y u k
    rw [show y + k * (2 * π) = x by linarith, e] at h2
    have : (k : ℝ) * (2 * π) = 0 := by linarith
    linarith
  rcases hc.strictMono_of_inj hinj with h | h
  · exact h
  · have := h (show (0 : ℝ) < 0 + 2 * π by linarith [Real.two_pi_pos])
    simp only [W.angle_add_two_pi] at this
    linarith [Real.two_pi_pos]

/-- The torus angles along band strands are strands. -/
theorem IsBandStrands.isAngleStrands {q : ℕ} {N : ℤ} {ε b : ℝ} {L : ℤ → ℝ → ℝ}
    (hL : IsBandStrands q N ε b L) (W : IsTubeFrame T φ ι F a₀ δ₀ σ) (hι : Injective ι) :
    IsAngleStrands q N (angleStrands σ L) where
  pos := hL.pos
  coprime := hL.coprime
  contDiff j := ((contDiff_heightCutoff _ _).mul (W.contDiff_angle.comp ((hL.contDiff j).prodMk
    (contDiff_id.mul (contDiff_heightCutoff _ _))))).add
    ((contDiff_const.sub (contDiff_heightCutoff _ _)).mul (hL.contDiff j))
  add_q j θ := by
    simp only [angleStrands, hL.add_q, W.angle_add_two_pi]
    ring
  strictMono θ i j hij := by
    have h1 := strictMono_angle W hι (abs_clampedHeight_lt θ) (hL.strictMono θ hij)
    have h2 := hL.strictMono θ hij
    obtain ⟨hw0, hw1⟩ := heightCutoff_mem (13 / 16) (7 / 8) θ
    simp only [angleStrands] at *
    rcases hw0.eq_or_lt with e | e
    · rw [← e]
      linarith
    · nlinarith [mul_pos e (sub_pos.2 h1), mul_nonneg (sub_nonneg.2 hw1) (sub_pos.2 h2).le]
  left j θ h := by
    have e : ∀ x : ℝ, x ≤ -(7 / 8) → angleStrands σ L j x = b + slotLevel q ε j := fun x hx => by
      rw [angleStrands, heightCutoff_of_ge (by norm_num) (le_abs'.2 (Or.inl hx)),
        hL.left j x (by linarith)]
      ring
    rw [e θ h, e (-1) (by norm_num)]
  right j θ h := by
    rw [angleStrands, heightCutoff_of_ge (by norm_num) (h.trans (le_abs_self θ)),
      hL.right j θ (by linarith), angleStrands,
      heightCutoff_of_ge (by norm_num) (show (7 / 8 : ℝ) ≤ |-1| by norm_num),
      hL.left (j - N) (-1) (by norm_num)]
    ring

/-- In the middle of the band the angles are those of the levels. -/
theorem angleStrands_middle {L : ℤ → ℝ → ℝ} {j : ℤ} {θ : ℝ} (h : |θ| ≤ 3 / 4) :
    angleStrands σ L j θ = σ (L j θ, θ) := by
  rw [angleStrands, heightCutoff_of_le (by norm_num) (h.trans (by norm_num)), clampedHeight,
    heightCutoff_of_le (by norm_num) (h.trans (by norm_num))]
  ring_nf

/-- *A gap about the longitude*: at angles nearer than `η` to its radius the parallels miss the
feet, and a point of the band at height `|θ| ≤ 7 / 8` whose angle lies between such a level and
that level's angle is on no lower circle; nor are the levels near the opposite radius. -/
structure IsSlotGap (T : Knot.Tube K) (φ : Fin t → E3 → Y) (F : WindingFrame S (t + 1))
    (σ : ℝ × ℝ → ℝ) (η : ℝ) : Prop where
  pos : 0 < η
  parallel : ∀ a c : ℝ, |c - F.s₀| < η →
    T 0 (a, (Circle.exp c : ℂ)) ∉ ⋃ i, φ i '' closedFeet
  transition : ∀ (c s θ w : ℝ) (i : Fin (t + 1)) (k : ℤ), |c - F.s₀| < η → |θ| ≤ 7 / 8 →
    w ∈ Icc (0 : ℝ) 1 → σ (s, θ) = w * σ (c, θ) + (1 - w) * c + k * (2 * π) →
    s ∉ F.level F.μ i
  level : ∀ i x, x ∈ F.level F.μ i → ∀ k : ℤ, η ≤ |x - (F.s₀ + k * π)|

/-- **A tube frame has a gap about the longitude.** -/
theorem exists_isSlotGap [T2Space S] [T2Space Y] (W : IsTubeFrame T φ ι F a₀ δ₀ σ)
    (hι : Injective ι) (hφ : ∀ i, Continuous (φ i)) :
    ∃ η, IsSlotGap T φ F σ η := by
  -- levels away from the two radii
  have hlev : ∀ s₁ : ℝ, (∀ i (m : ℤ), s₁ + m * (2 * π) ∉ F.level F.μ i) →
      ∃ g > 0, ∀ i x, x ∈ F.level F.μ i → ∀ k : ℤ, g ≤ |x - (s₁ + k * (2 * π))| := by
    intro s₁ hs₁
    set O : Set ℝ := ⋂ i, (fun s : ℝ => F.band F.μ (s, 0)) ⁻¹' (range (F.lower i))ᶜ
    have hO : IsOpen O := isOpen_iInter_of_finite fun i =>
      ((isCompact_range (F.lower_isSmoothEmbedding i).isEmbedding.continuous).isClosed.isOpen_compl
        ).preimage ((F.isBand _).contMDiff.continuous.comp (by fun_prop))
    have hs : s₁ ∈ O := mem_iInter.2 fun i hm => by
      have := ((F.isRadial F.μ).mem_iff i (s₁, 0) (by simp)).1 hm
      exact hs₁ i 0 (by simpa using this)
    obtain ⟨g, hg, hgO⟩ := Metric.isOpen_iff.1 hO s₁ hs
    refine ⟨g, hg, fun i x hx k => ?_⟩
    by_contra! hlt
    have hmem : x - k * (2 * π) ∈ O := hgO (by
      rw [mem_ball, Real.dist_eq, show x - k * (2 * π) - s₁ = x - (s₁ + k * (2 * π)) by ring]
      exact hlt)
    refine mem_iInter.1 hmem i ?_
    have := ((F.isRadial F.μ).mem_iff i (x, 0) (by simp)).2 hx
    have e : F.band F.μ (x, 0) = F.band F.μ (x - k * (2 * π), 0) := by
      conv_lhs => rw [show x = x - k * (2 * π) + k * (2 * π) by ring]
      exact (F.isBand F.μ).periodic_int k _ _
    rwa [e] at this
  obtain ⟨g₀, hg₀, hgap₀⟩ := hlev F.s₀ fun i m hm =>
    F.radius_notMem i (2 * m) (by push_cast; convert hm using 1; ring)
  obtain ⟨g₁, hg₁, hgap₁⟩ := hlev (F.s₀ + π) fun i m hm =>
    F.radius_notMem i (2 * m + 1) (by push_cast; convert hm using 1; ring)
  set g := min (min g₀ g₁) π
  have hg : 0 < g := lt_min (lt_min hg₀ hg₁) Real.pi_pos
  -- parallels near the longitude
  have hfeet : IsClosed (⋃ i, φ i '' closedFeet) :=
    isClosed_iUnion_of_finite fun i => (isCompact_closedFeet.image (hφ i)).isClosed
  obtain ⟨η₁, hη₁, hpar⟩ : ∃ η₁ > 0, ∀ a c : ℝ, |c - F.s₀| < η₁ →
      T 0 (a, (Circle.exp c : ℂ)) ∉ ⋃ i, φ i '' closedFeet := by
    have hopen : IsOpen ((fun p : ℝ × ℝ => torusPoint T p.1 p.2) ⁻¹'
        (⋃ i, φ i '' closedFeet)ᶜ) := hfeet.isOpen_compl.preimage continuous_torusPoint
    obtain ⟨u, v, -, hv, hu, hsv, huv⟩ := generalized_tube_lemma
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)) (isCompact_singleton (x := F.s₀)) hopen
      (fun p hp => by
        have h2 : p.2 = F.s₀ := mem_singleton_iff.1 hp.2
        simp only [mem_preimage, mem_compl_iff, torusPoint, h2]
        exact W.parallel_notMem_feet p.1)
    obtain ⟨η₁, hη₁, hball⟩ := Metric.isOpen_iff.1 hv F.s₀ (hsv rfl)
    refine ⟨η₁, hη₁, fun a c hc => ?_⟩
    have hmod := toIcoMod_mem_Ico Real.two_pi_pos 0 a
    have := huv (show (toIcoMod Real.two_pi_pos 0 a, c) ∈ u ×ˢ v from
      ⟨hu ⟨hmod.1, by linarith [hmod.2]⟩, hball (by rwa [mem_ball, Real.dist_eq])⟩)
    have e : torusPoint T (toIcoMod Real.two_pi_pos 0 a) c = torusPoint T a c :=
      torusPoint_eq_iff.2 ⟨⟨-toIcoDiv Real.two_pi_pos 0 a, by
        rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
        push_cast
        ring⟩, 0, by simp⟩
    simp only [mem_preimage, mem_compl_iff, e] at this
    exact this
  -- the margins of the angle
  have hangle : ∀ θ : ℝ, |θ| < 1 → σ (F.s₀, θ) = F.s₀ := fun θ hθ => by
    simpa using angle_eq_of_parallel (L := ι) (c := F.long) W.contDiff_angle.continuous
      W.angle_add_two_pi W.angle_zero W.level_band F.isRadius.apply_exp W.level_long 0 hθ
  have hmargin : ∀ s : ℝ, F.s₀ < s → ∃ m > 0, ∀ θ : ℝ, |θ| ≤ 7 / 8 →
      F.s₀ + m ≤ σ (s, θ) := by
    intro s hs
    obtain ⟨θm, hθm, hmin⟩ := (isCompact_Icc (a := -(7 / 8 : ℝ)) (b := 7 / 8)).exists_isMinOn
      (nonempty_Icc.2 (by norm_num))
      (W.contDiff_angle.continuous.comp (show Continuous fun θ : ℝ => (s, θ) by fun_prop)
        ).continuousOn
    have hθ1 : |θm| < 1 := (abs_le.2 ⟨hθm.1, hθm.2⟩).trans_lt (by norm_num)
    have := strictMono_angle W hι hθ1 hs
    simp only at this
    rw [hangle θm hθ1] at this
    exact ⟨σ (s, θm) - F.s₀, by linarith,
      fun θ hθ => by
        have := hmin (abs_le.1 hθ); simp only [comp_apply, mem_ofPred_eq] at this; linarith⟩
  have hmargin' : ∀ s : ℝ, s < F.s₀ → ∃ m > 0, ∀ θ : ℝ, |θ| ≤ 7 / 8 →
      σ (s, θ) ≤ F.s₀ - m := by
    intro s hs
    obtain ⟨θm, hθm, hmax⟩ := (isCompact_Icc (a := -(7 / 8 : ℝ)) (b := 7 / 8)).exists_isMaxOn
      (nonempty_Icc.2 (by norm_num))
      (W.contDiff_angle.continuous.comp (show Continuous fun θ : ℝ => (s, θ) by fun_prop)
        ).continuousOn
    have hθ1 : |θm| < 1 := (abs_le.2 ⟨hθm.1, hθm.2⟩).trans_lt (by norm_num)
    have := strictMono_angle W hι hθ1 hs
    simp only at this
    rw [hangle θm hθ1] at this
    exact ⟨F.s₀ - σ (s, θm), by linarith,
      fun θ hθ => by
        have := hmax (abs_le.1 hθ); simp only [comp_apply, mem_ofPred_eq] at this; linarith⟩
  obtain ⟨m₁, hm₁, hup⟩ := hmargin (F.s₀ + g) (by linarith)
  obtain ⟨m₂, hm₂, hdown⟩ := hmargin' (F.s₀ - g) (by linarith)
  refine ⟨min (min g η₁) (min m₁ m₂), lt_min (lt_min hg hη₁) (lt_min hm₁ hm₂),
    fun a c hc => hpar a c ((hc.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)), ?_, ?_⟩
  · intro c s θ w i k hc hθ hw e hs
    have hcg := (hc.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    have hc1 := (hc.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hc2 := (hc.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    rw [abs_lt] at hcg hc1 hc2
    have hmono := strictMono_angle W hι (hθ.trans_lt (by norm_num : (7 / 8 : ℝ) < 1))
    have hs1 : σ (c, θ) < σ (F.s₀ + g, θ) := hmono (by linarith)
    have hs2 : σ (F.s₀ - g, θ) < σ (c, θ) := hmono (by linarith)
    have e' : σ (s - k * (2 * π), θ) = w * σ (c, θ) + (1 - w) * c := by
      have := angle_add_int_mul W (s - k * (2 * π)) θ k
      rw [sub_add_cancel] at this
      linarith
    have hlt : σ (s - k * (2 * π), θ) < σ (F.s₀ + g, θ) := by
      rw [e']
      rcases hw.2.eq_or_lt with h1 | h1
      · rw [h1]; linarith
      · nlinarith [hup θ hθ, mul_le_mul_of_nonneg_left hs1.le hw.1]
    have hgt : σ (F.s₀ - g, θ) < σ (s - k * (2 * π), θ) := by
      rw [e']
      rcases hw.2.eq_or_lt with h1 | h1
      · rw [h1]; linarith
      · nlinarith [hdown θ hθ, mul_le_mul_of_nonneg_left hs2.le hw.1]
    have h3 := hmono.lt_iff_lt.1 hlt
    have h4 := hmono.lt_iff_lt.1 hgt
    have hgk : g ≤ g₀ := (min_le_left _ _).trans (min_le_left _ _)
    have := hgap₀ i s hs k
    rw [le_abs] at this
    rcases this with h5 | h5 <;> linarith
  · intro i x hx k
    refine ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))).trans ?_
    rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
    · refine (min_le_left _ _).trans ((hgap₀ i x hx l).trans_eq ?_)
      congr 1
      push_cast
      ring
    · refine (min_le_right _ _).trans ((hgap₁ i x hx l).trans_eq ?_)
      congr 1
      push_cast
      ring

/-- *The curve of the band strands `L`*: an embedded curve of the surface that is read in the
three-manifold as the loop of their slope. -/
structure IsFractionalCurve (T : Knot.Tube K) (ι : S → Y) (a₀ δ₀ : ℝ) (σ : ℝ × ℝ → ℝ) (q : ℕ)
    (N : ℤ) (L : ℤ → ℝ → ℝ) (γ : Circle → S) : Prop where
  isSmoothEmbedding : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ
  apply_eq : ∀ u, ι (γ u) = torusLoop T q (stackedLevel N a₀ δ₀ (angleStrands σ L)) u

namespace IsFractionalCurve

variable {q : ℕ} {N : ℤ} {ε b : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}
  (hγ : IsFractionalCurve T ι a₀ δ₀ σ q N L γ) (hL : IsBandStrands q N ε b L)
  (W : IsTubeFrame T φ ι F a₀ δ₀ σ) (hι : Injective ι)

include hγ hL W hι

/-- The points of the band on the curve. -/
theorem band_mem_iff {s θ : ℝ} (hθ : |θ| < 1) :
    F.band F.μ (s, θ) ∈ range γ ↔ ∃ j, σ (s, θ) = angleStrands σ L j θ := by
  rw [← (hL.isAngleStrands W hι).mem_range_torusLoop_iff (T := T) (a₀ := a₀) W.pos W.le_one hθ.le,
    ← hι.mem_set_image]
  have hr : ι '' range γ = range (torusLoop T q (stackedLevel N a₀ δ₀ (angleStrands σ L))) := by
    rw [← range_comp]
    exact congrArg range (funext hγ.apply_eq)
  rw [hr, W.level_band (s, θ) hθ]
  rfl

/-- In the middle of the band the curve is the strands. -/
theorem band_mem_middle_iff {s θ : ℝ} (hθ : |θ| ≤ 3 / 4) :
    F.band F.μ (s, θ) ∈ range γ ↔ ∃ j, s = L j θ := by
  have h1 : |θ| < 1 := hθ.trans_lt (by norm_num)
  rw [hγ.band_mem_iff hL W hι h1]
  simp only [angleStrands_middle hθ, (strictMono_angle W hι h1).injective.eq_iff]

/-- **The crossings in the band**: for `|θ| < 3 / 4` at the levels of the lower circles on the
strands, and none further out as far as `7 / 8`. -/
theorem band_mem_lower_iff {η : ℝ} (hgap : IsSlotGap T φ F σ η)
    (hb : ∀ j, ∃ k : ℤ, |b + slotLevel q ε j - k * (2 * π) - F.s₀| < η) {s θ : ℝ}
    (hθ : |θ| ≤ 7 / 8) (i : Fin (t + 1)) :
    (F.band F.μ (s, θ) ∈ range γ ∧ F.band F.μ (s, θ) ∈ range (F.lower i)) ↔
      |θ| < 3 / 4 ∧ s ∈ F.level F.μ i ∧ ∃ j, s = L j θ := by
  have h1 : |θ| < 1 := hθ.trans_lt (by norm_num)
  rw [(F.isRadial F.μ).mem_iff i (s, θ) h1]
  constructor
  · rintro ⟨hs, hi⟩
    rcases lt_or_ge |θ| (3 / 4 : ℝ) with h | h
    · exact ⟨h, hi, (hγ.band_mem_middle_iff hL W hι h.le).1 hs⟩
    · exfalso
      obtain ⟨j, hj⟩ := (hγ.band_mem_iff hL W hι h1).1 hs
      obtain ⟨j', hj'⟩ : ∃ j', L j θ = b + slotLevel q ε j' := by
        rcases le_abs'.1 h with h' | h'
        exacts [⟨j, hL.left j θ h'⟩, ⟨j - N, hL.right j θ h'⟩]
      obtain ⟨k, hk⟩ := hb j'
      refine hgap.transition _ s θ _ i k hk hθ (heightCutoff_mem (13 / 16) (7 / 8) θ) ?_ hi
      rw [hj, angleStrands, hj', clampedHeight, heightCutoff_of_le (by norm_num) hθ, mul_one,
        show σ (b + slotLevel q ε j', θ) =
          σ (b + slotLevel q ε j' - k * (2 * π), θ) + k * (2 * π) by
            rw [← angle_add_int_mul W, sub_add_cancel]]
      ring
  · rintro ⟨h, hi, hj⟩
    exact ⟨(hγ.band_mem_middle_iff hL W hι h.le).2 hj, hi⟩

/-- Over the window `n` the curve runs along the strand `N n`. -/
theorem apply_exp_band (n : ℤ) {θ : ℝ} (hθ : |θ| ≤ 3 / 4) :
    γ (Circle.exp ((a₀ + n * (2 * π) - δ₀ * θ) / q)) = F.band F.μ (L (N * n) θ, θ) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  have hA := hL.isAngleStrands W hι
  refine hι ?_
  rw [hγ.apply_eq, (hA.isSlopeLevel W.pos W.le_one).torusLoop_exp, mul_div_cancel₀ _ hq,
    IsAngleStrands.stackedLevel_band W.pos W.le_one n (hθ.trans (by norm_num)),
    angleStrands_middle hθ, W.level_band _ (hθ.trans_lt (by norm_num))]
  refine torusPoint_eq_iff.2 ⟨⟨n, ?_⟩, 0, by simp⟩
  ring

/-- The velocity of the curve in the band. -/
theorem velocity_exp_band [RiemannSurface S] (n : ℤ) {θ : ℝ} (hθ : |θ| < 3 / 4) :
    velocity γ (Circle.exp ((a₀ + n * (2 * π) - δ₀ * θ) / q)) =
      bandDeriv (F.band F.μ) (L (N * n) θ, θ)
        (-((q : ℝ) / δ₀) * deriv (L (N * n)) θ, -((q : ℝ) / δ₀)) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  set x₀ : ℝ := (a₀ + n * (2 * π) - δ₀ * θ) / q with hx₀
  set h : ℝ → ℝ := fun x => (a₀ + n * (2 * π) - q * x) / δ₀ with hh
  have hθ₀ : h x₀ = θ := by
    simp only [hh, hx₀, mul_div_cancel₀ _ hq]
    field_simp [W.pos.ne']
    ring
  have hd : HasDerivAt h (-((q : ℝ) / δ₀)) x₀ :=
    ((((hasDerivAt_id x₀).const_mul (q : ℝ)).const_sub _).div_const δ₀).congr_deriv (by ring)
  have hl : HasDerivAt (fun x => L (N * n) (h x))
      (deriv (L (N * n)) θ * -((q : ℝ) / δ₀)) x₀ := by
    refine HasDerivAt.comp x₀ ?_ hd
    rw [hθ₀]
    exact ((hL.contDiff _).differentiable (by simp) θ).hasDerivAt
  have hpair := hl.prodMk hd
  have hcont : ∀ᶠ x in 𝓝 x₀, |h x| < 3 / 4 :=
    (continuous_abs.comp (by fun_prop : Continuous h)).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by simp only [comp_apply, hθ₀]; exact hθ))
  have hp : (fun x => (L (N * n) (h x), h x)) x₀ = (L (N * n) θ, θ) := by simp only [hθ₀]
  rw [← hp, mul_comm _ (deriv (L (N * n)) θ)]
  refine (F.isBand F.μ).velocity_eq
    ((hγ.isSmoothEmbedding.contMDiff.comp contMDiff_circleExp).of_le (by simp)) hpair ?_
  filter_upwards [hcont] with x hx
  have := hγ.apply_exp_band hL W hι n hx.le
  rwa [show (a₀ + n * (2 * π) - δ₀ * h x) / q = x by
    simp only [hh]
    field_simp [W.pos.ne']
    ring] at this

/-- The parameters of the curve over the middle of the band. -/
theorem exists_window_of_eq {u : Circle} {s θ : ℝ} (hθ : |θ| ≤ 3 / 4)
    (hu : γ u = F.band F.μ (s, θ)) :
    ∃ n : ℤ, u = Circle.exp ((a₀ + n * (2 * π) - δ₀ * θ) / q) ∧
      ∃ k : ℤ, s = L (N * n) θ + k * (2 * π) := by
  obtain ⟨j, hj⟩ := (hγ.band_mem_middle_iff hL W hι hθ).1 ⟨u, hu⟩
  obtain ⟨n, l, rfl⟩ := (hL.isAngleStrands W hι).exists_window j
  have hA := hL.isAngleStrands W hι
  have hLl : L (N * n + l * q) θ = L (N * n) θ + l * (2 * π) := hL.add_mul _ _ θ
  refine ⟨n, hγ.isSmoothEmbedding.isEmbedding.injective ?_, l, hj.trans hLl⟩
  rw [hu, hγ.apply_exp_band hL W hι n hθ, hj, hLl]
  exact (F.isBand F.μ).periodic_int l _ _

/-- **Transversality in the band.**  Where the strands have non-zero slope the curve crosses the
radii transversally. -/
theorem im_conj_velocity_ne_zero [RiemannSurface S] {i : Fin (t + 1)} {v u : Circle} {s θ : ℝ}
    (hθ : |θ| < 3 / 4) (hv : F.lower i v = γ u) (hu : γ u = F.band F.μ (s, θ))
    (hd : ∀ j, L j θ = s → deriv (L j) θ ≠ 0) :
    ((starRingEnd ℂ) (velocity (F.lower i) v) * velocity γ u).im ≠ 0 := by
  have h1 : |θ| < 1 := hθ.trans (by norm_num)
  obtain ⟨n, rfl, k, hk⟩ := hγ.exists_window_of_eq hL W hι hθ.le hu
  obtain ⟨c, hc0, hc⟩ := (F.isRadial F.μ).exists_velocity_eq (F.isBand _)
    F.isCurveFamily_lower.velocity_ne_zero (p := (L (N * n) θ, θ)) h1
    (hv.trans (hγ.apply_exp_band hL W hι n hθ.le))
  have hne : deriv (L (N * n)) θ ≠ 0 := by
    have hd' := hd (N * n + k * q) ((hL.add_mul _ _ θ).trans hk.symm)
    rwa [funext fun x => hL.add_mul (N * n) k x, deriv_add_const] at hd'
  rw [hc, hγ.velocity_exp_band hL W hι n hθ]
  refine (F.isBand F.μ).im_conj_mul_ne_zero h1 ?_
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  simpa [hq, W.pos.ne', hc0] using hne

end IsFractionalCurve

section Existence

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}

/-- **The curve exists**, and it misses the feet. -/
theorem exists_isFractionalCurve (h : SurfaceCollar oY T φ oX C)
    (hφ : IsTunnelCharts T.closedTube φ) (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ)
    {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} (hL : IsBandStrands q N ε b L)
    (hgap : IsSlotGap T φ F σ η)
    (hb : ∀ j, ∃ k : ℤ, |b + slotLevel q ε j - k * (2 * π) - F.s₀| < η) :
    ∃ γ, IsFractionalCurve T (level C ∘ Φ) a₀ δ₀ σ q N L γ ∧
      Disjoint ((level C ∘ Φ) '' range γ) (⋃ i, φ i '' closedFeet) := by
  have hι : Injective (level C ∘ Φ) := fun x y e =>
    Φ.injective (congrArg Prod.fst (h.injective e))
  have hA := hL.isAngleStrands W hι
  have hS := hA.isSlopeLevel (a₀ := a₀) W.pos W.le_one
  set Λ := stackedLevel N a₀ δ₀ (angleStrands σ L)
  have hfeet : ∀ u, torusLoop T q Λ u ∉ ⋃ i, φ i '' closedFeet := by
    intro u
    obtain ⟨y, rfl⟩ := Circle.exp_surjective u
    rw [hS.torusLoop_exp]
    set x := (q : ℝ) * y
    by_cases hx : ∀ i : ℤ, δ₀ * (7 / 8) ≤ |x - a₀ - i * (2 * π)|
    · obtain ⟨j, hj⟩ := hA.stackedLevel_outside W.pos hx
      obtain ⟨k, hk⟩ := hb j
      have e : angleStrands σ L j (-1) = b + slotLevel q ε j := by
        rw [angleStrands, heightCutoff_of_ge (by norm_num) (show (7 / 8 : ℝ) ≤ |-1| by norm_num),
          hL.left j (-1) (by norm_num)]
        ring
      rw [show Λ x = b + slotLevel q ε j from hj.trans e, torusPoint,
        show Circle.exp (b + slotLevel q ε j) = Circle.exp (b + slotLevel q ε j - k * (2 * π)) from
          Circle.exp_eq_exp.2 ⟨k, by ring⟩]
      exact hgap.parallel x _ hk
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      rw [torusPoint, show x = x - i * (2 * π) + i * (2 * π) by ring, T.apply_add_int_mul]
      refine W.band_notMem_feet _ _ ?_
      rw [show x - i * (2 * π) - a₀ = x - a₀ - i * (2 * π) by ring]
      nlinarith [W.pos]
  obtain ⟨γX, hγX, hlev⟩ := exists_lift_of_range_subset_level (X := X) h.isLocalDiffeomorph
    h.injective hS.isSmoothEmbedding_torusLoop (by
      rw [h.range_level, frontier_tunnelBody hφ]
      rintro _ ⟨u, rfl⟩
      exact Or.inl ⟨by
        obtain ⟨y, rfl⟩ := Circle.exp_surjective u
        rw [hS.torusLoop_exp]
        exact torusPoint_mem_boundaryTorus _ _, fun hx => hfeet u
          (iUnion_mono (fun i => image_mono fun y (hy : y ∈ tunnelFeet) =>
            (⟨hy.1, hy.2.le⟩ : y ∈ closedFeet)) hx)⟩)
  have : T2Space S := Φ.toHomeomorph.symm.t2Space
  refine ⟨Φ.symm ∘ γX, ⟨?_, fun u => ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hγX
    refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨Φ.symm.contMDiff.comp h1, Φ.symm.injective.comp h2, fun x => ?_⟩
    rw [mfderiv_comp x (Φ.symm.contMDiff.mdifferentiable (by simp) _)
        (h1.mdifferentiable (by simp) _)]
    refine Injective.comp (g := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) Φ.symm (γX x)) ?_ (h3 x)
    rw [← Φ.symm.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (Φ.symm.mfderivToContinuousLinearEquiv (by simp) (γX x)).injective
  · simp only [comp_apply, Φ.apply_symm_apply, hlev]
    rfl
  · rw [← range_comp, disjoint_left]
    rintro _ ⟨u, rfl⟩
    simp only [comp_apply, Φ.apply_symm_apply, hlev]
    exact hfeet u

end Existence

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
