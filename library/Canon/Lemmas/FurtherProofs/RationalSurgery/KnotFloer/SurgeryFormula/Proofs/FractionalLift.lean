/-
The lift of the labelling map along a curve of fractional slope.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalDiagram

/-!
# The lift along a curve of fractional slope

Between two windows of the band of the meridian a curve of band strands follows the longitude at
the height of a slot, so along it the map to the circle turns as along the longitude, which is
not at all.  Hence one normalisation of the lift serves all windows: over the window `n` it is
the lift of the band at the strand `N n`, and between windows it is a fixed function of the
position and of the height of the slot, plus the turn `⌊N n / q⌋` of the slot.  In particular it
grows by `N` turns along the curve.

## Main definitions

* `KnotFloer.SurgeryFormula.gapAngle`: the angle between two windows at the height of a slot.
* `KnotFloer.SurgeryFormula.IsGapLift`: the lift between the windows.
* `KnotFloer.SurgeryFormula.IsFractionalLift`: the normalised lift along the curve.

## Main results

* `KnotFloer.SurgeryFormula.exists_isGapLift`.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.apply_exp_gap`: the curve between the windows.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.exists_isFractionalLift`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The angle along a strand of constant level `c`. -/
def transitionAngle (σ : ℝ × ℝ → ℝ) (c θ : ℝ) : ℝ :=
  angleStrands σ (fun _ _ => c) 0 θ

/-- The angle of the torus between the windows `0` and `1` at the height of a slot `c`. -/
def gapAngle (a₀ δ₀ : ℝ) (σ : ℝ × ℝ → ℝ) (c x : ℝ) : ℝ :=
  transitionAngle σ c (-(x - a₀) / δ₀) + transitionAngle σ c (-(x - a₀ - 2 * π) / δ₀) - c

/-- The positions between the heights `± 3 / 4` of two neighbouring windows. -/
def gapInterval (a₀ δ₀ : ℝ) : Set ℝ :=
  Icc (a₀ + δ₀ * (3 / 4)) (a₀ + 2 * π - δ₀ * (3 / 4))

/-- Beyond the height `7 / 8` the angle is the level. -/
theorem transitionAngle_of_le (σ : ℝ × ℝ → ℝ) (c : ℝ) {θ : ℝ} (h : 7 / 8 ≤ |θ|) :
    transitionAngle σ c θ = c := by
  rw [transitionAngle, angleStrands, heightCutoff_of_ge (by norm_num) h]
  ring

/-- The gap angle depends continuously on the level and the position. -/
theorem continuous_gapAngle (a₀ δ₀ : ℝ) {σ : ℝ × ℝ → ℝ} (hσ : Continuous σ) :
    Continuous fun p : ℝ × ℝ => gapAngle a₀ δ₀ σ p.1 p.2 := by
  have hw := (contDiff_heightCutoff (13 / 16) (7 / 8)).continuous
  have hc := (contDiff_heightCutoff (7 / 8) (15 / 16)).continuous
  simp only [gapAngle, transitionAngle, angleStrands, clampedHeight]
  fun_prop

/-- The gap angle near the first window is that of a strand there, near the second one that of
one there. -/
theorem gapAngle_cases {a₀ δ₀ : ℝ} (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (σ : ℝ × ℝ → ℝ) (c x : ℝ) :
    (x - a₀ ≤ π → gapAngle a₀ δ₀ σ c x = transitionAngle σ c (-(x - a₀) / δ₀)) ∧
      (π ≤ x - a₀ → gapAngle a₀ δ₀ σ c x = transitionAngle σ c (-(x - a₀ - 2 * π) / δ₀)) := by
  have hπ := Real.pi_gt_three
  constructor <;> intro h
  · rw [gapAngle, transitionAngle_of_le σ c (θ := -(x - a₀ - 2 * π) / δ₀)
      (le_abs.2 (Or.inl ((le_div_iff₀ hδ).2 (by linarith))))]
    ring
  · rw [gapAngle, transitionAngle_of_le σ c (θ := -(x - a₀) / δ₀)
      (le_abs.2 (Or.inr (by rw [← neg_div, neg_neg]; exact (le_div_iff₀ hδ).2 (by linarith))))]
    ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ}

/-- The gap angle of a level one period higher. -/
theorem gapAngle_add_int_mul (W : IsTubeFrame T φ ι F a₀ δ₀ σ) (c x : ℝ) (k : ℤ) :
    gapAngle a₀ δ₀ σ (c + k * (2 * π)) x = gapAngle a₀ δ₀ σ c x + k * (2 * π) := by
  simp only [gapAngle, transitionAngle, angleStrands, angle_add_int_mul W]
  ring

/-- The longitude's radius has the angle `s₀` at every height. -/
theorem angle_radius (W : IsTubeFrame T φ ι F a₀ δ₀ σ) {θ : ℝ} (hθ : |θ| < 1) :
    σ (F.s₀, θ) = F.s₀ := by
  simpa using angle_eq_of_parallel (L := ι) (c := F.long) W.contDiff_angle.continuous
    W.angle_add_two_pi W.angle_zero W.level_band F.isRadius.apply_exp W.level_long 0 hθ

/-- Every point of the torus over the band is one of the band. -/
theorem exists_band_torusPoint (W : IsTubeFrame T φ ι F a₀ δ₀ σ) {θ : ℝ} (hθ : |θ| < 1)
    (w : ℝ) : ∃ s, ι (F.band F.μ (s, θ)) = torusPoint T (a₀ - δ₀ * θ) w := by
  have hc : Continuous fun z => σ (z, θ) := W.contDiff_angle.continuous.comp (by fun_prop)
  obtain ⟨k, hk⟩ := exists_int_gt (|w - σ (0, θ)| / (2 * π))
  have hk' := (div_lt_iff₀ Real.two_pi_pos).1 hk
  have hk0 : (0 : ℝ) ≤ k := (div_nonneg (abs_nonneg _) Real.two_pi_pos.le).trans hk.le
  have e1 := angle_add_int_mul W 0 θ k
  have e2 := angle_add_int_mul W 0 θ (-k)
  rw [zero_add] at e1 e2
  push_cast at e2
  obtain ⟨h1, h2⟩ := abs_lt.1 hk'
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc
    (show -(k : ℝ) * (2 * π) ≤ k * (2 * π) by nlinarith [Real.two_pi_pos]) hc.continuousOn
    (show w ∈ Icc _ _ from ⟨by rw [e2]; linarith, by rw [e1]; linarith⟩)
  exact ⟨z, (W.level_band _ hθ).trans (by rw [← hz]; rfl)⟩

/-- Every point of the torus over the band is on the surface. -/
theorem torusPoint_band_mem_range (W : IsTubeFrame T φ ι F a₀ δ₀ σ) {θ : ℝ} (hθ : |θ| < 1)
    (w : ℝ) : torusPoint T (a₀ - δ₀ * θ) w ∈ range ι :=
  (exists_band_torusPoint W hθ w).elim fun _ h => ⟨_, h⟩

/-- Between the windows the points at the height of a slot are on the surface. -/
theorem torusPoint_gapAngle_mem_range {η : ℝ} (W : IsTubeFrame T φ ι F a₀ δ₀ σ)
    (hgap : IsFamilyGap T φ ι F σ η) {c : ℝ} (hc : |c - F.s₀| < η) (x : ℝ) :
    torusPoint T x (gapAngle a₀ δ₀ σ c x) ∈ range ι := by
  by_cases h₁ : |-(x - a₀) / δ₀| < 1
  · have e : a₀ - δ₀ * (-(x - a₀) / δ₀) = x := by rw [mul_div_cancel₀ _ W.pos.ne']; ring
    exact e ▸ torusPoint_band_mem_range W h₁ _
  by_cases h₂ : |-(x - a₀ - 2 * π) / δ₀| < 1
  · obtain ⟨y, hy⟩ := torusPoint_band_mem_range W h₂ (gapAngle a₀ δ₀ σ c x)
    refine ⟨y, hy.trans (torusPoint_eq_iff.2 ⟨⟨-1, ?_⟩, 0, by simp⟩)⟩
    rw [mul_div_cancel₀ _ W.pos.ne']
    push_cast
    ring
  rw [gapAngle, transitionAngle_of_le σ c (by linarith [not_lt.1 h₁]),
    transitionAngle_of_le σ c (by linarith [not_lt.1 h₂]), add_sub_cancel_right]
  obtain ⟨η', P, hle, hP⟩ := hgap.exists_band
  have hη : 0 < η' := hP.pos
  refine ⟨P (x, (c - F.s₀) / η'), (hP.level_parallel _ ?_).trans ?_⟩
  · rw [abs_div, abs_of_pos hη, div_lt_one hη]
    exact hc.trans_le hle
  · rw [mul_div_cancel₀ _ hη.ne', add_sub_cancel]
    rfl

/-- *A lift between the windows*: on the rectangle of the positions between two windows and the
heights within `η / 2` of the longitude, the lift that agrees with `M` at the two ends. -/
structure IsGapLift (T : Knot.Tube K) (ι : S → Y) (F : WindingFrame S (t + 1)) (a₀ δ₀ : ℝ)
    (σ : ℝ × ℝ → ℝ) (η : ℝ) (M R : ℝ × ℝ → ℝ) : Prop where
  continuous : Continuous R
  lift : ∀ x u y, x ∈ gapInterval a₀ δ₀ → |u| ≤ η / 2 →
    ι y = torusPoint T x (gapAngle a₀ δ₀ σ (F.s₀ + u) x) → Circle.exp (R (x, u)) = F.map y
  left : ∀ u, |u| ≤ η / 2 → R (a₀ + δ₀ * (3 / 4), u) = M (F.s₀ + u, -(3 / 4))
  right : ∀ u, |u| ≤ η / 2 → R (a₀ + 2 * π - δ₀ * (3 / 4), u) = M (F.s₀ + u, 3 / 4)

/-- **The lift between the windows exists**, because the map has degree zero on the longitude. -/
theorem exists_isGapLift (W : IsTubeFrame T φ ι F a₀ δ₀ σ)
    (hι : Topology.IsEmbedding ι) {η : ℝ} (hgap : IsFamilyGap T φ ι F σ η) {M : ℝ × ℝ → ℝ}
    (hM : Continuous M) (hMG : ∀ p, Circle.exp (M p) = F.map (F.band F.μ p)) :
    ∃ R, IsGapLift T ι F a₀ δ₀ σ η M R := by
  have hπ := Real.pi_gt_three
  have hδ := W.pos
  have hδ1 := W.le_one
  have hη := hgap.pos
  set x₁ := a₀ + δ₀ * (3 / 4) with hx₁
  set x₂ := a₀ + 2 * π - δ₀ * (3 / 4) with hx₂
  have h12 : x₁ ≤ x₂ := by nlinarith
  have hη2 : -(η / 2) ≤ η / 2 := by linarith
  -- the rectangle on the surface
  set cx : ℝ → ℝ := fun x => projIcc x₁ x₂ h12 x with hcx
  set cu : ℝ → ℝ := fun u => projIcc (-(η / 2)) (η / 2) hη2 u with hcu
  have hcxc : Continuous cx := continuous_subtype_val.comp continuous_projIcc
  have hcuc : Continuous cu := continuous_subtype_val.comp continuous_projIcc
  have hcx' : ∀ x ∈ Icc x₁ x₂, cx x = x := fun x hx => by simp [hcx, projIcc_of_mem _ hx]
  have hcu' : ∀ u, |u| ≤ η / 2 → cu u = u := fun u hu => by
    simp [hcu, projIcc_of_mem _ (abs_le.1 hu)]
  set g : ℝ × ℝ → Y := fun p =>
    torusPoint T (cx p.1) (gapAngle a₀ δ₀ σ (F.s₀ + cu p.2) (cx p.1)) with hg
  have hgc : Continuous g := by
    have hA : Continuous fun p : ℝ × ℝ => (F.s₀ + cu p.2, cx p.1) :=
      (continuous_const.add (hcuc.comp continuous_snd)).prodMk (hcxc.comp continuous_fst)
    exact continuous_torusPoint.comp ((hcxc.comp continuous_fst).prodMk
      ((continuous_gapAngle a₀ δ₀ W.contDiff_angle.continuous).comp hA))
  have hgr : ∀ p, g p ∈ range ι := fun p => torusPoint_gapAngle_mem_range W hgap (by
    rw [add_sub_cancel_left]
    exact (abs_le.2 (projIcc (-(η / 2)) (η / 2) hη2 p.2).2).trans_lt (by linarith)) _
  choose Q hQ using hgr
  have hQc : Continuous Q := hι.isInducing.continuous_iff.2 (by
    rw [show ι ∘ Q = g from funext hQ]; exact hgc)
  have hQeq : ∀ x u y, x ∈ Icc x₁ x₂ → |u| ≤ η / 2 →
      ι y = torusPoint T x (gapAngle a₀ δ₀ σ (F.s₀ + u) x) → Q (x, u) = y := fun x u y hx hu hy =>
    hι.injective (by rw [hQ, hy, hg]; simp only [hcx' x hx, hcu' u hu])
  -- its lift
  have hend : ∀ u θ : ℝ, |θ| = 3 / 4 → ι (F.band F.μ (F.s₀ + u, θ)) =
      torusPoint T (a₀ - δ₀ * θ) (transitionAngle σ (F.s₀ + u) θ) := fun u θ hθ => by
    rw [W.level_band _ (by rw [hθ]; norm_num), transitionAngle, angleStrands_middle hθ.le]
    rfl
  have h₁ : ∀ u, |u| ≤ η / 2 → Q (x₁, u) = F.band F.μ (F.s₀ + u, -(3 / 4)) := fun u hu => by
    refine hQeq _ _ _ (left_mem_Icc.2 h12) hu ?_
    rw [hend u _ (by norm_num), (gapAngle_cases hδ hδ1 σ _ x₁).1 (by rw [hx₁]; nlinarith),
      show -(x₁ - a₀) / δ₀ = -(3 / 4) by rw [hx₁]; field_simp; ring,
      show a₀ - δ₀ * -(3 / 4) = x₁ by rw [hx₁]; ring]
  have h₂ : ∀ u, |u| ≤ η / 2 → Q (x₂, u) = F.band F.μ (F.s₀ + u, 3 / 4) := fun u hu => by
    refine hQeq _ _ _ (right_mem_Icc.2 h12) hu ?_
    rw [hend u _ (by norm_num), (gapAngle_cases hδ hδ1 σ _ x₂).2 (by rw [hx₂]; nlinarith),
      show -(x₂ - a₀ - 2 * π) / δ₀ = 3 / 4 by rw [hx₂]; field_simp; ring]
    exact torusPoint_eq_iff.2 ⟨⟨-1, by rw [hx₂]; push_cast; ring⟩, 0, by simp⟩
  obtain ⟨R, ⟨hR0, hR⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (F.map.comp ⟨Q, hQc⟩) ((x₁, 0) : ℝ × ℝ) (M (F.s₀, -(3 / 4))) (by
      rw [hMG]
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        h₁ 0 (by simpa using (half_pos hη).le)]
      simp)
  have hRQ : ∀ p, Circle.exp (R p) = F.map (Q p) := congrFun hR
  -- agreement at an end is agreement at one height
  have hends : ∀ x θ, (∀ u, |u| ≤ η / 2 → Q (x, u) = F.band F.μ (F.s₀ + u, θ)) →
      ∀ u, |u| ≤ η / 2 → R (x, u) - M (F.s₀ + u, θ) = R (x, 0) - M (F.s₀, θ) := fun x θ h u hu => by
    have := sub_eq_sub_of_exp_eq (P := fun v => R (x, v)) (Q := fun v => M (F.s₀ + v, θ))
      (isPreconnected_Icc (a := -(η / 2)) (b := η / 2))
        (R.continuous.comp (by fun_prop)).continuousOn
      (hM.comp (by fun_prop)).continuousOn
      (fun v hv => by rw [hRQ, h v (abs_le.2 hv), hMG]) (a := 0) (b := u)
      ⟨by linarith, by linarith⟩ (abs_le.1 hu)
    simpa only [add_zero] using this
  -- along the longitude the map has a periodic lift
  obtain ⟨H₀, hH₀⟩ := exists_isCircleLift F.map F.isRadius.isSmoothEmbedding.isEmbedding.continuous
  set h : Circle → ℝ := Manifold.circleDescent H₀ with hh
  have hhexp : ∀ s, h (Circle.exp s) = H₀ s :=
    fun s => Manifold.circleDescent_exp (F.degree_long H₀ hH₀) s
  have hhc : Continuous h := (Topology.IsQuotientMap.continuous_iff
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective)).2 (by
      rw [show h ∘ Circle.exp = H₀ from funext hhexp]; exact hH₀.1)
  have hhf : ∀ w, Circle.exp (h w) = F.map (F.long w) := fun w => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    rw [hhexp, hH₀.2]
  have hlr : ∀ x, ∃ w, ι (F.long w) = torusPoint T x F.s₀ := fun x => by
    have : torusPoint T x F.s₀ ∈ range fun w => ι (F.long w) := W.level_long ▸ ⟨x, rfl⟩
    exact this
  choose v hv using hlr
  have hvc : Continuous v :=
    (hι.comp F.isRadius.isSmoothEmbedding.isEmbedding).isInducing.continuous_iff.2 (by
      rw [show (ι ∘ F.long) ∘ v = fun x => torusPoint T x F.s₀ from funext hv]
      exact continuous_torusPoint.comp (continuous_id.prodMk continuous_const))
  have hvper : v (x₂ + -(2 * π)) = v x₂ :=
    F.isRadius.isSmoothEmbedding.isEmbedding.injective (hι.injective ((hv _).trans
      ((torusPoint_eq_iff.2 ⟨⟨-1, by push_cast; ring⟩, 0, by simp⟩).trans (hv _).symm)))
  set G : ℝ → ℝ := fun x => h (v x)
  have hGexp : ∀ x, Circle.exp (G x) = F.map (F.long (v x)) := fun x => hhf _
  have hwin : ∀ θ, |θ| ≤ 3 / 4 → F.long (v (a₀ - δ₀ * θ)) = F.band F.μ (F.s₀, θ) := fun θ hθ =>
    hι.injective (by
      have h1 := hθ.trans_lt (by norm_num : (3 / 4 : ℝ) < 1)
      rw [hv, W.level_band _ h1, angle_radius W h1]
      rfl)
  have hG : G (x₂ + -(2 * π)) - M (F.s₀, 3 / 4) = G x₁ - M (F.s₀, -(3 / 4)) := by
    have := sub_eq_sub_of_exp_eq (P := fun θ => G (a₀ - δ₀ * θ)) (Q := fun θ => M (F.s₀, θ))
      (isPreconnected_Icc (a := -(3 / 4 : ℝ)) (b := 3 / 4))
      ((hhc.comp hvc).comp (by fun_prop)).continuousOn (hM.comp (by fun_prop)).continuousOn
      (fun θ hθ => by rw [hGexp, hwin θ (abs_le.2 hθ), hMG]) (a := -(3 / 4)) (b := 3 / 4)
      (by norm_num) (by norm_num)
    rwa [show a₀ - δ₀ * (3 / 4) = x₂ + -(2 * π) by rw [hx₂]; ring,
      show a₀ - δ₀ * -(3 / 4) = x₁ by rw [hx₁]; ring] at this
  have hgap0 : R (x₂, 0) - G x₂ = R (x₁, 0) - G x₁ := by
    refine sub_eq_sub_of_exp_eq (P := fun x => R (x, 0)) (Q := G)
      (isPreconnected_Icc (a := x₁) (b := x₂)) (R.continuous.comp (by fun_prop)).continuousOn
      (hhc.comp hvc).continuousOn (fun x hx => ?_) (left_mem_Icc.2 h12) (right_mem_Icc.2 h12)
    rw [hRQ, hGexp, hQeq x 0 (F.long (v x)) hx (by simpa using (half_pos hη).le)]
    rw [hv, gapAngle, transitionAngle, transitionAngle, angleStrands, angleStrands, add_zero,
      angle_radius W (abs_clampedHeight_lt _), angle_radius W (abs_clampedHeight_lt _)]
    ring_nf
  have hR2 : R (x₂, 0) = M (F.s₀, 3 / 4) := by
    rw [show G (x₂ + -(2 * π)) = G x₂ from congrArg h hvper] at hG
    linarith
  refine ⟨R, R.continuous, fun x u y hx hu hy => by rw [hRQ, hQeq x u y hx hu hy],
    fun u hu => ?_, fun u hu => ?_⟩
  · linarith [hends x₁ _ h₁ u hu]
  · linarith [hends x₂ _ h₂ u hu]

/-- *The normalised lift*: over the window `n` that of the band at the strand `N n`, and between
the windows `R` at the height of the slot above the longitude plus its turn; it grows by `N` turns.
-/
structure IsFractionalLift (F : WindingFrame S (t + 1)) (a₀ δ₀ : ℝ) (q : ℕ) (N : ℤ) (ε b : ℝ)
    (L : ℤ → ℝ → ℝ) (γ : Circle → S) (M R : ℝ × ℝ → ℝ) (Hw : ℝ → ℝ) : Prop where
  isLift : IsCircleLift F.map γ Hw
  degree : ∀ y, Hw (y + 2 * π) = Hw y + N * (2 * π)
  window : ∀ (n : ℤ) θ, |θ| ≤ 3 / 4 →
    Hw ((a₀ + n * (2 * π) - δ₀ * θ) / q) = M (L (N * n) θ, θ)
  gap : ∀ (n : ℤ) x, x ∈ gapInterval a₀ δ₀ →
    Hw ((x + n * (2 * π)) / q) = R (x, b - F.s₀ + ε * (N * n % q : ℤ)) + (N * n / q : ℤ) * (2 * π)

/-- Between two windows the curve is the parallel at the height of the slot. -/
theorem IsFractionalSystem.apply_exp_gap {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ}
    {γ : Circle → S} (D : IsFractionalSystem T φ ι F a₀ δ₀ σ q N ε b η L γ) (n : ℤ) {x : ℝ}
    (hx : x ∈ gapInterval a₀ δ₀) :
    ι (γ (Circle.exp ((x + n * (2 * π)) / q))) =
      torusPoint T x (gapAngle a₀ δ₀ σ (b + slotLevel q ε (N * n)) x) := by
  have hπ := Real.pi_gt_three
  have W := D.frame
  have hδ := W.pos
  have hL := D.strands
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  have hS := (hL.isAngleStrands W D.injective).isSlopeLevel (a₀ := a₀) hδ W.le_one
  have hstack : stackedLevel N a₀ δ₀ (angleStrands σ L) (x + n * (2 * π)) =
      gapAngle a₀ δ₀ σ (b + slotLevel q ε (N * n)) x := by
    rcases lt_or_ge (x - a₀) π with hlt | hge
    · rw [show x + n * (2 * π) = a₀ + n * (2 * π) + (x - a₀) by ring,
        IsAngleStrands.stackedLevel_eq ⟨by nlinarith [hx.1], hlt⟩,
        (gapAngle_cases hδ W.le_one σ _ x).1 hlt.le]
      simp only [transitionAngle, angleStrands,
        hL.left _ (-(x - a₀) / δ₀) ((div_le_iff₀ hδ).2 (by linarith [hx.1]))]
    · rw [show x + n * (2 * π) = a₀ + ((n + 1 : ℤ) : ℝ) * (2 * π) + (x - a₀ - 2 * π) by
          push_cast; ring,
        IsAngleStrands.stackedLevel_eq ⟨by linarith, by nlinarith [hx.2, W.le_one]⟩,
        (gapAngle_cases hδ W.le_one σ _ x).2 hge]
      simp only [transitionAngle, angleStrands,
        hL.right _ (-(x - a₀ - 2 * π) / δ₀) ((le_div_iff₀ hδ).2 (by linarith [hx.2])),
        show N * (n + 1) - N = N * n by ring]
  rw [D.curve.apply_eq, hS.torusLoop_exp, mul_div_cancel₀ _ hq, hstack]
  exact torusPoint_eq_iff.2 ⟨⟨n, rfl⟩, 0, by simp⟩

/-- **The lift along the curve exists.** -/
theorem IsFractionalSystem.exists_isFractionalLift {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ}
    {γ : Circle → S} (D : IsFractionalSystem T φ ι F a₀ δ₀ σ q N ε b η L γ) (hε : 0 < ε)
    (hεη : |b - F.s₀| + ε * q ≤ η / 2) {M R : ℝ × ℝ → ℝ} (hM : Continuous M)
    (hMG : ∀ p, Circle.exp (M p) = F.map (F.band F.μ p))
    (hM2 : ∀ s u, M (s + 2 * π, u) = M (s, u) + 2 * π)
    (hR : IsGapLift T ι F a₀ δ₀ σ η M R) :
    ∃ Hw, IsFractionalLift F a₀ δ₀ q N ε b L γ M R Hw := by
  have hπ := Real.pi_gt_three
  have W := D.frame
  have hδ := W.pos
  have hL := D.strands
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  have hMk : ∀ (k : ℤ) s u, M (s + k * (2 * π), u) = M (s, u) + k * (2 * π) := fun k s u => by
    have hp : Periodic (fun z => M (z, u) - z) (2 * π) := fun z => by simp only [hM2]; ring
    have := hp.int_mul k s
    linarith
  set r : ℤ → ℝ := fun n => b - F.s₀ + ε * (N * n % q : ℤ) with hr
  have hru : ∀ n, |r n| ≤ η / 2 := fun n => by
    have h0 : (0 : ℝ) ≤ (N * n % q : ℤ) := by exact_mod_cast Int.emod_nonneg _ hqz
    have h1 : ((N * n % q : ℤ) : ℝ) ≤ q := by
      exact_mod_cast (Int.emod_lt_of_pos _ (by exact_mod_cast hL.pos)).le
    rw [hr]
    refine (abs_add_le _ _).trans (le_trans ?_ hεη)
    rw [abs_of_nonneg (mul_nonneg hε.le h0)]
    gcongr
  have hslot : ∀ n, b + slotLevel q ε (N * n) =
      F.s₀ + r n + ((N * n / q : ℤ) : ℝ) * (2 * π) := fun n => by
    simp only [slotLevel, hr]
    ring
  obtain ⟨H, hH⟩ := exists_isCircleLift F.map D.curve.isSmoothEmbedding.isEmbedding.continuous
  set y : ℤ → ℝ → ℝ := fun n θ => (a₀ + n * (2 * π) - δ₀ * θ) / q with hy
  -- in a window
  have hwin : ∀ (n : ℤ) θ, |θ| ≤ 3 / 4 → H (y n θ) - M (L (N * n) θ, θ) =
      H (y n 0) - M (L (N * n) 0, 0) := fun n θ hθ => by
    refine sub_eq_sub_of_exp_eq (P := fun v => H (y n v)) (Q := fun v => M (L (N * n) v, v))
      (isPreconnected_Icc (a := -(3 / 4 : ℝ)) (b := 3 / 4))
      (hH.1.comp (by simp only [hy]; fun_prop)).continuousOn
      (hM.comp ((hL.contDiff _).continuous.prodMk continuous_id)).continuousOn (fun v hv => ?_)
      (by norm_num) (abs_le.1 hθ)
    rw [hH.2, D.curve.apply_exp_band hL W D.injective n (abs_le.2 hv), hMG]
  -- between two windows
  have hbet : ∀ (n : ℤ) x, x ∈ gapInterval a₀ δ₀ →
      H ((x + n * (2 * π)) / q) - (R (x, r n) + (N * n / q : ℤ) * (2 * π)) =
        H (y n 0) - M (L (N * n) 0, 0) := by
    intro n x hx
    set x₁ := a₀ + δ₀ * (3 / 4) with hx₁
    have h1 : H ((x + n * (2 * π)) / q) - (R (x, r n) + (N * n / q : ℤ) * (2 * π)) =
        H ((x₁ + n * (2 * π)) / q) - (R (x₁, r n) + (N * n / q : ℤ) * (2 * π)) := by
      refine sub_eq_sub_of_exp_eq (P := fun v => H ((v + n * (2 * π)) / q))
        (Q := fun v => R (v, r n) + (N * n / q : ℤ) * (2 * π))
        (isPreconnected_Icc (a := x₁) (b := a₀ + 2 * π - δ₀ * (3 / 4)))
        (hH.1.comp (by fun_prop)).continuousOn
        ((hR.continuous.comp (by fun_prop)).add continuous_const).continuousOn (fun v hv => ?_)
        ⟨le_rfl, hx.1.trans hx.2⟩ hx
      rw [hH.2, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one,
        hR.lift v (r n) _ hv (hru n)]
      rw [D.apply_exp_gap n hv, hslot, gapAngle_add_int_mul W]
      exact torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, _, rfl⟩
    rw [h1, hR.left _ (hru n), ← hMk, ← hslot, ← hwin n (-(3 / 4)) (by norm_num),
      hL.left _ _ le_rfl]
    congr 2
    simp only [hy, hx₁]
    ring
  -- one normalisation for all windows
  have hsucc : ∀ n : ℤ, H (y (n + 1) 0) - M (L (N * (n + 1)) 0, 0) =
      H (y n 0) - M (L (N * n) 0, 0) := fun n => by
    have h2 := hbet n (a₀ + 2 * π - δ₀ * (3 / 4)) ⟨by nlinarith [W.le_one], le_rfl⟩
    rw [hR.right _ (hru n), ← hMk, ← hslot] at h2
    rw [← hwin (n + 1) (3 / 4) (by norm_num), hL.right _ _ le_rfl,
      show N * (n + 1) - N = N * n by ring, ← h2]
    congr 2
    simp only [hy]
    push_cast
    ring
  set κ := H (y 0 0) - M (L (N * 0) 0, 0) with hκ
  have hall : ∀ n : ℤ, H (y n 0) - M (L (N * n) 0, 0) = κ := fun n => by
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [hsucc, ih]
    | pred n ih =>
      rw [← hsucc, show (-(n : ℤ) - 1) + 1 = -n by ring, ih]
  have hκ1 : Circle.exp κ = 1 := by
    rw [hκ, Circle.exp_sub, hH.2, D.curve.apply_exp_band hL W D.injective 0 (by norm_num), hMG,
      div_self']
  refine ⟨fun v => H v - κ, ⟨hH.1.sub continuous_const, fun v => by
    rw [Circle.exp_sub, hκ1, div_one, hH.2]⟩, fun v => ?_, fun n θ hθ => ?_, fun n x hx => ?_⟩
  · obtain ⟨k, hk⟩ := hH.exists_degree
    have e1 := hk (y 0 0)
    rw [show y 0 0 + 2 * π = y (q : ℤ) 0 by simp only [hy]; push_cast; field_simp; ring] at e1
    have e2 := hall (q : ℤ)
    have e3 : L (N * (q : ℤ)) 0 = L (N * 0) 0 + N * (2 * π) := by
      rw [show N * (q : ℤ) = N * 0 + N * q by ring, hL.add_mul]
    rw [e3, hMk] at e2
    simp only [hk v]
    linarith
  · linarith [hwin n θ hθ, hall n]
  · linarith [hbet n x hx, hall n]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
