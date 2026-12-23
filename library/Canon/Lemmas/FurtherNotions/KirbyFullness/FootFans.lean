/-
Framed links are isotoped to links that run through the tube of a 1-handle as a fan.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.Directions
import Canon.Lemmas.FurtherNotions.KirbyFullness.GenericRay
import Canon.Lemmas.FurtherNotions.KirbyFullness.TubeStraight

/-!
# Fans in the tube of a handle

A framed link is isotopic to one that runs radially through the tube of a handle, in directions with
given slopes in the plane of the picture, and with its bands across this plane.

## Main results

* `FurtherNotions.KirbyFullness.exists_runsStraight`: fans at a foot.
-/

open Set Function Filter Topology Skein FurtherNotions.RelativeHandlebody FurtherNotions.KirbyIsotopy
open FurtherNotions.RelativeHandlebody.Region
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherNotions.KirbyFullness

open Manifold

variable {R : Region} {φ : AttachingMap} {m : ℝ} {N : E2 → Space} {P : Space → E2} {D : Set Space}

namespace IsDirections

variable (hN : IsDirections N P D) {v v' : Space}
include hN

/-- Two vectors have the same direction when they are positive multiples of each other. -/
theorem apply_eq_apply_iff (hv : v ∈ D) (hv' : v' ∈ D) (h0 : v ≠ 0) (h0' : v' ≠ 0) :
    P v = P v' ↔ ∃ c : ℝ, 0 < c ∧ v = c • v' := by
  have h1 := norm_pos_iff.2 h0
  have h1' := norm_pos_iff.2 h0'
  constructor
  · intro e
    refine ⟨‖v‖ / ‖v'‖, div_pos h1 h1', ?_⟩
    calc v = ‖v‖ • N (P v') := by rw [← e, hN.norm_smul_apply v hv]
      _ = (‖v‖ / ‖v'‖) • ‖v'‖ • N (P v') := by rw [smul_smul, div_mul_cancel₀ _ h1'.ne']
      _ = _ := by rw [hN.norm_smul_apply v' hv']
  · rintro ⟨c, hc, rfl⟩
    conv_lhs => rw [← hN.norm_smul_apply v' hv', smul_smul]
    exact hN.apply_smul _ _ (mul_pos hc h1')

variable {ε : ℝ} (hε : ε ^ 2 = 1) (hD : {v : Space | 0 < ε * v 2} ⊆ D)
include hε hD

/-- The vectors in a given direction of the half-space `0 < ε z`. -/
theorem apply_fan_eq_apply_iff (hv : v ∈ D) (h0 : v ≠ 0) (a y : ℝ) :
    P !₂[a, y, ε] = P v ↔ 0 < ε * v 2 ∧ v 1 = y * (ε * v 2) ∧ v 0 = a * (ε * v 2) := by
  have h1 : (!₂[a, y, ε] : Space) ∈ D := hD (by
    show 0 < ε * ε
    rw [← sq, hε]
    exact one_pos)
  have h2 : (!₂[a, y, ε] : Space) ≠ 0 := fun h => by
    have h3 : ε = 0 := congrArg (fun v : Space => v 2) h
    rw [h3] at hε
    norm_num at hε
  rw [eq_comm, hN.apply_eq_apply_iff hv h1 h0 h2]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have h3 : ε * (c * ε) = c := by linear_combination c * hε
    show 0 < ε * (c * ε) ∧ c * y = y * (ε * (c * ε)) ∧ c * a = a * (ε * (c * ε))
    rw [h3]
    exact ⟨hc, mul_comm _ _, mul_comm _ _⟩
  · rintro ⟨h3, h4, h5⟩
    refine ⟨ε * v 2, h3, ?_⟩
    ext i
    fin_cases i
    · exact h5.trans (mul_comm _ _)
    · exact h4.trans (mul_comm _ _)
    · show v 2 = ε * v 2 * ε
      linear_combination -(v 2) * hε

/-- The direction of the ray with the slopes `a` and `w * t` depends smoothly on `t`. -/
theorem contDiff_fan (a w : ℝ) : ContDiff ℝ ∞ fun t : ℝ => P !₂[a, w * t, ε] := by
  refine contDiff_iff_contDiffAt.2 fun t => ContDiffAt.comp t (g := P) (hN.contDiffAt _ (hD ?_)) ?_
  · show 0 < ε * ε
    rw [← sq, hε]
    exact one_pos
  · exact contDiffAt_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop

/-- The direction of this ray has a non-zero derivative at `t = 0`. -/
theorem deriv_fan_ne_zero (a : ℝ) {w : ℝ} (hw : w ≠ 0) :
    deriv (fun t : ℝ => P !₂[a, w * t, ε]) 0 ≠ 0 := by
  intro h0
  let γ : ℝ → E2 := fun t => P !₂[a, w * t, ε]
  have hu : ∀ t, 0 < ε * (!₂[a, w * t, ε] : Space) 2 := fun t => by
    show 0 < ε * ε
    rw [← sq, hε]
    exact one_pos
  -- the slopes of the direction `N (γ t)`
  have h1 : ∀ t, ∃ c : ℝ, 0 < c ∧ N (γ t) = c • !₂[a, w * t, ε] := fun t => by
    have h2 : 0 < ‖(!₂[a, w * t, ε] : Space)‖ := norm_pos_iff.2 fun h => by
      have h3 := hu t
      rw [h] at h3
      simp at h3
    refine ⟨_, inv_pos.2 h2, ?_⟩
    rw [← hN.norm_smul_apply _ (hD (hu t)), norm_smul, hN.norm_eq, mul_one, norm_norm, smul_smul,
      inv_mul_cancel₀ h2.ne', one_smul]
  let g : E2 → ℝ := fun x => N x 1 / (ε * N x 2)
  have hg : ∀ t, 0 < ε * N (γ t) 2 ∧ g (γ t) = w * t := fun t => by
    obtain ⟨c, hc, e⟩ := h1 t
    have h2 : ε * (c * ε) = c := by linear_combination c * hε
    simp only [g, e]
    show 0 < ε * (c * ε) ∧ c * (w * t) / (ε * (c * ε)) = w * t
    rw [h2]
    exact ⟨hc, mul_div_cancel_left₀ _ hc.ne'⟩
  have hNi : ∀ i : Fin 3, ContDiff ℝ ∞ fun x => N x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hN.contDiff
  have hgd : DifferentiableAt ℝ g (γ 0) := ((hNi 1).contDiffAt.div
    (contDiff_const.mul (hNi 2)).contDiffAt (hg 0).1.ne').differentiableAt (by simp)
  have hγ : HasDerivAt γ 0 0 := by
    rw [← h0]
    exact ((hN.contDiff_fan hε hD a w).differentiable (by simp) 0).hasDerivAt
  have h2 := hgd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
  rw [show g ∘ γ = fun t => w * t from funext fun t => (hg t).2, map_zero] at h2
  exact hw (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul w).unique h2)

end IsDirections

/-- The bands `b` **run straight** through the tube of the handle `φ`, up to the distance `ρ` from
the centres of its feet: they consist of rays in the half-space `0 < ε z` with the slopes `a j` in
the plane of the picture, and the parameter across the bands runs across this plane, with slope
`-w`. -/
def RunsStraight (R : Region) (φ : AttachingMap) {n k : ℕ} (b : Fin n → ℝ × ℝ → R.Front) (ε : ℝ)
    (a : Fin k → ℝ) (w ρ : ℝ) : Prop :=
  ∀ (e : Bool) (v : Space), 1 / 2 < ‖v‖ → ‖v‖ < ρ → ∀ h : φ e v ∈ R.outside, ∀ t, |t| ≤ 1 →
    ((∃ i s, b i (s, t) = R.toFront ⟨φ e v, h⟩) ↔
      0 < ε * v 2 ∧ v 1 = -(w * t * (ε * v 2)) ∧ ∃ j, v 0 = a j * (ε * v 2))

/-- Let the bands `b` meet the tube of a handle in rays of a cone of directions only.  Then an
isotopy in the tube carries thin bands to the rays of a fan. -/
theorem exists_fan_of_isDirections (hR : HasWideFeet R m) (hφ : φ ∈ R.feet)
    (hN : IsDirections N P D) (hDR : ∀ b, ∀ v ∈ D, ‖v‖ < 2 ^ m → φ b v ∈ R.carrier) {ε : ℝ}
    (hε : ε ^ 2 = 1) (hD : {v : Space | 0 < ε * v 2} ⊆ D) {n : ℕ} {b : Fin n → ℝ × ℝ → R.Front}
    (hb : IsBandFamily (𝓡 3) b)
    (hbD : ∀ e v, ‖v‖ < 2 ^ m → ∀ h : φ e v ∈ R.outside, R.toFront ⟨φ e v, h⟩ ∈ bandSet b → v ∈ D)
    {ρ : ℝ} (hρ : 2 ≤ ρ) (hρm : ρ < 2 ^ m) {a : ∀ k, Fin k → ℝ} (ha : ∀ k, Injective (a k)) {w₀ : ℝ}
    (hw₀ : w₀ ≠ 0) :
    ∃ (w : ℝ) (g : R.Front → R.Front), 0 < w ∧ w ≤ 1 ∧
      IsIsotopyEnd (𝓡 3) (tube R φ (D ∩ Metric.ball 0 (2 ^ m))) g ∧
      (∀ y ∈ bandSet (thinBand w b), g y ∈ tube R φ (D ∩ Metric.closedBall 0 ρ) →
        y ∈ tube R φ (Metric.ball 0 2)) ∧ ∃ r ∈ Ioo (1 / 2 : ℝ) 2,
        ∀ t, |t| ≤ 1 → ∀ e, ∀ v ∈ D, ‖v‖ ≤ ρ → ∀ h : φ e v ∈ R.outside,
          (∃ i s, g (b i (s, w * t)) = R.toFront ⟨φ e v, h⟩) ↔
            0 < ε * v 2 ∧ v 1 = -(w₀ * w * t * (ε * v 2)) ∧
              ∃ j, v 0 = a (sphereCrossings R φ b r).ncard j * (ε * v 2) := by
  have hne : ∀ {e v}, φ e v ∈ R.outside → v ≠ 0 := fun h h0 => by
    have h1 := half_lt_norm hφ h
    rw [h0, norm_zero] at h1
    linarith
  have hinj : ∀ k, Injective fun j => P !₂[a k j, -w₀ * 0, ε] := fun k j j' e => ha k (by
    have h1 : 0 < ε * (!₂[a k j', -w₀ * 0, ε] : Space) 2 := by
      show 0 < ε * ε
      rw [← sq, hε]
      exact one_pos
    have h2 : (!₂[a k j', -w₀ * 0, ε] : Space) ≠ 0 := fun h => by
      rw [h] at h1
      simp at h1
    have h3 := ((hN.apply_fan_eq_apply_iff hε hD (hD h1) h2 _ _).1 e).2.2
    have h4 : a k j' = a k j * (ε * ε) := h3
    rw [h4, ← sq, hε, mul_one])
  obtain ⟨w, g, hw, hw1, hg, hgb, r, hr, h⟩ := exists_straight_tube hR hφ hN hDR hb hbD hρ hρm
    (γ := fun k j t => P !₂[a k j, -w₀ * t, ε]) (fun k j => hN.contDiff_fan hε hD _ _) hinj
    fun k j => hN.deriv_fan_ne_zero hε hD _ (neg_ne_zero.2 hw₀)
  refine ⟨w, g, hw, hw1, hg, hgb, r, hr, fun t ht e v hv hvρ h' => ?_⟩
  rw [h t ht e v hv hvρ h']
  simp only [hN.apply_fan_eq_apply_iff hε hD hv (hne h')]
  rw [exists_and_left, exists_and_left, show -w₀ * (w * t) * (ε * v 2) =
    -(w₀ * w * t * (ε * v 2)) by ring]

/-- **Fans at a foot.**  Let the region contain either all of the feet of a handle or their parts in
the half-space `0 < ε z`.  Then an isotopy in the tube of the handle carries thin bands to bands
that run straight through the tube, with given slopes.  The parts of the bands in the tube come from
the tube of radius `2`. -/
theorem exists_runsStraight (hR : HasWideFeet R m) (hφ : φ ∈ R.feet) {ε : ℝ} (hε : ε ^ 2 = 1)
    (hfoot : (∀ e v, ‖v‖ < 2 ^ m → (φ e v ∈ R.carrier ↔ 0 < ε * v 2)) ∨
      ∀ e v, ‖v‖ < 2 ^ m → φ e v ∈ R.carrier) {n : ℕ} {b : Fin n → ℝ × ℝ → R.Front}
    (hb : IsBandFamily (𝓡 3) b) {ρ : ℝ} (hρ : 2 ≤ ρ) (hρm : ρ < 2 ^ m) {a : ∀ k, Fin k → ℝ}
    (ha : ∀ k, Injective (a k)) :
    ∃ (w : ℝ) (g : R.Front → R.Front), 0 < w ∧ w ≤ 1 ∧
      IsIsotopyEnd (𝓡 3) (tube R φ (Metric.ball 0 (2 ^ m))) g ∧
      (∀ y ∈ bandSet (thinBand w b), g y ∈ tube R φ (Metric.closedBall 0 ρ) →
        y ∈ tube R φ (Metric.ball 0 2)) ∧ ∃ r ∈ Ioo (1 / 2 : ℝ) 2,
        RunsStraight R φ (fun i q => g (thinBand w b i q)) ε
          (a (sphereCrossings R φ b r).ncard) w ρ := by
  rcases isEmpty_or_nonempty R.Front with he | ⟨⟨x₀⟩⟩
  · exact ⟨1, id, one_pos, le_rfl, .id _, fun y => (he.false y).elim, 1,
      ⟨by norm_num, one_lt_two⟩, fun e v _ _ h => (he.false (R.toFront ⟨_, h⟩)).elim⟩
  rcases hfoot with hfoot | hfoot
  · obtain ⟨w, g, hw, hw1, hg, hgb, r, hr, h⟩ := exists_fan_of_isDirections hR hφ
      (isDirections_central hε) (fun b v hv hvm => (hfoot b v hvm).2 hv) hε subset_rfl hb
      (fun e v hvm h _ => (hfoot e v hvm).1 h.1) hρ hρm ha one_ne_zero
    refine ⟨w, g, hw, hw1, hg.mono fun y ⟨e, v, hv, h⟩ => ⟨e, v, hv.2, h⟩, ?_, r, hr,
      fun e v _ hv h' t ht => ?_⟩
    · rintro y hy ⟨e, v, hv, h', e'⟩
      exact hgb y hy ⟨e, v, ⟨(hfoot e v ((mem_closedBall_zero_iff.1 hv).trans_lt hρm)).1 h'.1, hv⟩,
        h', e'⟩
    simpa only [thinBand_apply, one_mul] using
      h t ht e v ((hfoot e v (hv.trans hρm)).1 h'.1) hv.le h'
  -- a ray in the other half-space that the bands miss
  have hN₀ := isDirections_central (ε := -ε) (by rw [neg_sq, hε])
  have hB₀ := isBox_tubeChart hR hφ hN₀ (fun b v _ => hfoot b v) x₀
  obtain ⟨x₁, -, hx₁⟩ := hB₀.exists_forall_ne hb.1 isOpen_univ univ_nonempty
  have hρ2 : (2 : ℝ) ^ Real.logb 2 ρ = ρ := Real.rpow_logb two_pos (by norm_num) (by linarith)
  have h1 : 1 ≤ Real.logb 2 ρ := by
    rw [← Real.rpow_le_rpow_left_iff one_lt_two, hρ2, Real.rpow_one]
    exact hρ
  obtain ⟨m₁, hm₁, hm⟩ := exists_between (show Real.logb 2 ρ < m by
    rwa [← Real.rpow_lt_rpow_left_iff one_lt_two, hρ2])
  have hρm₁ : ρ < 2 ^ m₁ := by
    conv_lhs => rw [← hρ2]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hm₁
  have h2m : (2 : ℝ) ^ m₁ < 2 ^ m := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hm
  have hsub : Icc (-m₁) m₁ ×ˢ {x₁} ⊆ Ioo (-m) m ×ˢ (univ : Set E2) :=
    prod_mono (Icc_subset_Ioo (neg_lt_neg hm) hm) (subset_univ _)
  have hZ : IsClosed (tubeChart x₀ φ (centralDirection (-ε)) '' (Icc (-m₁) m₁ ×ˢ {x₁})) :=
    isClosed_image_of_isLocalDiffeomorphAt hB₀.isLocalDiffeomorphAt
      (isCompact_Icc.prod isCompact_singleton) hsub
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_forall_notMem hb hZ (by
    rintro i s ⟨⟨u, x⟩, hux, e⟩
    obtain rfl : x = x₁ := hux.2
    exact hx₁ i s u (hsub hux).1 e.symm)
  have hb₁ := hb.thinBand hδ0 hδ1
  -- the stereographic projection from this ray
  set q := centralDirection (-ε) x₁
  have hq : ‖q‖ = 1 := hN₀.norm_eq x₁
  have hq2 : ε * q 2 < 0 := by
    have h2 : 0 < -ε * ((1 : ℝ) • q) 2 := hN₀.smul_mem x₁ 1 one_pos
    rw [one_smul] at h2
    linarith
  obtain ⟨N, P, hN, -⟩ := exists_isDirections_ne hq
  have hray : ∀ v : Space, ¬⟪q, v⟫ < ‖v‖ → v = ‖v‖ • q := fun v hv => by
    have h2 : ⟪q, v⟫ = ‖q‖ * ‖v‖ := le_antisymm (real_inner_le_norm q v) (by
      rw [hq, one_mul]
      exact not_lt.1 hv)
    rw [inner_eq_norm_mul_iff_real.1 h2, hq, one_smul]
  have hup : ∀ v : Space, 0 < ε * v 2 → ⟪q, v⟫ < ‖v‖ := fun v hv => by
    by_contra hn
    rw [hray v hn] at hv
    have h2 : ε * (‖v‖ * q 2) = ‖v‖ * (ε * q 2) := by ring
    have h3 : 0 < ε * (‖v‖ * q 2) := hv
    rw [h2] at h3
    exact h3.not_ge (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg v) hq2.le)
  have hbD : ∀ e v, ‖v‖ < 2 ^ m₁ → ∀ h : φ e v ∈ R.outside,
      R.toFront ⟨φ e v, h⟩ ∈ bandSet (thinBand δ b) → ⟪q, v⟫ < ‖v‖ := fun e v hv h hmem => by
    by_contra hn
    have hv0 : 0 < ‖v‖ := by linarith [half_lt_norm hφ h]
    have hvD : ‖v‖ • q ∈ {v : Space | 0 < -ε * v 2} := hN₀.smul_mem x₁ _ hv0
    rw [← hray v hn] at hvD
    obtain ⟨u, -, hu, he⟩ := toFront_eq_tubeChart hR hφ hN₀ (fun b v _ => hfoot b v) x₀ e hvD
      (hv.trans h2m) h
    have hx : slopes (-ε) v = x₁ := by
      conv_lhs => rw [hray v hn]
      exact hN₀.apply_smul x₁ _ hv0
    obtain ⟨i, s, t, ht, e'⟩ := hmem
    rw [thinBand_apply, he, hx] at e'
    refine hδ i s (δ * t) ?_ ⟨(u, x₁), ⟨abs_le.1 (hu m₁ (h1.trans hm₁.le) hv.le), rfl⟩, e'.symm⟩
    rw [abs_mul, abs_of_pos hδ0]
    exact mul_le_of_le_one_right hδ0.le ht
  obtain ⟨w, g, hw, hw1, hg, hgb, r, hr, h⟩ := exists_fan_of_isDirections
    (hR.mono (h1.trans hm₁.le) hm.le) hφ hN (fun b v _ hv => hfoot b v (hv.trans h2m)) hε hup hb₁
    hbD hρ hρm₁ ha hδ0.ne'
  have hcr : sphereCrossings R φ (thinBand δ b) r = sphereCrossings R φ b r := by
    simp only [sphereCrossings, thinBand_apply, mul_zero]
  rw [hcr] at h
  have hth : ∀ i s t, thinBand (δ * w) b i (s, t) = thinBand δ b i (s, w * t) := fun i s t => by
    rw [thinBand_apply, thinBand_apply, mul_assoc]
  have hthw : bandSet (thinBand w (thinBand δ b)) = bandSet (thinBand (δ * w) b) := by
    congr 1
    ext i ⟨s, t⟩
    rw [hth, thinBand_apply]
  rw [hthw] at hgb
  -- the bands miss the points of the ray
  have hmiss : ∀ y ∈ bandSet (thinBand (δ * w) b), ∀ e v, ‖v‖ ≤ ρ → ∀ h' : φ e v ∈ R.outside,
      g y = R.toFront ⟨φ e v, h'⟩ → ⟪q, v⟫ < ‖v‖ := by
    intro y hy e v hv h' hst
    by_contra hvD
    have hy' : R.toFront ⟨φ e v, h'⟩ ∉
        tube R φ ({v | ⟪q, v⟫ < ‖v‖} ∩ Metric.ball 0 (2 ^ m₁)) := by
      rintro ⟨e', v', ⟨hv', hvm'⟩, h'', he⟩
      obtain ⟨c, hc, rfl⟩ := exists_smul_eq_of_toFront_eq hR hφ
        ((mem_ball_zero_iff.1 hvm').trans h2m) (hv.trans_lt hρm) h'' h' he
      refine hvD ?_
      rw [inner_smul_right, norm_smul, Real.norm_of_nonneg hc.le]
      exact mul_lt_mul_of_pos_left hv' hc
    rw [← hg.eq_of_notMem hy'] at hst
    refine hvD (hbD e v (hv.trans_lt hρm₁) h' (hg.injective hst ▸ ?_))
    obtain ⟨i, s, t, ht, rfl⟩ := hy
    refine ⟨i, s, w * t, ?_, (hth i s t).symm⟩
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_one₀ hw1 (abs_nonneg t) ht
  refine ⟨δ * w, g, mul_pos hδ0 hw, mul_le_one₀ hδ1 hw.le hw1, hg.mono fun y ⟨e, v, hv, h⟩ =>
    ⟨e, v, Metric.ball_subset_ball h2m.le hv.2, h⟩, ?_, r, hr, fun e v _ hv h' t ht => ?_⟩
  · rintro y hy ⟨e, v, hv, h', e'⟩
    exact hgb y hy ⟨e, v, ⟨hmiss y hy e v (mem_closedBall_zero_iff.1 hv) h' e'.symm, hv⟩, h', e'⟩
  by_cases hvD : ⟪q, v⟫ < ‖v‖
  · simp only [hth]
    exact h t ht e v hvD hv.le h'
  · exact iff_of_false (fun ⟨i, s, hst⟩ => hvD (hmiss _ ⟨i, s, t, ht, rfl⟩ e v hv.le h' hst))
      fun hv2 => hvD (hup v hv2.1)

end FurtherNotions.KirbyFullness

end
