/-
Square integrable paths are cut at late times.
-/
import Canon.Lemmas.FloerAnalysis.TR.Superposition
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Exhausting

/-!
# Square integrable paths which are cut

A square integrable path in a Hilbert space is cut at a late time into two paths: the first one
stays where it is, and the second one is moved back.

## Main definitions

* `FurtherProofs.InstantonKnot.cutPath θ c`: a path is moved by the time `c` and multiplied by the
  function `θ` of the time.
* `FurtherProofs.InstantonKnot.timePieces`: paths are cut at a late time.

## Main result

* `FurtherProofs.InstantonKnot.isExhausting_timePieces`: the place of the cut moves away.
-/

open scoped ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Square integrable paths. -/
abbrev SquarePaths (H : Type*) [NormedAddCommGroup H] : Type _ := Lp H 2 (volume : Measure ℝ)

section Cut

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A path is moved by the time `c` and multiplied by the function `θ` of the time. -/
def cutPath (θ : ℝ →ᵇ ℝ) (c : ℝ) : SquarePaths H →L[ℝ] SquarePaths H :=
  FloerAnalysis.fibreMul volume 2
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).compLeftContinuousBounded ℝ θ) ∘L
    (Lp.compMeasurePreservingₗᵢ ℝ (· + c)
      (measurePreserving_add_right volume c)).toContinuousLinearMap

variable {θ θ' : ℝ →ᵇ ℝ} {c c' : ℝ}

theorem coeFn_cutPath (θ : ℝ →ᵇ ℝ) (c : ℝ) (f : SquarePaths H) :
    cutPath θ c f =ᵐ[volume] fun t => θ t • f (t + c) := by
  filter_upwards [FloerAnalysis.coeFn_fibreMul
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).compLeftContinuousBounded ℝ θ)
      (Lp.compMeasurePreservingₗᵢ ℝ (· + c) (measurePreserving_add_right volume c) f),
    Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume c)] with t h1 h2
  exact h1.trans (congrArg (θ t • ·) h2)

/-- Constant operators commute with cutting off. -/
theorem compLpL_cutPath {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℝ H'] (L : H →L[ℝ] H')
    (θ : ℝ →ᵇ ℝ) (c : ℝ) (f : SquarePaths H) :
    L.compLpL 2 volume (cutPath θ c f) = cutPath θ c (L.compLpL 2 volume f) := by
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLpL (p := 2) (cutPath θ c f), coeFn_cutPath θ c f,
    coeFn_cutPath θ c (L.compLpL 2 volume f),
    (measurePreserving_add_right (volume : Measure ℝ) c).quasiMeasurePreserving.ae
      (L.coeFn_compLpL (p := 2) f)] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

/-- A path is moved and multiplied twice. -/
theorem cutPath_cutPath {θ'' : ℝ →ᵇ ℝ} {c'' : ℝ} (h : ∀ t, θ'' t = θ t * θ' (t + c))
    (hc : c + c' = c'') (f : SquarePaths H) :
    cutPath θ c (cutPath θ' c' f) = cutPath θ'' c'' f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_cutPath θ c (cutPath θ' c' f), coeFn_cutPath θ'' c'' f,
    (measurePreserving_add_right (volume : Measure ℝ) c).quasiMeasurePreserving.ae
      (coeFn_cutPath θ' c' f)] with t h1 h2 h3
  rw [h1, h2, h3, smul_smul, h, add_assoc, hc]

theorem cutPath_one (f : SquarePaths H) : cutPath 1 0 f = f := by
  refine Lp.ext ((coeFn_cutPath 1 0 f).trans (.of_forall fun t => ?_))
  dsimp only
  rw [add_zero]
  exact one_smul ℝ _

theorem cutPath_add_apply (f : SquarePaths H) :
    cutPath (θ + θ') c f = cutPath θ c f + cutPath θ' c f := by
  simp only [cutPath, map_add, ContinuousLinearMap.comp_apply, add_apply]

/-- Only a tail of a path is seen. -/
theorem norm_cutPath_le_tailLp (hθ : ∀ t, |θ t| ≤ 1) {s : ℝ → ℝ} (hs : Measurable s) {b : ℝ}
    (h : ∀ t, s (t + c) < b → θ t = 0) (f : SquarePaths H) : ‖cutPath θ c f‖ ≤ ‖tailLp hs b f‖ := by
  have hm := measurePreserving_add_right (volume : Measure ℝ) c
  rw [← Lp.norm_compMeasurePreserving (tailLp hs b f) hm]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [coeFn_cutPath θ c f, Lp.coeFn_compMeasurePreserving (tailLp hs b f) hm,
    hm.quasiMeasurePreserving.ae (coeFn_tailLp hs b f)] with t h1 h2 h3
  rw [h1, h2, Function.comp_apply, h3]
  by_cases ht : t + c ∈ {t | b ≤ s t}
  · rw [indicator_of_mem ht, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hθ t)
  · rw [h t (not_le.1 ht), zero_smul, norm_zero]
    exact norm_nonneg _

theorem norm_cutPath_le (hθ : ∀ t, |θ t| ≤ 1) (f : SquarePaths H) : ‖cutPath θ c f‖ ≤ ‖f‖ := by
  have hm := measurePreserving_add_right (volume : Measure ℝ) c
  rw [← Lp.norm_compMeasurePreserving f hm]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [coeFn_cutPath θ c f, Lp.coeFn_compMeasurePreserving f hm] with t h1 h2
  rw [h1, h2, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hθ t)

end Cut

section Pieces

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The adjoint of cutting off. -/
theorem inner_cutPath {θ θ' : ℝ →ᵇ ℝ} {c : ℝ} (h : ∀ t, θ' (t + c) = θ t)
    (f g : SquarePaths H) : ⟪cutPath θ c f, g⟫ = ⟪f, cutPath θ' (-c) g⟫ := by
  rw [L2.inner_def, L2.inner_def,
    ← integral_add_right_eq_self (fun t => ⟪f t, cutPath θ' (-c) g t⟫) c]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_cutPath θ c f,
    (measurePreserving_add_right (volume : Measure ℝ) c).quasiMeasurePreserving.ae
      (coeFn_cutPath θ' (-c) g)] with t h1 h2
  rw [h1, h2, h, add_neg_cancel_right, real_inner_smul_left, real_inner_smul_right]

/-- A cut-off of the time. -/
def neckPath (s b : ℝ) : ℝ →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun t => neckLeft (s * t + b))
    (contDiff_neckLeft.continuous.comp (by fun_prop)) 1 fun _ => Real.abs_cos_le_one _

theorem neckPath_apply (s b t : ℝ) : neckPath s b t = neckLeft (s * t + b) := rfl

theorem abs_neckPath_le (s b t : ℝ) : |neckPath s b t| ≤ 1 := Real.abs_cos_le_one _

variable {σ : ℝ} (hσ : σ * σ = 1) (a : ℝ) (r : Ioi (0 : ℝ))

include hσ in
private theorem neckPath_sub (t : ℝ) : neckPath (-σ / r) (-1) (t + -(σ * (2 * r - 2 * a))) =
    neckLeft (-(σ / r * t + (2 * a / r - 1))) := by
  have h1 : (r : ℝ) ≠ 0 := r.2.ne'
  rw [neckPath_apply]
  congr 1
  field_simp
  linear_combination (2 * r - 2 * a) * hσ

private theorem neckLeft_sq_add (t : ℝ) :
    neckLeft t * neckLeft t + neckLeft (-t) * neckLeft (-t) = 1 := by
  have h1 := neckLeft_mul_self_add t
  rwa [neckRight_eq] at h1

include hσ in
private theorem cutPath_add (f : SquarePaths H) :
    cutPath (neckPath (σ / r) (2 * a / r - 1)) 0 (cutPath (neckPath (σ / r) (2 * a / r - 1)) 0 f) +
      cutPath (neckPath (-σ / r) (1 - 2 * a / r)) (-(σ * (2 * r - 2 * a)))
        (cutPath (neckPath (-σ / r) (-1)) (σ * (2 * r - 2 * a)) f) = f := by
  rw [cutPath_cutPath (θ'' := neckPath (σ / r) (2 * a / r - 1) * neckPath (σ / r) (2 * a / r - 1))
      (fun t => by rw [add_zero]; rfl) (add_zero 0),
    cutPath_cutPath (θ'' := 1 - neckPath (σ / r) (2 * a / r - 1) * neckPath (σ / r) (2 * a / r - 1))
      (fun t => ?_) (neg_add_cancel _), ← cutPath_add_apply, add_sub_cancel, cutPath_one]
  rw [neckPath_sub hσ]
  have h5 := neckLeft_sq_add (σ / r * t + (2 * a / r - 1))
  have h6 : -σ / r * t + (1 - 2 * a / r) = -(σ / r * t + (2 * a / r - 1)) := by ring
  change 1 - neckPath (σ / r) (2 * a / r - 1) t * neckPath (σ / r) (2 * a / r - 1) t = _
  rw [neckPath_apply, neckPath_apply, h6]
  linarith

/-- **Paths are cut** at the time `r`, in the direction of `σ`. The second half is moved back. -/
def timePieces : Pieces (SquarePaths H) (SquarePaths H) (SquarePaths H × SquarePaths H)
    (SquarePaths H × SquarePaths H) where
  cut := (cutPath (neckPath (σ / r) (2 * a / r - 1)) 0).prod
    (cutPath (neckPath (-σ / r) (-1)) (σ * (2 * r - 2 * a)))
  cutF := (cutPath (neckPath (σ / r) (2 * a / r - 1)) 0).prod
    (cutPath (neckPath (-σ / r) (-1)) (σ * (2 * r - 2 * a)))
  glue := (cutPath (neckPath (σ / r) (2 * a / r - 1)) 0).coprod
    (cutPath (neckPath (-σ / r) (1 - 2 * a / r)) (-(σ * (2 * r - 2 * a))))
  glueF := (cutPath (neckPath (σ / r) (2 * a / r - 1)) 0).coprod
    (cutPath (neckPath (-σ / r) (1 - 2 * a / r)) (-(σ * (2 * r - 2 * a))))
  glue_cut := cutPath_add hσ a r
  glueF_cutF := cutPath_add hσ a r

theorem isBoundedBy_timePieces : (timePieces (H := H) hσ a r).IsBoundedBy 2 := by
  have h1 (f : SquarePaths H) : ‖(timePieces hσ a r).cut f‖ ≤ 2 * ‖f‖ := by
    refine (Prod.norm_def _).trans_le (max_le ?_ ?_)
    · exact (norm_cutPath_le (abs_neckPath_le _ _) f).trans (by linarith [norm_nonneg f])
    · exact (norm_cutPath_le (abs_neckPath_le _ _) f).trans (by linarith [norm_nonneg f])
  have h2 (w : SquarePaths H × SquarePaths H) : ‖(timePieces hσ a r).glue w‖ ≤ 2 * ‖w‖ := by
    have h3 := (norm_cutPath_le (abs_neckPath_le (σ / r) (2 * a / r - 1)) (c := 0) w.1).trans
      (norm_fst_le w)
    have h4 := (norm_cutPath_le (abs_neckPath_le (-σ / r) (1 - 2 * a / r))
      (c := -(σ * (2 * r - 2 * a))) w.2).trans (norm_snd_le w)
    exact (norm_add_le _ _).trans ((add_le_add h3 h4).trans_eq (by ring))
  exact ⟨h1, h1, h2, h2⟩

private theorem abs_one_sub_le {x : ℝ} (hx : |x| ≤ 1) : |1 - x * x| ≤ 1 := by
  have h1 := (sq_le_one_iff_abs_le_one x).2 hx
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

private theorem abs_mul_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 :=
  (abs_mul x y).trans_le (mul_le_one₀ hx (abs_nonneg y) hy)

private theorem norm_cutPath_sub_le {θ : ℝ →ᵇ ℝ} (hθ : ∀ t, |θ t| ≤ 1) {s : ℝ → ℝ}
    (hs : Measurable s) {b : ℝ} (h : ∀ t, s t < b → θ t = 1) (f : SquarePaths H) :
    ‖cutPath (θ * θ) 0 f - f‖ ≤ ‖tailLp hs b f‖ := by
  have h1 : cutPath (θ * θ) 0 f + cutPath (1 - θ * θ) 0 f = f := by
    rw [← cutPath_add_apply, add_sub_cancel, cutPath_one]
  rw [← norm_neg, neg_sub, ← eq_sub_of_add_eq' h1]
  refine norm_cutPath_le_tailLp (fun t => abs_one_sub_le (hθ t)) hs (fun t ht => ?_) f
  rw [add_zero] at ht
  change 1 - θ t * θ t = 0
  rw [h t ht]
  norm_num

/-- Cutting a glued path only changes the tails. -/
private theorem norm_cut_glue_sub_le (w : SquarePaths H × SquarePaths H) :
    ‖(timePieces hσ a r).cut ((timePieces hσ a r).glue w) - w‖ ≤
      ‖tailLp (s := fun t => σ * t + 2 * a) (by fun_prop) (r / 2) w.1‖ +
        ‖tailLp (s := fun t => -σ * t) (by fun_prop) (r / 2) w.2‖ := by
  have hr : (0 : ℝ) < r := r.2
  obtain ⟨θ, hθ⟩ : ∃ θ, neckPath (σ / r) (2 * a / r - 1) = θ := ⟨_, rfl⟩
  obtain ⟨θ₁, hθ₁⟩ : ∃ θ, neckPath (-σ / r) (1 - 2 * a / r) = θ := ⟨_, rfl⟩
  obtain ⟨θ₂, hθ₂⟩ : ∃ θ, neckPath (-σ / r) (-1) = θ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, σ * (2 * r - 2 * a) = c := ⟨_, rfl⟩
  have b0 (t) : |θ t| ≤ 1 := hθ ▸ abs_neckPath_le _ _ t
  have b1 (t) : |θ₁ t| ≤ 1 := hθ₁ ▸ abs_neckPath_le _ _ t
  have b2 (t) : |θ₂ t| ≤ 1 := hθ₂ ▸ abs_neckPath_le _ _ t
  have h0 (t : ℝ) : σ / r * t + (2 * a / r - 1) = (σ * t + 2 * a) / r - 1 := by ring
  have h0' (t : ℝ) : -σ / r * t + -1 = -σ * t / r - 1 := by ring
  have h1 (t) (ht : σ * t + 2 * a < r / 2) : θ t = 1 := by
    have h2 : (σ * t + 2 * a) / r < 1 / 2 := by
      rw [div_lt_iff₀ hr]
      linarith
    rw [← hθ, neckPath_apply, h0]
    exact neckLeft_eq_one (by linarith)
  have h2 (t) (ht : 3 / 2 * r < σ * t + 2 * a) : θ t = 0 := by
    have h2 : 3 / 2 < (σ * t + 2 * a) / r := (lt_div_iff₀ hr).2 ht
    rw [← hθ, neckPath_apply, h0]
    exact neckLeft_eq_zero (by linarith)
  have h3 (t) (ht : -σ * t < r / 2) : θ₂ t = 1 := by
    have h2 : -σ * t / r < 1 / 2 := by
      rw [div_lt_iff₀ hr]
      linarith
    rw [← hθ₂, neckPath_apply, h0']
    exact neckLeft_eq_one (by linarith)
  have h4 (t) (ht : 3 / 2 * r < -σ * t) : θ₂ t = 0 := by
    have h2 : 3 / 2 < -σ * t / r := (lt_div_iff₀ hr).2 ht
    rw [← hθ₂, neckPath_apply, h0']
    exact neckLeft_eq_zero (by linarith)
  have hc1 (t : ℝ) : σ * (t + c) = σ * t + (2 * r - 2 * a) := by
    rw [← hc]
    linear_combination (2 * r - 2 * a) * hσ
  have h5 (t : ℝ) : θ₁ (t + c) = θ₂ t := by
    rw [← hθ₁, ← hθ₂, neckPath_apply, neckPath_apply]
    congr 1
    field_simp
    linear_combination -hc1 t
  let θ₃ : ℝ →ᵇ ℝ := θ.compContinuous ⟨(· + c), by fun_prop⟩
  have h6 (t) : θ₃ t = θ (t + c) := rfl
  have e1 : cutPath θ 0 (cutPath θ 0 w.1) = cutPath (θ * θ) 0 w.1 :=
    cutPath_cutPath (fun t => by rw [add_zero]; rfl) (add_zero 0) _
  have e2 : cutPath θ 0 (cutPath θ₁ (-c) w.2) = cutPath (θ * θ₁) (-c) w.2 :=
    cutPath_cutPath (fun t => by rw [add_zero]; rfl) (zero_add _) _
  have e3 : cutPath θ₂ c (cutPath θ₁ (-c) w.2) = cutPath (θ₂ * θ₂) 0 w.2 :=
    cutPath_cutPath (fun t => by rw [h5]; rfl) (add_neg_cancel c) _
  have e4 : cutPath θ₂ c (cutPath θ 0 w.1) = cutPath (θ₂ * θ₃) c w.1 :=
    cutPath_cutPath (fun t => rfl) (add_zero _) _
  have f1 : ((timePieces hσ a r).cut ((timePieces hσ a r).glue w) - w).1 =
      cutPath θ 0 (cutPath θ 0 w.1 + cutPath θ₁ (-c) w.2) - w.1 := by
    rw [← hθ, ← hθ₁, ← hc]
    rfl
  have f2 : ((timePieces hσ a r).cut ((timePieces hσ a r).glue w) - w).2 =
      cutPath θ₂ c (cutPath θ 0 w.1 + cutPath θ₁ (-c) w.2) - w.2 := by
    rw [← hθ, ← hθ₁, ← hc, ← hθ₂]
    rfl
  refine (Prod.norm_def _).trans_le (max_le ?_ ?_)
  · rw [f1, map_add, e1, e2, add_sub_right_comm]
    refine (norm_add_le _ _).trans (add_le_add (norm_cutPath_sub_le b0 _ h1 _)
      (norm_cutPath_le_tailLp (fun t => abs_mul_le (b0 t) (b1 t)) _ (fun t ht => ?_) _))
    have h7 := hc1 (t + -c)
    rw [neg_add_cancel_right] at h7
    change θ t * θ₁ t = 0
    rw [h2 t (by linarith), zero_mul]
  · rw [f2, map_add, e3, e4, add_sub_assoc]
    refine (norm_add_le _ _).trans (add_le_add (norm_cutPath_le_tailLp (fun t => abs_mul_le (b2 t)
      (b0 (t + c))) _ (fun t ht => ?_) _) (norm_cutPath_sub_le b2 _ h3 _))
    change θ₂ t * θ (t + c) = 0
    rw [h4 t (by linarith [hc1 t]), zero_mul]

private theorem inner_cut_glue (w w' : SquarePaths H × SquarePaths H) :
    ⟪w.1, ((timePieces hσ a r).cut ((timePieces hσ a r).glue w')).1⟫ +
      ⟪w.2, ((timePieces hσ a r).cut ((timePieces hσ a r).glue w')).2⟫ =
    ⟪((timePieces hσ a r).cut ((timePieces hσ a r).glue w)).1, w'.1⟫ +
      ⟪((timePieces hσ a r).cut ((timePieces hσ a r).glue w)).2, w'.2⟫ := by
  have h1 (t : ℝ) : neckPath (-σ / r) (1 - 2 * a / r) (t + σ * (2 * r - 2 * a)) =
      neckPath (-σ / r) (-1) t := by
    have h1 : (r : ℝ) ≠ 0 := r.2.ne'
    rw [neckPath_apply, neckPath_apply]
    congr 1
    field_simp
    linear_combination -(2 * r - 2 * a) * hσ
  have h2 (u : SquarePaths H) (w : SquarePaths H × SquarePaths H) :
      ⟪((timePieces hσ a r).cut u).1, w.1⟫ + ⟪((timePieces hσ a r).cut u).2, w.2⟫ =
        ⟪u, (timePieces hσ a r).glue w⟫ := by
    have h3 := inner_cutPath (θ := neckPath (σ / r) (2 * a / r - 1))
      (θ' := neckPath (σ / r) (2 * a / r - 1)) (c := 0) (fun t => by rw [add_zero]) u w.1
    rw [neg_zero] at h3
    exact (congrArg₂ (· + ·) h3 (inner_cutPath h1 u w.2)).trans (inner_add_right _ _ _).symm
  rw [h2, real_inner_comm _ w.1, real_inner_comm _ w.2, h2, real_inner_comm]

/-- **The place of the cut moves away.** -/
theorem isExhausting_timePieces [CompleteSpace H] :
    IsExhausting atTop (timePieces (H := H) hσ a) := by
  have h0 (w : SquarePaths H × SquarePaths H) : Tendsto (fun r : Ioi (0 : ℝ) =>
      ‖(timePieces hσ a r).cut ((timePieces hσ a r).glue w) - w‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ) / 2) atTop atTop :=
      Tendsto.atTop_div_const two_pos (map_val_Ioi_atTop 0).le
    have h2 := ((tendsto_tailLp (μ := volume) (s := fun t : ℝ => σ * t + 2 * a) (by fun_prop)
      w.1).comp h1).add ((tendsto_tailLp (μ := volume) (s := fun t : ℝ => -σ * t) (by fun_prop)
        w.2).comp h1)
    rw [add_zero] at h2
    exact squeeze_zero (fun _ => norm_nonneg _) (fun r => norm_cut_glue_sub_le hσ a r w) h2
  refine ⟨⟨2, .of_forall (isBoundedBy_timePieces hσ a)⟩,
    fun w => tendsto_iff_norm_sub_tendsto_zero.2 (h0 w), fun φ => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : SquarePaths H × SquarePaths H, ∀ v, φ v = ⟪w.1, v.1⟫ + ⟪w.2, v.2⟫ := by
    refine ⟨((InnerProductSpace.toDual ℝ _).symm (φ ∘L .inl ℝ _ _),
      (InnerProductSpace.toDual ℝ _).symm (φ ∘L .inr ℝ _ _)), fun v => ?_⟩
    dsimp only
    rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    refine (congrArg φ ?_).trans (map_add φ (v.1, 0) (0, v.2))
    rw [Prod.mk_add_mk, add_zero, zero_add]
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_)
    (by simpa using (h0 w).const_mul 2))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 : (φ ∘L (timePieces hσ a r).cut ∘L (timePieces hσ a r).glue - φ) v =
      ⟪((timePieces hσ a r).cut ((timePieces hσ a r).glue w) - w).1, v.1⟫ +
        ⟪((timePieces hσ a r).cut ((timePieces hσ a r).glue w) - w).2, v.2⟫ := by
    rw [Prod.fst_sub, Prod.snd_sub, inner_sub_left, inner_sub_left, sub_add_sub_comm,
      ← inner_cut_glue, ← hw, ← hw]
    rfl
  rw [h1]
  generalize (timePieces hσ a r).cut ((timePieces hσ a r).glue w) - w = z
  have h2 := (norm_inner_le_norm (𝕜 := ℝ) z.1 v.1).trans
    (mul_le_mul (norm_fst_le z) (norm_fst_le v) (norm_nonneg _) (norm_nonneg _))
  have h3 := (norm_inner_le_norm (𝕜 := ℝ) z.2 v.2).trans
    (mul_le_mul (norm_snd_le z) (norm_snd_le v) (norm_nonneg _) (norm_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add h2 h3).trans_eq (by ring))

end Pieces

end FurtherProofs.InstantonKnot
