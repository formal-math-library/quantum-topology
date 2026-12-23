/-
Bands over a diagram which lie flat in the chart of a double point.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Goldman.Diagram.Chart
import Canon.Lemmas.Goldman.Diagram.Heights
import Canon.Lemmas.Goldman.Diagram.Switch.Window
import Canon.Lemmas.Skein.SurfaceChart

/-!
# Flat bands at a double point

At a double point of a diagram seen in a crossing chart `Γ` the heights are changed to the hills
`± ε hill` in the two windows, and the vertical bands are turned until they are horizontal there.
The turn is a smooth family of band families, so the flat bands give the same framed link as the
vertical ones; in the chart `(Γ, height)` of `F × ℝ` they are the standard crossing, with the
first branch above for `ε = 1` and below for `ε = -1`.

## Main definitions and results

* `Goldman.crossWindows`: the windows of a crossing chart.
* `Goldman.crossHeights`: the changed heights, with `Goldman.IsCrossingChart.isHeights_cross`.
* `Goldman.crossBands`: the turned bands, with `Goldman.IsCrossingChart.isBandFamily_crossBands`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module

noncomputable section

namespace Goldman

open Skein (hill)

/-- The windows of a crossing chart at the scale `a` with the sign `σ`. -/
def crossWindows {n : ℕ} (i₁ : Fin n) (t₁ : ℝ) (i₂ : Fin n) (t₂ σ a : ℝ) : Windows n :=
  ⟨![i₁, i₂], ![t₁, t₂], ![a, σ * a]⟩

/-- The sign of a window: the first branch is turned up by `ε`, the second one down. -/
def windowSign (k : Fin 2) : ℝ :=
  if k = 0 then 1 else -1

/-- The point of the plane with coordinate `x` along the axis of the window `k` and with the
offset `o` across it. -/
def framePoint (σ : ℝ) (k : Fin 2) (x o : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if k = 0 then !₂[x, o] else !₂[-(σ * o), x]

/-- The heights `g` changed to the hills of height `ε` in the windows. -/
def crossHeights {n : ℕ} (W : Windows n) (g : Fin n → ℝ → ℝ) (ε : ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  (1 - W.lift (fun _ => cutoff) i t) * g i t +
    ε * W.lift (fun k x => windowSign k * hill x) i t

open Classical in
/-- The points of `F` of the bands turned by the amount `u`. -/
def crossBase {F : Type*} {n : ℕ} (W : Windows n) (σ : ℝ) (γ : Fin n → ℝ → F)
    (Γ : EuclideanSpace ℝ (Fin 2) → F) (u : ℝ) (i : Fin n) (t s : ℝ) : F :=
  if h : ∃ p : Fin 2 × ℝ, |p.2| < 4 ∧ W.Mem p.1 p.2 i t then
    Γ (framePoint σ h.choose.1 h.choose.2 (u * cutoff h.choose.2 * s / 4))
  else γ i t

/-- The bands with heights `g` turned by the amount `u`: vertical of half-height `r` for `u = 0`,
horizontal in the middle of the windows for `u = 1`. -/
def crossBands {F : Type*} {n : ℕ} (W : Windows n) (σ : ℝ) (γ : Fin n → ℝ → F)
    (Γ : EuclideanSpace ℝ (Fin 2) → F) (g : Fin n → ℝ → ℝ) (r u : ℝ) (i : Fin n) (p : ℝ × ℝ) :
    F × ℝ :=
  (crossBase W σ γ Γ u i p.1 p.2,
    g i p.1 + (1 - u * W.lift (fun _ => cutoff) i p.1) * r * p.2)

/-- The cut-off, as a function of the windows, vanishes for `|x| ≥ 4`. -/
theorem cutoff_windows (k : Fin 2) (x : ℝ) (hx : 4 ≤ |x|) : (fun _ => cutoff) k x = 0 :=
  cutoff_eq_zero (by linarith)

/-- The signed hills vanish for `|x| ≥ 4`. -/
theorem hill_windows (k : Fin 2) (x : ℝ) (hx : 4 ≤ |x|) :
    (fun k x => windowSign k * hill x) k x = 0 := by
  simp [Skein.hill_of_one_le (show 1 ≤ |x| by linarith)]

/-- The hill is at least `1 / 2` on `[-1/2, 1/2]`. -/
theorem half_le_hill {x : ℝ} (hx : |x| ≤ 1 / 2) : 1 / 2 ≤ hill x := by
  have h : Real.smoothTransition (1 / 2) ≤ Real.smoothTransition (1 - x * x) :=
    Real.smoothTransition.monotone (by nlinarith [sq_abs x, abs_nonneg x])
  rwa [Real.smoothTransition_half] at h

/-- A band map into the chart with a coordinate which moves with the parameter, and with a
cross-section which is not constant, has injective differential. -/
theorem injective_fderiv_of_coord {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {t s : ℝ}
    (hf : DifferentiableAt ℝ f (t, s)) {l : Fin 3} {x c : ℝ} (hc : c ≠ 0)
    (hl : ∀ q : ℝ × ℝ, f q l = x + (q.1 - t) / c) {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0)
    (hs : HasDerivAt (fun s' => f (t, s')) w s) : Injective (fderiv ℝ f (t, s)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => f q l)
      ((EuclideanSpace.proj l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ f (t, s)))
      (t, s) :=
    (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp _ hf.hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => f q l) (c⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) (t, s) := by
    simp only [hl, div_eq_inv_mul]
    exact (((hasFDerivAt_fst).sub_const t).const_mul c⁻¹).const_add x
  have h3 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (h1.unique h2)
  have hv1 : v.1 = 0 := by simpa [hv, hc] using h3.symm
  have h4 : HasDerivAt (fun s' => f (t, s')) (fderiv ℝ f (t, s) (0, 1)) s :=
    hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))
  have hv' : v = v.2 • ((0, 1) : ℝ × ℝ) := Prod.ext (by simp [hv1]) (by simp)
  rw [hv', map_smul, ← hs.unique h4, smul_eq_zero] at hv
  rcases hv with h5 | h5
  · exact Prod.ext hv1 h5
  · exact absurd h5 hw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold J ∞ F] {o : Manifold.Orientation J F} {n : ℕ} {γ : Fin n → ℝ → F}
  {i₁ i₂ : Fin n} {t₁ t₂ σ a : ℝ} {Γ : EuclideanSpace ℝ (Fin 2) → F}

namespace IsCrossingChart

/-- The windows of a crossing chart are separated. -/
theorem isSeparated (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) :
    (crossWindows i₁ t₁ i₂ t₂ σ a).IsSeparated := by
  have hσ : σ ≠ 0 := fun h => by simpa [h] using hΓ.abs_sign
  refine ⟨fun k => ?_, fun k => ?_, fun x y hx hy => ?_⟩
  · fin_cases k
    · simpa [crossWindows] using hΓ.pos.ne'
    · simpa [crossWindows] using And.intro hσ hΓ.pos.ne'
  · fin_cases k
    · simpa [crossWindows, abs_of_pos hΓ.pos] using hΓ.small
    · simpa [crossWindows, abs_mul, hΓ.abs_sign, abs_of_pos hΓ.pos] using hΓ.small
  · simp only [crossWindows, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine hΓ.windows _ _ ?_ ?_
    · rw [abs_mul, abs_of_pos hΓ.pos]
      nlinarith [hΓ.pos]
    · rw [abs_mul, abs_mul, hΓ.abs_sign, one_mul, abs_of_pos hΓ.pos]
      nlinarith [hΓ.pos]

/-- A parameter in a window is the point of the axis of the window. -/
theorem apply_of_mem (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ)
    {k : Fin 2} {x : ℝ} {i : Fin n} {t : ℝ} (hx : |x| ≤ 4)
    (hk : (crossWindows i₁ t₁ i₂ t₂ σ a).Mem k x i t) : γ i t = Γ (framePoint σ k x 0) := by
  rw [h.apply_eq_of_sameParam hk]
  fin_cases k
  · simpa [crossWindows, framePoint] using hΓ.axis_fst x hx
  · simpa [crossWindows, framePoint] using hΓ.axis_snd x hx

/-- The base point of a turned band in a window. -/
theorem crossBase_of_mem (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ)
    {k : Fin 2} {x : ℝ} {i : Fin n} {t : ℝ} (hx : |x| ≤ 4)
    (hk : (crossWindows i₁ t₁ i₂ t₂ σ a).Mem k x i t) (u s : ℝ) :
    crossBase (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ u i t s =
      Γ (framePoint σ k x (u * cutoff x * s / 4)) := by
  unfold crossBase
  split_ifs with hex
  · obtain ⟨h1, h2⟩ := hex.choose_spec
    obtain ⟨rfl, rfl⟩ := hΓ.isSeparated.unique (by linarith) (by linarith) hk h2
    rfl
  · have hx4 : 4 ≤ |x| := not_lt.1 fun hlt => hex ⟨(k, x), hlt, hk⟩
    rw [cutoff_eq_zero (by linarith), mul_zero, zero_mul, zero_div, hΓ.apply_of_mem h hx hk]

/-- Where the turn vanishes the base point of a band is the point of the curve. -/
theorem crossBase_of_eq_zero (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ)
    {u s : ℝ} {i : Fin n} {t : ℝ}
    (h0 : u * (crossWindows i₁ t₁ i₂ t₂ σ a).lift (fun _ => cutoff) i t * s = 0) :
    crossBase (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ u i t s = γ i t := by
  by_cases hex : ∃ p : Fin 2 × ℝ, |p.2| < 4 ∧ (crossWindows i₁ t₁ i₂ t₂ σ a).Mem p.1 p.2 i t
  · obtain ⟨⟨k, x⟩, hx, hk⟩ := hex
    rw [hΓ.crossBase_of_mem h hx.le hk, hΓ.apply_of_mem h hx.le hk]
    rw [hΓ.isSeparated.lift_of_mem cutoff_windows (by linarith) hk] at h0
    rw [h0, zero_div]
  · unfold crossBase
    exact dif_neg hex

/-- Near a parameter in no window, no parameter has a coordinate in `[-15/4, 15/4]`. -/
theorem eventually_not_mem (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) {i : Fin n} {t : ℝ}
    (hno : ∀ k x, |x| < 4 → ¬ (crossWindows i₁ t₁ i₂ t₂ σ a).Mem k x i t) :
    ∀ᶠ t' in 𝓝 t, ∀ k x, (crossWindows i₁ t₁ i₂ t₂ σ a).Mem k x i t' → 15 / 4 ≤ |x| := by
  filter_upwards [Metric.ball_mem_nhds t (show 0 < a / 5 by have := hΓ.pos; positivity)]
    with t' ht' k x hk
  rw [Metric.mem_ball, Real.dist_eq] at ht'
  by_contra hlt
  push Not at hlt
  have hstep : |(crossWindows i₁ t₁ i₂ t₂ σ a).step k| = a := by
    fin_cases k <;> simp [crossWindows, abs_mul, hΓ.abs_sign, abs_of_pos hΓ.pos]
  have hne := hΓ.isSeparated.step_ne_zero k
  obtain ⟨hi, m, hm⟩ := hk
  refine hno k (x + (t - t') / (crossWindows i₁ t₁ i₂ t₂ σ a).step k) ?_ ⟨hi, m, ?_⟩
  · have h1 : |(t - t') / (crossWindows i₁ t₁ i₂ t₂ σ a).step k| < 1 / 5 := by
      rw [abs_div, hstep, div_lt_iff₀ hΓ.pos, abs_sub_comm]
      linarith
    linarith [abs_add_le x ((t - t') / (crossWindows i₁ t₁ i₂ t₂ σ a).step k)]
  · rw [mul_add, mul_div_cancel₀ _ hne]
    linarith

/-- Near a parameter in a window, the coordinate moves with the parameter. -/
theorem eventually_mem (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) {k : Fin 2} {x : ℝ}
    {i : Fin n} {t : ℝ} (hx : |x| < 4) (hk : (crossWindows i₁ t₁ i₂ t₂ σ a).Mem k x i t) :
    ∀ᶠ t' in 𝓝 t, |x + (t' - t) / (crossWindows i₁ t₁ i₂ t₂ σ a).step k| < 4 ∧
      (crossWindows i₁ t₁ i₂ t₂ σ a).Mem k
        (x + (t' - t) / (crossWindows i₁ t₁ i₂ t₂ σ a).step k) i t' := by
  obtain ⟨hi, m, hm⟩ := hk
  have hne := hΓ.isSeparated.step_ne_zero k
  have hc : ContinuousAt
      (fun t' => |x + (t' - t) / (crossWindows i₁ t₁ i₂ t₂ σ a).step k|) t := by fun_prop
  filter_upwards [hc.eventually_lt continuousAt_const (by simpa using hx)] with t' ht'
  refine ⟨ht', hi, m, ?_⟩
  rw [mul_add, mul_div_cancel₀ _ hne]
  linarith

/-- The turned bands are smooth in the turn and the point of the plane. -/
theorem contMDiff_crossBands (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ)
    {g : Fin n → ℝ → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i)) (r : ℝ) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (J.prod 𝓘(ℝ, ℝ)) ∞ fun p : ℝ × ℝ × ℝ =>
      crossBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g r p.1 i p.2 := by
  set W := crossWindows i₁ t₁ i₂ t₂ σ a with hW
  have hX : ContDiff ℝ ∞ (W.lift (fun _ => cutoff) i) :=
    hΓ.isSeparated.contDiff_lift (fun _ => contDiff_cutoff) cutoff_windows i
  have hbase : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ fun p : ℝ × ℝ × ℝ =>
      crossBase W σ γ Γ p.1 i p.2.1 p.2.2 := by
    rintro ⟨u, t, s⟩
    have ht : Tendsto (fun p : ℝ × ℝ × ℝ => p.2.1) (𝓝 (u, t, s)) (𝓝 t) :=
      (continuous_fst.comp continuous_snd).tendsto _
    by_cases hex : ∃ k x, |x| < 4 ∧ W.Mem k x i t
    · obtain ⟨k, x, hx, hk⟩ := hex
      have hloc : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (u, t, s), crossBase W σ γ Γ p.1 i p.2.1 p.2.2 =
          Γ (framePoint σ k (x + (p.2.1 - t) / W.step k)
            (p.1 * cutoff (x + (p.2.1 - t) / W.step k) * p.2.2 / 4)) :=
        (ht.eventually (hΓ.eventually_mem hx hk)).mono fun p hp =>
          hΓ.crossBase_of_mem h hp.1.le hp.2 _ _
      refine ContMDiffAt.congr_of_eventuallyEq (hΓ.contMDiff.comp ?_).contMDiffAt hloc
      refine ContDiff.contMDiff ?_
      have hx' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => x + (p.2.1 - t) / W.step k := by fun_prop
      have ho : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
          p.1 * cutoff (x + (p.2.1 - t) / W.step k) * p.2.2 / 4 :=
        ((contDiff_fst.mul (contDiff_cutoff.comp hx')).mul
          (contDiff_snd.comp contDiff_snd)).div_const _
      rw [contDiff_euclidean]
      intro l
      unfold framePoint
      fin_cases k <;> fin_cases l <;> simp
      · exact hx'
      · exact ho
      · exact (contDiff_const.mul ho).neg
      · exact hx'
    · push Not at hex
      have hloc : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (u, t, s),
          crossBase W σ γ Γ p.1 i p.2.1 p.2.2 = γ i p.2.1 := by
        refine (ht.eventually (hΓ.eventually_not_mem hex)).mono fun p hp => ?_
        refine hΓ.crossBase_of_eq_zero h ?_
        by_contra hne
        obtain ⟨k, x, -, hk, hk0⟩ := hΓ.isSeparated.exists_mem_of_lift_ne_zero cutoff_windows
          (i := i) (t := p.2.1) fun h0 => hne (by rw [h0, mul_zero, zero_mul])
        exact hk0 (cutoff_eq_zero (by linarith [hp k x hk]))
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hloc
      exact ((h.contMDiff i).comp
        (contDiff_fst.comp contDiff_snd : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
          p.2.1).contMDiff).contMDiffAt
  refine hbase.prodMk (ContDiff.contMDiff ?_)
  exact ((hg i).comp (contDiff_fst.comp contDiff_snd)).add
    (((contDiff_const.sub (contDiff_fst.mul (hX.comp (contDiff_fst.comp contDiff_snd)))).mul
      contDiff_const).mul (contDiff_snd.comp contDiff_snd))

/-- The turned bands have period one along the curves. -/
theorem crossBands_periodic (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ)
    {g : Fin n → ℝ → ℝ} (hg : ∀ i, Periodic (g i) 1) (r u : ℝ) (i : Fin n) (t s : ℝ) :
    crossBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g r u i (t + 1, s) =
      crossBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g r u i (t, s) := by
  set W := crossWindows i₁ t₁ i₂ t₂ σ a with hW
  refine Prod.ext ?_ ?_
  · show crossBase W σ γ Γ u i (t + 1) s = crossBase W σ γ Γ u i t s
    by_cases hex : ∃ k x, |x| < 4 ∧ W.Mem k x i t
    · obtain ⟨k, x, hx, hk⟩ := hex
      have hk' : W.Mem k x i (t + 1) := hk.trans ⟨rfl, 1, by norm_num⟩
      rw [hΓ.crossBase_of_mem h hx.le hk, hΓ.crossBase_of_mem h hx.le hk']
    · push Not at hex
      have hex' : ∀ k x, |x| < 4 → ¬ W.Mem k x i (t + 1) := fun k x hx hk =>
        hex k x hx (hk.trans ⟨rfl, -1, by push_cast; ring⟩)
      rw [hΓ.crossBase_of_eq_zero h
          (by rw [hΓ.isSeparated.lift_of_forall_not_mem cutoff_windows hex', mul_zero, zero_mul]),
        hΓ.crossBase_of_eq_zero h
          (by rw [hΓ.isSeparated.lift_of_forall_not_mem cutoff_windows hex, mul_zero, zero_mul]),
        h.periodic i t]
  · show g i (t + 1) + (1 - u * W.lift _ i (t + 1)) * r * s = g i t + (1 - u * W.lift _ i t) * r * s
    rw [hg i t, Windows.periodic_lift _ i t]

/-- The turned bands at `u = 0` are the vertical bands. -/
theorem crossBands_zero (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ)
    (g : Fin n → ℝ → ℝ) (r : ℝ) :
    crossBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g r 0 = liftBands γ g r := by
  funext i p
  simp only [crossBands, liftBands_apply, zero_mul, sub_zero, one_mul]
  rw [hΓ.crossBase_of_eq_zero h (by rw [zero_mul, zero_mul])]

/-- A changed height at a double point: either both parameters keep their heights, or the double
point is the centre of the two windows and the parameters are its branches. -/
theorem crossHeights_meeting (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ)
    (g : Fin n → ℝ → ℝ) (ε : ℝ) {i j : Fin n} {t t' : ℝ} (heq : γ i t = γ j t')
    (hne : ¬ SameParam i t j t') :
    (crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε i t = g i t ∧
      crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε j t' = g j t' ∧
      ¬ SameParam i₁ t₁ i t ∧ ¬ SameParam i₂ t₂ i t) ∨
    (SameParam i₁ t₁ i t ∧ SameParam i₂ t₂ j t' ∧
      crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε i t = ε ∧
      crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε j t' = -ε) ∨
    (SameParam i₂ t₂ i t ∧ SameParam i₁ t₁ j t' ∧
      crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε i t = -ε ∧
      crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε j t' = ε) := by
  set W := crossWindows i₁ t₁ i₂ t₂ σ a with hW
  have hsep := hΓ.isSeparated
  have hval : ∀ k i t, W.Mem k 0 i t → crossHeights W g ε i t = ε * windowSign k := by
    intro k i t hk
    rw [crossHeights, hsep.lift_of_mem cutoff_windows (by simp) hk,
      hsep.lift_of_mem hill_windows (by simp) hk, cutoff_eq_one (by simp), Skein.hill_zero]
    ring
  have hstep : ∀ k x, |x| < 4 → |W.step k * x| ≤ 5 * a := by
    intro k x hx
    have hs : |W.step k| = a := by
      fin_cases k <;> simp [hW, crossWindows, abs_mul, hΓ.abs_sign, abs_of_pos hΓ.pos]
    rw [abs_mul, hs]
    nlinarith [hΓ.pos]
  have hkey : ∀ i t j t', γ i t = γ j t' → ¬ SameParam i t j t' →
      (∀ k x, |x| < 4 → ¬ W.Mem k x i t) ∨ (W.Mem 0 0 i t ∧ W.Mem 1 0 j t') ∨
        (W.Mem 1 0 i t ∧ W.Mem 0 0 j t') := by
    intro i t j t' heq hne
    by_cases hex : ∀ k x, |x| < 4 → ¬ W.Mem k x i t
    · exact Or.inl hex
    · push Not at hex
      obtain ⟨k, x, hx, hk⟩ := hex
      obtain ⟨hi, m, hm⟩ := hk
      have hsp : SameParam (W.idx k) (W.time k + W.step k * x) i t := ⟨hi, m, hm⟩
      have hγ : γ (W.idx k) (W.time k + W.step k * x) = γ j t' := by
        rw [← heq]
        exact (h.apply_eq_of_sameParam hsp).symm
      have hne' : ¬ SameParam (W.idx k) (W.time k + W.step k * x) j t' := fun h' =>
        hne (hsp.symm.trans h')
      fin_cases k
      · obtain ⟨hd, hj⟩ := hΓ.only_fst (W.step 0 * x) j t' (hstep 0 x hx) hγ hne'
        have hx0 : x = 0 := (mul_eq_zero.1 hd).resolve_left (hsep.step_ne_zero 0)
        subst hx0
        exact Or.inr (Or.inl ⟨hsp, by simpa [hW, crossWindows, Windows.Mem] using hj⟩)
      · obtain ⟨hd, hj⟩ := hΓ.only_snd (W.step 1 * x) j t' (hstep 1 x hx) hγ hne'
        have hx0 : x = 0 := (mul_eq_zero.1 hd).resolve_left (hsep.step_ne_zero 1)
        subst hx0
        exact Or.inr (Or.inr ⟨hsp, by simpa [hW, crossWindows, Windows.Mem] using hj⟩)
  have hout : ∀ i t, (∀ k x, |x| < 4 → ¬ W.Mem k x i t) →
      crossHeights W g ε i t = g i t := by
    intro i t hno
    rw [crossHeights, hsep.lift_of_forall_not_mem cutoff_windows hno,
      hsep.lift_of_forall_not_mem hill_windows hno]
    ring
  rcases hkey i t j t' heq hne with hno | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hkey j t' i t heq.symm (fun hs => hne hs.symm) with hno' | ⟨-, h2⟩ | ⟨-, h2⟩
    · refine Or.inl ⟨hout i t hno, hout j t' hno', fun hs => hno 0 0 (by norm_num) ?_,
        fun hs => hno 1 0 (by norm_num) ?_⟩
      · simpa [hW, crossWindows, Windows.Mem] using hs
      · simpa [hW, crossWindows, Windows.Mem] using hs
    · exact absurd h2 (hno 1 0 (by norm_num))
    · exact absurd h2 (hno 0 0 (by norm_num))
  · refine Or.inr (Or.inl ⟨by simpa [hW, crossWindows, Windows.Mem] using h1,
      by simpa [hW, crossWindows, Windows.Mem] using h2, ?_, ?_⟩)
    · simpa [windowSign] using hval 0 i t h1
    · simpa [windowSign] using hval 1 j t' h2
  · refine Or.inr (Or.inr ⟨by simpa [hW, crossWindows, Windows.Mem] using h1,
      by simpa [hW, crossWindows, Windows.Mem] using h2, ?_, ?_⟩)
    · simpa [windowSign] using hval 1 i t h1
    · simpa [windowSign] using hval 0 j t' h2

/-- The changed heights are smooth and have period one. -/
theorem contDiff_crossHeights (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) {g : Fin n → ℝ → ℝ}
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hgp : ∀ i, Periodic (g i) 1) (ε : ℝ) (i : Fin n) :
    ContDiff ℝ ∞ (crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε i) ∧
      Periodic (crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε i) 1 := by
  have h1 := hΓ.isSeparated.contDiff_lift (fun _ => contDiff_cutoff) cutoff_windows i
  have h2 := hΓ.isSeparated.contDiff_lift
    (f := fun k x => windowSign k * hill x) (fun _ => contDiff_const.mul Skein.contDiff_hill)
    hill_windows i
  refine ⟨((contDiff_const.sub h1).mul (hg i)).add (contDiff_const.mul h2), fun t => ?_⟩
  simp only [crossHeights]
  rw [Windows.periodic_lift _ i t, Windows.periodic_lift _ i t, hgp i t]

/-- The changed heights are heights. -/
theorem isHeights_cross (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ)
    {g : Fin n → ℝ → ℝ} (hg : IsHeights γ g) {ε : ℝ} (hε : ε ≠ 0) :
    IsHeights γ (crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε) := by
  refine ⟨fun i => (hΓ.contDiff_crossHeights hg.contDiff hg.periodic ε i).1,
    fun i => (hΓ.contDiff_crossHeights hg.contDiff hg.periodic ε i).2,
    fun i t j t' heq hne => ?_⟩
  rcases hΓ.crossHeights_meeting h g ε heq hne with ⟨h1, h2, -⟩ | ⟨-, -, h1, h2⟩ | ⟨-, -, h1, h2⟩
  · rw [h1, h2]
    exact hg.ne i t j t' heq hne
  · rw [h1, h2]
    exact fun hh => hε (by linarith)
  · rw [h1, h2]
    exact fun hh => hε (by linarith)

/-- When the first branch is above for `g` and `ε` is positive, or below and `ε` is negative,
the changed heights have the order of `g`. -/
theorem sameOrder_cross (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ)
    {g : Fin n → ℝ → ℝ} (hg : IsHeights γ g) {ε : ℝ} (hε : 0 < ε * (g i₁ t₁ - g i₂ t₂)) :
    SameOrder γ g (crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε) := by
  have hper : ∀ {i j : Fin n} {t t' : ℝ}, SameParam i t j t' → g j t' = g i t := by
    rintro i j t t' ⟨rfl, k, rfl⟩
    simpa using (hg.periodic i).int_mul k t
  intro i t j t' heq hne hlt
  rcases hΓ.crossHeights_meeting h g ε heq hne with ⟨h1, h2, -⟩ | ⟨hi, hj, h1, h2⟩ |
      ⟨hi, hj, h1, h2⟩
  · rwa [h1, h2]
  · rw [h1, h2]
    rw [hper hi, hper hj] at hlt
    nlinarith
  · rw [h1, h2]
    rw [hper hi, hper hj] at hlt
    nlinarith

/-- A changed height in the middle of a window. -/
theorem crossHeights_of_mem (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ)
    (g : Fin n → ℝ → ℝ) (ε : ℝ) {k : Fin 2} {x : ℝ} {i : Fin n} {t : ℝ} (hx : |x| ≤ 3)
    (hk : (crossWindows i₁ t₁ i₂ t₂ σ a).Mem k x i t) :
    crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε i t = ε * (windowSign k * hill x) := by
  rw [crossHeights, hΓ.isSeparated.lift_of_mem cutoff_windows (by linarith) hk,
    hΓ.isSeparated.lift_of_mem hill_windows (by linarith) hk, cutoff_eq_one hx]
  ring

/-- The chart `(Γ, height)` of `F × ℝ` is an oriented ball. -/
theorem isOrientedBall_chart [FiniteDimensional ℝ E] (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) :
    Skein.IsOrientedBall (o.prod Manifold3.realLine)
      fun p : EuclideanSpace ℝ (Fin 3) => (Γ !₂[p 0, p 1], p 2) :=
  Skein.isOrientedBall_surfaceChart hΓ.contMDiff hΓ.preserves hΓ.injective.injOn

/-- The chart `(Γ, height)` has bijective differential. -/
theorem bijective_mfderiv_chart [FiniteDimensional ℝ E] (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod 𝓘(ℝ, ℝ))
      (fun p : EuclideanSpace ℝ (Fin 3) => (Γ !₂[p 0, p 1], p 2)) p) := by
  obtain ⟨A, hA, -⟩ := hΓ.isOrientedBall_chart.2.1 p
  have : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod 𝓘(ℝ, ℝ))
      (fun p : EuclideanSpace ℝ (Fin 3) => (Γ !₂[p 0, p 1], p 2)) p) = A :=
    funext fun v => (hA v).symm
  rw [this]
  exact A.bijective

/-- The points of the chart of a crossing are interior points. -/
theorem isInteriorPoint_apply (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ)
    (q : EuclideanSpace ℝ (Fin 2)) : J.IsInteriorPoint (Γ q) := by
  obtain ⟨A, hA, -⟩ := hΓ.preserves q
  refine (hΓ.contMDiff.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    ?_ BoundarylessManifold.isInteriorPoint
  rw [show ⇑(mfderiv (𝓡 2) J Γ q) = A from funext fun v => (hA v).symm]
  exact A.surjective

/-- **The turned bands form a band family.** -/
theorem isBandFamily_crossBands [FiniteDimensional ℝ E] (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ)
    {g : Fin n → ℝ → ℝ} (hg : IsHeights γ g) {ε : ℝ} (hε : |ε| = 1) {r : ℝ}
    (hr : IsGap γ (crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε) r) (hr4 : r ≤ 1 / 4)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Skein.IsBandFamily (J.prod 𝓘(ℝ, ℝ))
      (crossBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ
        (crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε) r u) := by
  set W := crossWindows i₁ t₁ i₂ t₂ σ a with hW
  set G := crossHeights W g ε with hG
  have hsep := hΓ.isSeparated
  have hGs := fun i => hΓ.contDiff_crossHeights hg.contDiff hg.periodic ε i
  have hsm := hΓ.contMDiff_crossBands h (fun i => (hGs i).1) r
  have hσσ : σ * σ = 1 := by
    rcases (abs_eq zero_le_one).1 hΓ.abs_sign with h' | h' <;> rw [h'] <;> norm_num
  have hchi : ∀ x, 0 ≤ u * cutoff x ∧ u * cutoff x ≤ 1 := fun x =>
    ⟨mul_nonneg hu.1 (cutoff_mem_Icc x).1,
      mul_le_one₀ hu.2 (cutoff_mem_Icc x).1 (cutoff_mem_Icc x).2⟩
  refine ⟨fun i => ?_, fun i t s => hΓ.crossBands_periodic h (fun i => (hGs i).2) r u i t s,
    fun i t s hs => ?_, fun i j t s t' s' hs hs' heq => ?_, fun i t s _ => ?_⟩
  · exact (hsm i).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun p : ℝ × ℝ => (u, p)).contMDiff
  · by_cases hex : ∃ k x, |x| < 4 ∧ W.Mem k x i t
    · obtain ⟨k, x, hx, hk⟩ := hex
      set Φ : EuclideanSpace ℝ (Fin 3) → F × ℝ := fun p => (Γ !₂[p 0, p 1], p 2) with hΦ
      set f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
        !₂[framePoint σ k (x + (q.1 - t) / W.step k)
            (u * cutoff (x + (q.1 - t) / W.step k) * q.2 / 4) 0,
          framePoint σ k (x + (q.1 - t) / W.step k)
            (u * cutoff (x + (q.1 - t) / W.step k) * q.2 / 4) 1,
          G i q.1 + (1 - u * W.lift (fun _ => cutoff) i q.1) * r * q.2] with hf
      have hx' : ContDiff ℝ ∞ fun q : ℝ × ℝ => x + (q.1 - t) / W.step k := by fun_prop
      have ho : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
          u * cutoff (x + (q.1 - t) / W.step k) * q.2 / 4 :=
        ((contDiff_const.mul (contDiff_cutoff.comp hx')).mul contDiff_snd).div_const _
      have hh : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
          G i q.1 + (1 - u * W.lift (fun _ => cutoff) i q.1) * r * q.2 :=
        ((hGs i).1.comp contDiff_fst).add (((contDiff_const.sub (contDiff_const.mul
          ((hsep.contDiff_lift (fun _ => contDiff_cutoff) cutoff_windows i).comp
            contDiff_fst))).mul contDiff_const).mul contDiff_snd)
      have hfs : ContDiff ℝ ∞ f := by
        rw [contDiff_euclidean]
        intro l
        simp only [hf, framePoint]
        fin_cases k <;> fin_cases l <;> simp
        · exact hx'
        · exact ho
        · exact hh
        · exact (contDiff_const.mul ho).neg
        · exact hx'
        · exact hh
      have hloc : (fun q : ℝ × ℝ => crossBands W σ γ Γ G r u i q) =ᶠ[𝓝 (t, s)] Φ ∘ f := by
        filter_upwards [(continuous_fst.tendsto (t, s)).eventually (hΓ.eventually_mem hx hk)]
          with q hq
        refine Prod.ext ?_ ?_
        · show crossBase W σ γ Γ u i q.1 q.2 = _
          rw [hΓ.crossBase_of_mem h hq.1.le hq.2]
          simp only [hΦ, hf, comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          congr 1
          ext l
          fin_cases l <;> simp [hW]
        · simp [hΦ, hf, crossBands]
      rw [hloc.mfderiv_eq]
      have hΦd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod 𝓘(ℝ, ℝ)) Φ
          (f (t, s)) := hΓ.isOrientedBall_chart.1.mdifferentiableAt (by simp)
      rw [mfderiv_comp (t, s) hΦd (hfs.contMDiff.mdifferentiableAt (by simp))]
      refine (hΓ.bijective_mfderiv_chart _).1.comp ?_
      rw [mfderiv_eq_fderiv]
      have hXt : W.lift (fun _ => cutoff) i t = cutoff x :=
        hsep.lift_of_mem cutoff_windows (by linarith) hk
      set w : EuclideanSpace ℝ (Fin 3) :=
        !₂[(if k = 0 then 0 else -(σ * (u * cutoff x / 4))),
          (if k = 0 then u * cutoff x / 4 else 0), (1 - u * cutoff x) * r] with hw
      refine injective_fderiv_of_coord (hfs.differentiable (by simp) _)
        (l := if k = 0 then 0 else 1) (x := x) (hsep.step_ne_zero k) (fun q => ?_) (w := w) ?_ ?_
      · fin_cases k <;> simp [hf, hW, framePoint]
      · intro h0
        have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) h0
        have hu1 : u * cutoff x = 1 := by
          simp [hw, hr.1.ne'] at h2
          linarith
        fin_cases k
        · have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h0
          simp [hw, hu1] at h1
        · have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h0
          simp [hw, hu1] at h1
          rw [h1, mul_zero] at hσσ
          exact zero_ne_one hσσ
      · refine (hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun l => ?_) :
          HasFDerivAt (fun s' => f (t, s')) (ContinuousLinearMap.toSpanSingleton ℝ w) s).hasDerivAt.congr_deriv
          (by simp)
        refine (HasDerivAt.hasFDerivAt (?_ : HasDerivAt (fun s' => f (t, s') l) (w l) s)
          ).hasFDerivWithinAt.congr_fderiv (by ext; simp)
        fin_cases k <;> fin_cases l <;> simp [hf, hw, framePoint, hXt]
        · exact hasDerivAt_const _ _
        · simpa using (((hasDerivAt_id s).const_mul (u * cutoff x)).div_const 4)
        · simpa using ((hasDerivAt_id s).const_mul ((1 - u * cutoff x) * r)).const_add (G i t)
        · exact ((((hasDerivAt_id s).const_mul (u * cutoff x)).div_const 4).const_mul σ).neg
            |>.congr_deriv (by simp)
        · exact hasDerivAt_const _ _
        · simpa using ((hasDerivAt_id s).const_mul ((1 - u * cutoff x) * r)).const_add (G i t)
    · push Not at hex
      have hloc : (fun q : ℝ × ℝ => crossBands W σ γ Γ G r u i q) =ᶠ[𝓝 (t, s)]
          liftBands γ G r i := by
        filter_upwards [(continuous_fst.tendsto (t, s)).eventually (hΓ.eventually_not_mem hex)]
          with q hq
        have hX0 : W.lift (fun _ => cutoff) i q.1 = 0 := by
          by_contra hne
          obtain ⟨k, x, -, hk, hk0⟩ := hsep.exists_mem_of_lift_ne_zero cutoff_windows hne
          exact hk0 (cutoff_eq_zero (by linarith [hq k x hk]))
        refine Prod.ext ?_ ?_
        · exact hΓ.crossBase_of_eq_zero h (by rw [hX0, mul_zero, zero_mul])
        · simp [crossBands, hX0]
      rw [hloc.mfderiv_eq]
      exact Skein.mfderiv_verticalBand_injective hr.1.ne'
        ((h.contMDiff i).mdifferentiableAt (by simp)) ((hGs i).1.differentiable (by simp) _)
        (h.mfderiv_ne_zero i t)
  · have h1 : crossBase W σ γ Γ u i t s = crossBase W σ γ Γ u j t' s' := congrArg Prod.fst heq
    have h2 : G i t + (1 - u * W.lift (fun _ => cutoff) i t) * r * s =
        G j t' + (1 - u * W.lift (fun _ => cutoff) j t') * r * s' := congrArg Prod.snd heq
    -- a turned point is no point of the curves turned by nothing
    have key : ∀ {i j : Fin n} {t t' s s' : ℝ}, |s| ≤ 1 →
        crossBase W σ γ Γ u i t s = crossBase W σ γ Γ u j t' s' →
        u * W.lift (fun _ => cutoff) i t ≠ 0 → u * W.lift (fun _ => cutoff) j t' = 0 → False := by
      intro i j t t' s s' hs h1 hi hj
      rw [hΓ.crossBase_of_eq_zero h (u := u) (s := s') (i := j) (t := t') (by rw [hj, zero_mul])]
        at h1
      obtain ⟨k, x, -, hk, hk0⟩ := hsep.exists_mem_of_lift_ne_zero cutoff_windows
        (right_ne_zero_of_mul hi)
      have hx : |x| ≤ 7 / 2 := le_of_lt (not_le.1 fun h' => hk0 (cutoff_eq_zero h'))
      rw [hΓ.crossBase_of_mem h (by linarith) hk] at h1
      rw [hsep.lift_of_mem cutoff_windows (by linarith) hk] at hi
      set d := u * cutoff x * s / 4 with hd
      have hdle : |d| ≤ 1 / 4 := by
        rw [hd, abs_div, abs_mul, abs_of_nonneg (hchi x).1, abs_of_pos (by norm_num : (0:ℝ) < 4)]
        have := mul_le_one₀ (hchi x).2 (abs_nonneg s) hs
        linarith
      have hbox := hΓ.box j t' _ ?_ h1.symm
      · have hmem : ∃ l y, |y| ≤ 7 / 2 ∧ W.Mem l y j t' ∧
            ((l = k ∧ y = x ∧ d = 0) ∨ (l ≠ k ∧ |y| ≤ 1 / 4)) := by
          have hσd : |σ * d| ≤ 1 / 4 := by rwa [abs_mul, hΓ.abs_sign, one_mul]
          rcases hbox with ⟨hq, hsp⟩ | ⟨hq, hsp⟩ <;> fin_cases k <;>
            simp [framePoint] at hq hsp
          · exact ⟨0, x, hx, by simpa [hW, crossWindows, Windows.Mem] using hsp,
              Or.inl ⟨rfl, rfl, hq⟩⟩
          · refine ⟨0, -(σ * d), by rw [abs_neg]; linarith,
              by simpa [hW, crossWindows, Windows.Mem] using hsp, Or.inr ⟨by decide, ?_⟩⟩
            rw [abs_neg]; exact hσd
          · exact ⟨1, d, by linarith, by simpa [hW, crossWindows, Windows.Mem, mul_assoc] using hsp,
              Or.inr ⟨by decide, hdle⟩⟩
          · refine ⟨1, x, hx, by simpa [hW, crossWindows, Windows.Mem, mul_assoc] using hsp,
              Or.inl ⟨rfl, rfl, ?_⟩⟩
            rcases hq with h' | h'
            · exact absurd h' (fun h0 => by rw [h0, mul_zero] at hσσ; exact zero_ne_one hσσ)
            · exact h'
        obtain ⟨l, y, hy, hl, hcase⟩ := hmem
        rw [hsep.lift_of_mem cutoff_windows (by linarith) hl] at hj
        rcases hcase with ⟨-, rfl, -⟩ | ⟨-, hy4⟩
        · exact hi hj
        · rw [cutoff_eq_one (by linarith), mul_one] at hj
          exact hi (by rw [hj, zero_mul])
      · intro l
        fin_cases k <;> fin_cases l <;>
          simp [framePoint, abs_mul, hΓ.abs_sign] <;> linarith
    by_cases hi : u * W.lift (fun _ => cutoff) i t = 0
    · by_cases hj : u * W.lift (fun _ => cutoff) j t' = 0
      · rw [hΓ.crossBase_of_eq_zero h (by rw [hi, zero_mul]),
          hΓ.crossBase_of_eq_zero h (by rw [hj, zero_mul])] at h1
        rw [hi, hj, sub_zero, one_mul] at h2
        by_cases hsp : SameParam i t j t'
        · obtain ⟨hij, k, hk⟩ := hsp
          subst hij
          have hGeq : G i t' = G i t := by
            rw [hk]
            simpa using (hGs i).2.int_mul k t
          rw [hGeq] at h2
          exact ⟨rfl, mul_left_cancel₀ hr.1.ne' (add_left_cancel h2), k, hk⟩
        · exfalso
          have h3 := hr.2 i t j t' h1 hsp
          have h4 : |G i t - G j t'| ≤ r + r := by
            rw [show G i t - G j t' = r * s' - r * s by linarith]
            have e1 : |r * s'| ≤ r := by
              rw [abs_mul, abs_of_pos hr.1]; exact mul_le_of_le_one_right hr.1.le hs'
            have e2 : |r * s| ≤ r := by
              rw [abs_mul, abs_of_pos hr.1]; exact mul_le_of_le_one_right hr.1.le hs
            linarith [abs_sub (r * s') (r * s)]
          linarith
      · exact (key hs' h1.symm hj hi).elim
    · by_cases hj : u * W.lift (fun _ => cutoff) j t' = 0
      · exact (key hs h1 hi hj).elim
      · obtain ⟨k, x, -, hk, hk0⟩ := hsep.exists_mem_of_lift_ne_zero cutoff_windows
          (right_ne_zero_of_mul hi)
        obtain ⟨l, y, -, hl, hl0⟩ := hsep.exists_mem_of_lift_ne_zero cutoff_windows
          (right_ne_zero_of_mul hj)
        have hx : |x| ≤ 7 / 2 := le_of_lt (not_le.1 fun h' => hk0 (cutoff_eq_zero h'))
        have hy : |y| ≤ 7 / 2 := le_of_lt (not_le.1 fun h' => hl0 (cutoff_eq_zero h'))
        rw [hΓ.crossBase_of_mem h (by linarith) hk, hΓ.crossBase_of_mem h (by linarith) hl] at h1
        rw [hsep.lift_of_mem cutoff_windows (by linarith) hk] at hi h2
        rw [hsep.lift_of_mem cutoff_windows (by linarith) hl] at hj h2
        have hq := hΓ.injective h1
        have hq0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hq
        have hq1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hq
        by_cases hkl : k = l
        · subst hkl
          have hxy : x = y ∧ u * cutoff x * s = u * cutoff y * s' := by
            fin_cases k <;> simp [framePoint] at hq0 hq1
            · exact ⟨hq0, by linarith⟩
            · refine ⟨hq1, ?_⟩
              rcases hq0 with h' | h'
              · linarith
              · rw [h', mul_zero] at hσσ
                exact absurd hσσ zero_ne_one
          obtain ⟨rfl, hss⟩ := hxy
          have hsp : SameParam i t j t' := hk.symm.trans hl
          exact ⟨hsp.1, mul_left_cancel₀ hi hss, hsp.2⟩
        · exfalso
          have hsmall : |x| ≤ 1 / 4 ∧ |y| ≤ 1 / 4 := by
            have hd : ∀ z w : ℝ, |w| ≤ 1 → |u * cutoff z * w / 4| ≤ 1 / 4 := by
              intro z w hw
              rw [abs_div, abs_mul, abs_of_nonneg (hchi z).1,
                abs_of_pos (by norm_num : (0:ℝ) < 4)]
              linarith [mul_le_one₀ (hchi z).2 (abs_nonneg w) hw]
            fin_cases k <;> fin_cases l <;> simp [framePoint] at hkl hq0 hq1
            · exact ⟨by rw [hq0, abs_neg, abs_mul, hΓ.abs_sign, one_mul]; exact hd y s' hs',
                by rw [← hq1]; exact hd x s hs⟩
            · exact ⟨by rw [hq1]; exact hd y s' hs',
                by rw [← hq0, abs_neg, abs_mul, hΓ.abs_sign, one_mul]; exact hd x s hs⟩
          have hhx := half_le_hill (x := x) (by linarith [hsmall.1])
          have hhy := half_le_hill (x := y) (by linarith [hsmall.2])
          rw [hG, hΓ.crossHeights_of_mem g ε (by linarith [hsmall.1]) hk,
            hΓ.crossHeights_of_mem g ε (by linarith [hsmall.2]) hl,
            cutoff_eq_one (by linarith [hsmall.1]), cutoff_eq_one (by linarith [hsmall.2]),
            mul_one] at h2
          have hbd : ∀ z, |z| ≤ 1 → |(1 - u) * r * z| ≤ 1 / 4 := by
            intro z hz
            have h0 : 0 ≤ (1 - u) * r := mul_nonneg (by linarith [hu.2]) hr.1.le
            rw [abs_mul, abs_of_nonneg h0]
            nlinarith [mul_le_of_le_one_right h0 hz, hu.1, hr.1]
          have hh : |ε * (windowSign k * hill x) - ε * (windowSign l * hill y)| = hill x + hill y := by
            have hnn := add_nonneg (Skein.hill_nonneg x) (Skein.hill_nonneg y)
            rw [← mul_sub, abs_mul, hε, one_mul]
            fin_cases k <;> fin_cases l <;> simp [windowSign] at hkl ⊢
            · exact hnn
            · rw [abs_of_nonpos] <;> linarith
          have h3 : |ε * (windowSign k * hill x) - ε * (windowSign l * hill y)| ≤ 1 / 2 := by
            rw [show ε * (windowSign k * hill x) - ε * (windowSign l * hill y) =
              (1 - u) * r * s' - (1 - u) * r * s by linarith]
            linarith [abs_sub ((1 - u) * r * s') ((1 - u) * r * s), hbd s hs, hbd s' hs']
          linarith
  · refine Skein.isInteriorPoint_prod_real_iff.2 ?_
    show J.IsInteriorPoint (crossBase W σ γ Γ u i t s)
    unfold crossBase
    split_ifs
    · exact hΓ.isInteriorPoint_apply _
    · exact h.isInteriorPoint i t

end IsCrossingChart

end Goldman
