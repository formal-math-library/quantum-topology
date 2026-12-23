/-
The surface with a half-twisted band, cut along the co-core of the band, retracts onto the old
surface.
-/
import Canon.Lemmas.Knot.BandStrip

/-!
# Cutting the band along its co-core

Let `F` be a Seifert surface in band position (`Knot.IsBandPosition`) and let
`Knot.bandSurface F σ` be `F` with the half-twisted band of sign `σ` glued in.  The complement of
the co-core of the band in `Knot.bandSurface F σ` is open, and pushing the two halves of the
band outwards along the band, until they lie in `F`, is a deformation of this complement into
`F`.  So the inclusion of `F` into the complement is a homotopy equivalence, and the complement
is path connected when `F` is.

The push is given by one formula on `ℝ³`: with the strip coordinates `s = y smoothAbs x` and
`τ = - x / s` of a point `p = (x, y, z)`, the point `Knot.stripPoint σ s τ` is replaced by
`Knot.stripPoint σ (l s) τ`, where `l = max 1 (2 t / g)` and the gauge `g` is `|s|` on the band and
on the part of `F` inside the cube of half-side `7`, and is larger than `2` outside this cube, so
that the points outside the cube do not move.

## Main results

* `Knot.IsBandPosition.exists_homotopyEquiv_cocoreCompl`: the complement of the co-core is
  open and path connected, and the inclusion of `F` into it is a homotopy equivalence.
-/

open scoped Manifold
open Set Topology

noncomputable section

namespace Knot

/-- The coordinate along the band of a point `(x, y, z)` of `ℝ³`: `y smoothAbs x`. -/
def stripAlong (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  p 1 * Skein.smoothAbs (p 0)

/-- The coordinate across the band of a point `(x, y, z)` of `ℝ³`: `- x / s`, where `s` is the
coordinate along the band (and `0` when `s = 0`). -/
def stripAcross (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(p 0) / stripAlong p

/-- The gauge of the push along the band: the largest of `|s|`, for the coordinate `s` along the
band, and of `2 |x| / 7`, `2 |y| / 7`, `(|z| - 1) / 3`.  On the band it is `|s|`, and outside the
cube of half-side `7` it is larger than `2`. -/
def bandPushGauge (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  max |stripAlong p| (max (max (2 / 7 * |p 0|) (2 / 7 * |p 1|)) ((|p 2| - 1) / 3))

/-- The push along the band at the time `t`: the point with the strip coordinates `(s, τ)` moves
to the point with the strip coordinates `(l s, τ)`, `l = max 1 (2 t / g)`, where `g` is the gauge
of the point. -/
def bandPush (σ t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  p + (stripPoint σ (max 1 (2 * t / bandPushGauge p) * stripAlong p) (stripAcross p) -
    stripPoint σ (stripAlong p) (stripAcross p))

/-- The coordinate along the band is continuous. -/
theorem continuous_stripAlong : Continuous stripAlong := by
  have hc : ∀ k : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  exact (hc 1).mul (Skein.contDiff_smoothAbs.continuous.comp (hc 0))

/-- The gauge of the push is continuous. -/
theorem continuous_bandPushGauge : Continuous bandPushGauge := by
  have hc : ∀ k : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  exact continuous_stripAlong.abs.max (((continuous_const.mul (hc 0).abs).max
    (continuous_const.mul (hc 1).abs)).max (((hc 2).abs.sub continuous_const).div_const 3))

/-- The gauge of the push is at least the absolute value of the coordinate along the band. -/
theorem abs_stripAlong_le_bandPushGauge (p : EuclideanSpace ℝ (Fin 3)) :
    |stripAlong p| ≤ bandPushGauge p :=
  le_max_left _ _

/-- Outside the cube of half-side `7` the gauge of the push is larger than `2`. -/
theorem two_lt_bandPushGauge {p : EuclideanSpace ℝ (Fin 3)} {k : Fin 3} (hk : 7 < |p k|) :
    2 < bandPushGauge p := by
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  fin_cases k
  · exact lt_of_lt_of_le (by simp only [Fin.zero_eta] at hk; linarith)
      (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact lt_of_lt_of_le (by simp only [Fin.mk_one] at hk; linarith)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact lt_of_lt_of_le (by simp only [Fin.reduceFinMk] at hk; linarith) (le_max_right _ _)

/-- At the time `t` the push does not move the points of gauge at least `2 t`. -/
theorem bandPush_of_le {σ t : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (h : 2 * t ≤ bandPushGauge p) :
    bandPush σ t p = p := by
  have h0 : (0 : ℝ) ≤ bandPushGauge p := le_trans (abs_nonneg _) (abs_stripAlong_le_bandPushGauge p)
  rw [bandPush, max_eq_left (div_le_one_of_le₀ h h0), one_mul, sub_self, add_zero]

/-- At the time `0` the push is the identity. -/
theorem bandPush_zero (σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : bandPush σ 0 p = p :=
  bandPush_of_le (by
    rw [mul_zero]
    exact le_trans (abs_nonneg _) (abs_stripAlong_le_bandPushGauge p))

/-- The coordinate along the band of the point with the strip coordinates `(s, τ)`. -/
theorem stripAlong_stripPoint (σ s τ : ℝ) : stripAlong (stripPoint σ s τ) = s :=
  stripPoint_one_mul_smoothAbs σ s τ

/-- The coordinate across the band of the point with the strip coordinates `(s, τ)`. -/
theorem stripAcross_stripPoint {σ s τ : ℝ} (hs : s ≠ 0) : stripAcross (stripPoint σ s τ) = τ := by
  rw [stripAcross, stripAlong_stripPoint]
  exact neg_stripPoint_zero_div hs

/-- The gauge of the push at the point with the strip coordinates `(s, τ)`. -/
theorem bandPushGauge_stripPoint {σ s τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : |τ| ≤ 1) :
    bandPushGauge (stripPoint σ s τ) = |s| := by
  rw [bandPushGauge, stripAlong_stripPoint]
  refine max_eq_left (max_le (max_le ?_ ?_) ?_)
  · have h : |stripPoint σ s τ 0| ≤ |s| := by
      change |-(s * τ)| ≤ |s|
      rw [abs_neg, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg s) hτ
    linarith [abs_nonneg (stripPoint σ s τ 0)]
  · have h : |stripPoint σ s τ 1| ≤ |s| := by
      change |s / Skein.smoothAbs (s * τ)| ≤ |s|
      rw [abs_div, abs_of_pos (Skein.smoothAbs_pos _)]
      exact div_le_self (abs_nonneg s) (Skein.one_le_smoothAbs _)
    linarith [abs_nonneg (stripPoint σ s τ 1)]
  · have h : |stripPoint σ s τ 2| ≤ 1 := by
      change |σ * τ * Skein.hill s| ≤ 1
      have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      rw [abs_mul, abs_mul, hσ', one_mul, abs_of_nonneg (Skein.hill_nonneg s)]
      exact mul_le_one₀ hτ (Skein.hill_nonneg s) (Skein.hill_le_one s)
    linarith [abs_nonneg s]

/-- The push moves the point with the strip coordinates `(s, τ)`, `s ≠ 0`, along the band. -/
theorem bandPush_stripPoint {σ s τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0) (hτ : |τ| ≤ 1)
    (t : ℝ) : bandPush σ t (stripPoint σ s τ) = stripPoint σ (max 1 (2 * t / |s|) * s) τ := by
  rw [bandPush, stripAlong_stripPoint, stripAcross_stripPoint hs, bandPushGauge_stripPoint hσ hτ,
    add_sub_cancel]

/-- The absolute value of the coordinate along the band after the push. -/
theorem abs_max_one_div_abs_mul {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    |max 1 (2 * t / |s|) * s| = max |s| (2 * t) := by
  have h1 : (0 : ℝ) < max 1 (2 * t / |s|) := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [abs_mul, abs_of_pos h1, max_mul_of_nonneg _ _ (abs_nonneg s), one_mul,
    div_mul_cancel₀ _ (abs_ne_zero.2 hs)]

/-- The push is continuous at the points whose coordinate along the band is not `0`. -/
theorem continuousAt_bandPush (σ : ℝ) {p : EuclideanSpace ℝ (Fin 3)} (t : ℝ)
    (hp : stripAlong p ≠ 0) :
    ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => bandPush σ q.2 q.1) (p, t) := by
  have hL : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => stripAlong q.1) (p, t) :=
    (continuous_stripAlong.comp continuous_fst).continuousAt
  have hW : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => stripAcross q.1) (p, t) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst).neg.continuousAt.div hL hp
  have hG : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => bandPushGauge q.1) (p, t) :=
    (continuous_bandPushGauge.comp continuous_fst).continuousAt
  have hG0 : bandPushGauge p ≠ 0 :=
    (lt_of_lt_of_le (abs_pos.2 hp) (abs_stripAlong_le_bandPushGauge p)).ne'
  have hl : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ =>
      max 1 (2 * q.2 / bandPushGauge q.1) * stripAlong q.1) (p, t) :=
    (continuousAt_const.max ((continuous_const.mul continuous_snd).continuousAt.div hG hG0)).mul hL
  exact continuousAt_fst.add
    (((continuous_stripPoint σ).continuousAt.comp (hl.prodMk hW)).sub
      ((continuous_stripPoint σ).continuousAt.comp (hL.prodMk hW)))

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {i j : Fin n}

/-- A point of the surface with the band off the co-core lies in the old surface where the gauge
of the push is larger than `2`, or it has strip coordinates `(s, τ)` with `s ≠ 0`, and then it
lies in the flat part of the old surface or in the band. -/
theorem IsBandPosition.two_lt_bandPushGauge_or_eq_stripPoint (hpos : IsBandPosition L F i j) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ bandSurface F σ)
    (hco : ¬(p 0 = 0 ∧ p 1 = 0 ∧ |p 2| ≤ 1)) :
    (p ∈ F ∧ 2 < bandPushGauge p) ∨ ∃ s τ : ℝ, s ≠ 0 ∧ |τ| ≤ 1 ∧ p = stripPoint σ s τ ∧
      (p ∈ F ∧ Skein.smoothAbs (s * τ) ≤ |s| ∨ |s| * (1 + |τ|) ≤ 6) := by
  rcases hp with hF | hB
  · by_cases hcube : ∀ k, |p k| ≤ 7
    · obtain ⟨s, τ, hτ, hsm, rfl⟩ := hpos.exists_eq_stripPoint_of_mem σ hF hcube
      have hs : s ≠ 0 := by
        intro h
        rw [h, abs_zero] at hsm
        linarith [Skein.smoothAbs_pos (0 * τ)]
      exact Or.inr ⟨s, τ, hs, hτ, rfl, Or.inl ⟨hF, hsm⟩⟩
    · rw [not_forall] at hcube
      obtain ⟨k, hk⟩ := hcube
      exact Or.inl ⟨hF, two_lt_bandPushGauge (not_le.1 hk)⟩
  · obtain ⟨s, τ, hτ, hs6, rfl⟩ := exists_eq_stripPoint hσ hB
    have hs : s ≠ 0 := by
      rintro rfl
      refine hco ⟨?_, ?_, ?_⟩
      · change -(0 * τ) = 0
        simp
      · change 0 / Skein.smoothAbs (0 * τ) = 0
        simp
      · change |σ * τ * Skein.hill 0| ≤ 1
        have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
        rw [Skein.hill_zero, mul_one, abs_mul, hσ', one_mul]
        exact hτ
    exact Or.inr ⟨s, τ, hs, hτ, rfl, Or.inr hs6⟩

/-- The push of a point of the surface with the band off the co-core, at a time `t ≤ 1`: it lies
in the surface with the band, off the co-core; it lies in the old surface if the point does, or
if `t = 1`; and the push is continuous at the point. -/
theorem IsBandPosition.bandPush_mem (hpos : IsBandPosition L F i j) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ bandSurface F σ)
    (hco : ¬(p 0 = 0 ∧ p 1 = 0 ∧ |p 2| ≤ 1)) {t : ℝ} (ht : t ≤ 1) :
    (bandPush σ t p ∈ bandSurface F σ ∧
      ¬(bandPush σ t p 0 = 0 ∧ bandPush σ t p 1 = 0 ∧ |bandPush σ t p 2| ≤ 1)) ∧
    (p ∈ F → bandPush σ t p ∈ F) ∧ (t = 1 → bandPush σ t p ∈ F) ∧
    ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => bandPush σ q.2 q.1) (p, t) := by
  rcases hpos.two_lt_bandPushGauge_or_eq_stripPoint hσ hp hco with
    ⟨hF, hg⟩ | ⟨s, τ, hs, hτ, rfl, h⟩
  · have hfix : bandPush σ t p = p := bandPush_of_le (by linarith)
    rw [hfix]
    refine ⟨⟨hp, hco⟩, fun _ => hF, fun _ => hF, ?_⟩
    have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 3) × ℝ | 2 * q.2 < bandPushGauge q.1} :=
      isOpen_lt (continuous_const.mul continuous_snd) (continuous_bandPushGauge.comp continuous_fst)
    have hev : (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => bandPush σ q.2 q.1) =ᶠ[𝓝 (p, t)]
        fun q => q.1 := by
      filter_upwards [hopen.mem_nhds (show 2 * t < bandPushGauge p by linarith)] with q hq
      exact bandPush_of_le hq.le
    exact continuousAt_fst.congr hev.symm
  · have hcont : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => bandPush σ q.2 q.1)
        (stripPoint σ s τ, t) :=
      continuousAt_bandPush σ t (by rwa [stripAlong_stripPoint])
    have habs : |max 1 (2 * t / |s|) * s| = max |s| (2 * t) := abs_max_one_div_abs_mul hs t
    have hsame : 2 * t ≤ |s| → max 1 (2 * t / |s|) * s = s := fun h2 => by
      rw [max_eq_left (div_le_one_of_le₀ h2 (abs_nonneg s)), one_mul]
    rw [bandPush_stripPoint hσ hs hτ t]
    generalize max 1 (2 * t / |s|) * s = s' at habs hsame
    have hs' : s' ≠ 0 := by
      rw [← abs_pos, habs]
      exact lt_of_lt_of_le (abs_pos.2 hs) (le_max_left _ _)
    have hle : |s| ≤ |s'| := habs ▸ le_max_left _ _
    have hnco : ¬(stripPoint σ s' τ 0 = 0 ∧ stripPoint σ s' τ 1 = 0 ∧
        |stripPoint σ s' τ 2| ≤ 1) := by
      rintro ⟨-, h1, -⟩
      exact div_ne_zero hs' (Skein.smoothAbs_pos _).ne' h1
    have hsm : stripPoint σ s τ ∈ F → Skein.smoothAbs (s * τ) ≤ |s| := by
      intro hF
      rcases h with h | h
      · exact h.2
      · exact (hpos.stripPoint_mem_iff hσ hτ h).1 hF
    have h6 : |s| * (1 + |τ|) ≤ 6 → |s'| * (1 + |τ|) ≤ 6 := by
      intro h6
      rw [habs]
      rcases le_total (2 * t) |s| with h2 | h2
      · rwa [max_eq_left h2]
      · rw [max_eq_right h2]
        nlinarith [abs_nonneg τ]
    have hFF : stripPoint σ s τ ∈ F → stripPoint σ s' τ ∈ F := by
      intro hF
      rcases le_total (2 * t) |s| with h2 | h2
      · rwa [hsame h2]
      · have h6' : |s'| * (1 + |τ|) ≤ 6 := by
          rw [habs, max_eq_right h2]
          nlinarith [abs_nonneg τ]
        exact (hpos.stripPoint_mem_iff hσ hτ h6').2 (smoothAbs_mul_le_of_abs_le hτ (hsm hF) hle)
    by_cases hF : stripPoint σ s τ ∈ F
    · exact ⟨⟨subset_bandSurface F σ (hFF hF), hnco⟩, hFF, fun _ => hFF hF, hcont⟩
    · have h6' : |s'| * (1 + |τ|) ≤ 6 := h6 (h.resolve_left fun h' => hF h'.1)
      refine ⟨⟨Or.inr (stripPoint_mem_image hσ hτ h6'), hnco⟩, hFF, fun h1 => ?_, hcont⟩
      refine (hpos.stripPoint_mem_iff hσ hτ h6').2 (smoothAbs_mul_le_of_two_le hτ ?_)
      rw [habs, h1]
      exact le_trans (by norm_num) (le_max_right _ _)

/-- The old surface does not meet the co-core of the band. -/
theorem IsBandPosition.not_cocore_of_mem (hpos : IsBandPosition L F i j)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) : ¬(p 0 = 0 ∧ p 1 = 0 ∧ |p 2| ≤ 1) := by
  rintro ⟨h0, h1, h2⟩
  have hcube : ∀ k, |p k| ≤ 7 := by
    intro k
    fin_cases k
    · simp [h0]
    · simp [h1]
    · exact le_trans h2 (by norm_num)
  have h := hpos.one_le_abs_of_mem hp hcube
  rw [h1, abs_zero] at h
  linarith

/-- The push along the band, as a homotopy of the complement of the co-core in the surface with
the band. -/
def IsBandPosition.pushHomotopy (hpos : IsBandPosition L F i j) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    C(unitInterval × ↥(cocoreCompl (bandSurface F σ)), ↥(cocoreCompl (bandSurface F σ))) where
  toFun q := ⟨⟨bandPush σ q.1 q.2.1.1, (hpos.bandPush_mem hσ q.2.1.2 q.2.2 q.1.2.2).1.1⟩,
    (hpos.bandPush_mem hσ q.2.1.2 q.2.2 q.1.2.2).1.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_iff_continuousAt.2 fun q => ?_) _) _
    exact ContinuousAt.comp
      (f := fun q : unitInterval × ↥(cocoreCompl (bandSurface F σ)) =>
        ((q.2.1.1 : EuclideanSpace ℝ (Fin 3)), (q.1 : ℝ)))
      (hpos.bandPush_mem hσ q.2.1.2 q.2.2 q.1.2.2).2.2.2
      (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst)).continuousAt

/-- The inclusion of the old surface into the complement of the co-core in the surface with the
band. -/
def IsBandPosition.cocoreInclusion (hpos : IsBandPosition L F i j) (σ : ℝ) :
    C(↥F, ↥(cocoreCompl (bandSurface F σ))) where
  toFun x := ⟨⟨x.1, subset_bandSurface F σ x.2⟩, hpos.not_cocore_of_mem x.2⟩
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

/-- The push along the band at the time `1`, from the complement of the co-core in the surface
with the band to the old surface. -/
def IsBandPosition.pushRetraction (hpos : IsBandPosition L F i j) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : C(↥(cocoreCompl (bandSurface F σ)), ↥F) where
  toFun u := ⟨(hpos.pushHomotopy hσ (1, u)).1.1,
    (hpos.bandPush_mem hσ u.1.2 u.2 (1 : unitInterval).2.2).2.2.1 Set.Icc.coe_one⟩
  continuous_toFun := by
    have h : Continuous fun u : ↥(cocoreCompl (bandSurface F σ)) =>
        hpos.pushHomotopy hσ (1, u) :=
      (hpos.pushHomotopy hσ).continuous.comp (continuous_const.prodMk continuous_id)
    exact Continuous.subtype_mk (continuous_subtype_val.comp (continuous_subtype_val.comp h)) _

/-- The inclusion of the old surface into the complement of the co-core in the surface with the
band is a homotopy equivalence, and this complement is open and path connected (the old surface
being path connected). -/
theorem IsBandPosition.exists_homotopyEquiv_cocoreCompl (hpos : IsBandPosition L F i j) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hFc : IsPathConnected F) :
    IsOpen (cocoreCompl (bandSurface F σ)) ∧
    IsPathConnected (cocoreCompl (bandSurface F σ)) ∧
    ∃ e : ContinuousMap.HomotopyEquiv ↥F
        ↥(cocoreCompl (bandSurface F σ)),
      ∀ x : F, ((e x : ↥(bandSurface F σ)) :
        EuclideanSpace ℝ (Fin 3)) = x := by
  have hK0 : ∀ u, hpos.pushHomotopy hσ (0, u) = u := fun u =>
    Subtype.ext (Subtype.ext (bandPush_zero σ _))
  have hK1 : ∀ u, hpos.pushHomotopy hσ (1, u) =
      hpos.cocoreInclusion σ (hpos.pushRetraction hσ u) := fun u => rfl
  refine ⟨isOpen_cocoreCompl _, ?_, ?_⟩
  · have : PathConnectedSpace F := isPathConnected_iff_pathConnectedSpace.1 hFc
    rw [isPathConnected_iff_pathConnectedSpace]
    obtain ⟨x₀⟩ : Nonempty F := PathConnectedSpace.nonempty
    have hjoin : ∀ u : ↥(cocoreCompl (bandSurface F σ)),
        Joined (hpos.cocoreInclusion σ x₀) u := by
      intro u
      have h1 : Joined u (hpos.cocoreInclusion σ (hpos.pushRetraction hσ u)) :=
        ⟨⟨⟨fun t => hpos.pushHomotopy hσ (t, u), (hpos.pushHomotopy hσ).continuous.comp
          (continuous_id.prodMk continuous_const)⟩, hK0 u, hK1 u⟩⟩
      exact Joined.trans ⟨(PathConnectedSpace.somePath x₀ (hpos.pushRetraction hσ u)).map
        (hpos.cocoreInclusion σ).continuous⟩ h1.symm
    exact ⟨⟨hpos.cocoreInclusion σ x₀⟩, fun u v => (hjoin u).symm.trans (hjoin v)⟩
  · refine ⟨{ toFun := hpos.cocoreInclusion σ
              invFun := hpos.pushRetraction hσ
              left_inv := ⟨ContinuousMap.Homotopy.symm ⟨⟨fun q => ⟨bandPush σ q.1 q.2.1,
                (hpos.bandPush_mem hσ (subset_bandSurface F σ q.2.2) (hpos.not_cocore_of_mem q.2.2)
                  q.1.2.2).2.1 q.2.2⟩, ?_⟩, fun x => Subtype.ext (bandPush_zero σ _), fun x => rfl⟩⟩
              right_inv := ⟨ContinuousMap.Homotopy.symm ⟨hpos.pushHomotopy hσ, hK0, hK1⟩⟩ },
      fun x => rfl⟩
    exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_subtype_val).comp
      ((hpos.pushHomotopy hσ).continuous.comp
        (continuous_fst.prodMk ((hpos.cocoreInclusion σ).continuous.comp continuous_snd)))) _

end Knot
