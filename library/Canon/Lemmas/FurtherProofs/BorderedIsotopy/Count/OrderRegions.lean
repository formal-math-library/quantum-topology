/-
The regions and the crossings of a diagram in the disc of a birth.
-/
import Canon.Lemmas.BorderedFloer.IndexAdditivity.Juxtaposition
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Birth

/-!
# The regions in the disc of a birth

In the disc of a finger the β-circles are a parabola about the small bigon and below the line of the
α-curves outside it.  So they cross this line in two points, and the disc is cut into the part above
both, the part below both, the small bigon and two parts to its left and right.

## Main definitions

* `BorderedFloer.Isotopy.BirthDisc.IsFinger`: the form of the β-circles.
* `BorderedFloer.Isotopy.BirthDisc.above`, `BorderedFloer.Isotopy.BirthDisc.below`,
  `BorderedFloer.Isotopy.BirthDisc.inside`, `BorderedFloer.Isotopy.BirthDisc.beside`: points of the
  parts of the disc.

## Main results

* `BorderedFloer.Isotopy.BirthDisc.IsFinger.apply_above` and its companions: a function that is
  constant on the regions has one value on each part of the disc.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.BirthDisc

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} (D : BirthDisc H)

/-- The β-circles are a parabola about the small bigon and below the line of the α-curves outside
it. -/
structure IsFinger : Prop where
  /-- The parabola. -/
  profile_eq : ∀ x, x ^ 2 ≤ 36 / 25 → D.profile x = 2 - x ^ 2
  /-- The β-circles outside. -/
  profile_lt : ∀ x, 1 < x ^ 2 → D.profile x < 1

/-- All points of the plane are values of the chart. -/
theorem mem_target (z : ℂ) : z ∈ D.chart.target := D.target_eq ▸ mem_univ z

/-- A point of the plane lies on the α-curves if it has height one. -/
theorem symm_mem_alphaSet_iff (z : ℂ) : D.chart.symm z ∈ H.alphaSet ↔ z.im = 1 := by
  rw [D.mem_alphaSet_iff _ (D.chart.map_target (D.mem_target z)),
    D.chart.right_inv (D.mem_target z)]

/-- It lies on the β-circles if it is on the graph. -/
theorem symm_mem_betaSet_iff (z : ℂ) : D.chart.symm z ∈ H.betaSet ↔ z.im = D.profile z.re := by
  rw [D.mem_betaSet_iff _ (D.chart.map_target (D.mem_target z)),
    D.chart.right_inv (D.mem_target z)]

/-- The inverse of the chart is continuous. -/
theorem continuous_symm : Continuous D.chart.symm :=
  continuousOn_univ.1 (D.target_eq ▸ D.chart.continuousOn_symm)

/-- A point above the curves. -/
def above : H.Surface := D.chart.symm (3 * Complex.I)

/-- A point below the curves. -/
def below : H.Surface := D.chart.symm 0

/-- A point of the small bigon. -/
def inside : H.Surface := D.chart.symm (3 / 2 * Complex.I)

/-- A point between the curves beside the small bigon, on the right for `s = 1` and on the left for
`s = -1`. -/
def beside (s : ℝ) : H.Surface := D.chart.symm (6 / 5 * s + 4 / 5 * Complex.I)

variable {D} {n : H.Surface → ℤ} (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
  ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
include hn

/-- Points of the disc that are joined off the curves have one multiplicity. -/
theorem apply_eq_of_isPreconnected {K : Set ℂ} (hK : IsPreconnected K)
    (h : ∀ z ∈ K, z.im ≠ 1 ∧ z.im ≠ D.profile z.re) {z w : ℂ} (hz : z ∈ K) (hw : w ∈ K) :
    n (D.chart.symm z) = n (D.chart.symm w) := by
  have hsub : D.chart.symm '' K ⊆ (H.alphaSet ∪ H.betaSet)ᶜ := by
    rintro _ ⟨v, hv, rfl⟩ (h' | h')
    exacts [(h v hv).1 ((D.symm_mem_alphaSet_iff v).1 h'),
      (h v hv).2 ((D.symm_mem_betaSet_iff v).1 h')]
  exact hn _ (hsub ⟨w, hw, rfl⟩) _ ((hK.image _ D.continuous_symm.continuousOn)
    |>.subset_connectedComponentIn ⟨w, hw, rfl⟩ hsub ⟨z, hz, rfl⟩)

/-- Points between two graphs have one multiplicity if no curve runs between these. -/
theorem apply_eq_of_sweep {I J : Set ℝ} (hI : IsPreconnected I) (hJ : IsPreconnected J)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (h : ∀ x ∈ I, ∀ t ∈ J, F x t ≠ 1 ∧ F x t ≠ D.profile x) {z w : ℂ} (hz : z.re ∈ I)
    (hz' : ∃ t ∈ J, F z.re t = z.im) (hw : w.re ∈ I) (hw' : ∃ t ∈ J, F w.re t = w.im) :
    n (D.chart.symm z) = n (D.chart.symm w) := by
  refine apply_eq_of_isPreconnected hn (K := (fun q : ℝ × ℝ => (q.1 : ℂ) +
    ((F q.1 q.2 : ℝ) : ℂ) * Complex.I) '' I ×ˢ J) ((hI.prod hJ).image _ ?_) ?_ ?_ ?_
  · exact ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp hF).mul continuous_const)).continuousOn
  · rintro _ ⟨q, hq, rfl⟩
    simpa using h q.1 hq.1 q.2 hq.2
  · obtain ⟨t, ht, e⟩ := hz'
    exact ⟨(z.re, t), ⟨hz, ht⟩, Complex.ext (by simp) (by simp [e])⟩
  · obtain ⟨t, ht, e⟩ := hw'
    exact ⟨(w.re, t), ⟨hw, ht⟩, Complex.ext (by simp) (by simp [e])⟩

/-- Above both. -/
theorem IsFinger.apply_above (hD : D.IsFinger) {z : ℂ} (hz : 1 < z.im ∧ D.profile z.re < z.im) :
    n (D.chart.symm z) = n D.above := by
  have hf := D.contDiff_profile.continuous
  have hw : 1 < (3 * Complex.I : ℂ).im ∧
      D.profile (3 * Complex.I : ℂ).re < (3 * Complex.I : ℂ).im := by
    have h0 := hD.profile_eq 0 (by norm_num)
    norm_num [h0]
  refine apply_eq_of_sweep hn isPreconnected_univ (isPreconnected_Ioi (a := (0 : ℝ)))
    (F := fun x t => max 1 (D.profile x) + t)
    (by unfold Function.uncurry; fun_prop) (fun x _ t ht => ?_) (mem_univ _)
    ⟨_, sub_pos.2 (max_lt hz.1 hz.2), by ring⟩ (mem_univ _)
    ⟨_, sub_pos.2 (max_lt hw.1 hw.2), by ring⟩
  have ht' : 0 < t := ht
  have h1 := le_max_left 1 (D.profile x)
  have h2 := le_max_right 1 (D.profile x)
  exact ⟨by linarith, by linarith⟩

/-- Below both. -/
theorem IsFinger.apply_below (hD : D.IsFinger) {z : ℂ} (hz : z.im < 1 ∧ z.im < D.profile z.re) :
    n (D.chart.symm z) = n D.below := by
  have hf := D.contDiff_profile.continuous
  have hw : (0 : ℂ).im < 1 ∧ (0 : ℂ).im < D.profile (0 : ℂ).re := by
    have h0 := hD.profile_eq 0 (by norm_num)
    norm_num [h0]
  refine apply_eq_of_sweep hn isPreconnected_univ (isPreconnected_Ioi (a := (0 : ℝ)))
    (F := fun x t => min 1 (D.profile x) - t)
    (by unfold Function.uncurry; fun_prop) (fun x _ t ht => ?_) (mem_univ _)
    ⟨_, sub_pos.2 (lt_min hz.1 hz.2), by ring⟩ (mem_univ _)
    ⟨_, sub_pos.2 (lt_min hw.1 hw.2), by ring⟩
  have ht' : 0 < t := ht
  have h1 := min_le_left 1 (D.profile x)
  have h2 := min_le_right 1 (D.profile x)
  exact ⟨by linarith, by linarith⟩

/-- Between the two, on one side of the small bigon. -/
theorem IsFinger.apply_beside (hD : D.IsFinger) {s : ℝ} (hs : s = 1 ∨ s = -1) {z : ℂ}
    (hz : 0 < s * z.re ∧ D.profile z.re < z.im ∧ z.im < 1) :
    n (D.chart.symm z) = n (D.beside s) := by
  have hf := D.contDiff_profile.continuous
  have h1 : 1 < s * z.re := by
    have h2 : 1 < z.re ^ 2 := lt_of_not_ge fun h => by
      have := hD.profile_eq z.re (by linarith)
      linarith [hz.2.1, hz.2.2]
    rcases hs with rfl | rfl <;> nlinarith [hz.1]
  have hw : (1 : ℝ) < s * (6 / 5 * s + 4 / 5 * Complex.I : ℂ).re ∧
      D.profile (6 / 5 * s + 4 / 5 * Complex.I : ℂ).re < (6 / 5 * s + 4 / 5 * Complex.I : ℂ).im ∧
      (6 / 5 * s + 4 / 5 * Complex.I : ℂ).im < 1 := by
    have h0 := hD.profile_eq (6 / 5 * s) (by rcases hs with rfl | rfl <;> norm_num)
    have h5 : (6 / 5 * (s : ℂ) + 4 / 5 * Complex.I).re = 6 / 5 * s ∧
        (6 / 5 * (s : ℂ) + 4 / 5 * Complex.I).im = 4 / 5 := by constructor <;> norm_num
    rw [h5.1, h5.2, h0]
    rcases hs with rfl | rfl <;> norm_num
  have hlt : ∀ x, 1 < s * x → D.profile x < 1 := fun x hx => hD.profile_lt x (by
    rcases hs with rfl | rfl <;> nlinarith)
  have key : ∀ {v : ℂ}, 1 < s * v.re ∧ D.profile v.re < v.im ∧ v.im < 1 →
      ∃ t ∈ Ioo (0 : ℝ) 1, D.profile v.re + t * (1 - D.profile v.re) = v.im := fun {v} hv => by
    have h := sub_pos.2 (hlt _ hv.1)
    exact ⟨(v.im - D.profile v.re) / (1 - D.profile v.re),
      ⟨div_pos (by linarith [hv.2.1]) h, (div_lt_one h).2 (by linarith [hv.2.2])⟩,
      by rw [div_mul_cancel₀ _ h.ne']; ring⟩
  refine apply_eq_of_sweep hn (I := {x | 1 < s * x}) (J := Ioo 0 1)
    (F := fun x t => D.profile x + t * (1 - D.profile x)) ?_ isPreconnected_Ioo
    (by unfold Function.uncurry; fun_prop) (fun x hx t ht => ?_) h1 (key ⟨h1, hz.2⟩) hw.1 (key hw)
  · exact (convex_halfSpace_gt (f := fun x : ℝ => s * x)
      (s • LinearMap.id).isLinear 1).isPreconnected
  · have h := hlt x hx
    constructor <;> nlinarith [ht.1, ht.2]

/-- In the small bigon. -/
theorem IsFinger.apply_inside (hD : D.IsFinger) {z : ℂ} (hz : 1 < z.im ∧ z.im < D.profile z.re) :
    n (D.chart.symm z) = n D.inside := by
  have hf := D.contDiff_profile.continuous
  have hw : 1 < (3 / 2 * Complex.I : ℂ).im ∧
      (3 / 2 * Complex.I : ℂ).im < D.profile (3 / 2 * Complex.I : ℂ).re := by
    have h0 := hD.profile_eq 0 (by norm_num)
    norm_num [h0]
  have hre : ∀ {v : ℂ}, 1 < v.im ∧ v.im < D.profile v.re → v.re ∈ Ioo (-1 : ℝ) 1 := fun {v} hv => by
    refine abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (lt_of_not_ge fun h => ?_))
    rcases h.eq_or_lt with h | h
    · have := hD.profile_eq v.re (by rw [← h]; norm_num)
      linarith [hv.1, hv.2]
    · linarith [hD.profile_lt _ h, hv.1, hv.2]
  have key : ∀ {v : ℂ}, 1 < v.im ∧ v.im < D.profile v.re →
      ∃ t ∈ Ioo (0 : ℝ) 1, 1 + t * (D.profile v.re - 1) = v.im := fun {v} hv => by
    have h : 0 < D.profile v.re - 1 := by linarith [hv.1, hv.2]
    exact ⟨(v.im - 1) / (D.profile v.re - 1),
      ⟨div_pos (by linarith [hv.1]) h, (div_lt_one h).2 (by linarith [hv.2])⟩,
      by rw [div_mul_cancel₀ _ h.ne']; ring⟩
  refine apply_eq_of_sweep hn (I := Ioo (-1) 1) (J := Ioo 0 1)
    (F := fun x t => 1 + t * (D.profile x - 1)) isPreconnected_Ioo isPreconnected_Ioo
    (by unfold Function.uncurry; fun_prop) (fun x hx t ht => ?_) (hre hz) (key hz) (hre hw) (key hw)
  have hx1 : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (abs_lt.2 hx)
  have h := hD.profile_eq x (by linarith)
  constructor <;> nlinarith [ht.1, ht.2]

end BorderedFloer.Isotopy.BirthDisc
