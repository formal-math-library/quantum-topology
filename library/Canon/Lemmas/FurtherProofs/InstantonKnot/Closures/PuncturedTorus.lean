/-
The punctured torus that caps off a Seifert surface in a closure.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.GraphTorus
import Canon.Lemmas.GaugeAnalysis.KnotClosure.GlueMap
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.TopManifold.DomainImage

/-!
# The punctured torus of a closure

The square of the torus side of a closure is a disc in the torus of the last two coordinates.  What
is left of the torus without the part of the square of level below `4/9` is a surface of genus one
with one boundary circle.

## Main definitions and results

* `InstantonKnot.squareChart`: the plane as a chart of the torus, with the square as image.
* `InstantonKnot.isOfType_puncturedTorus`: the punctured torus.
-/

open Set Filter Topology Real Function Metric

noncomputable section

namespace FurtherProofs.InstantonKnot

open GaugeAnalysis.KnotClosure

/-- The level in the square of a point of the plane at distance `r` from the origin. -/
def planeLevel (r : ℝ) : ℝ := (r / (r + 1 / 2)) ^ 2

/-- The plane as the open square. -/
def planeToSquare (v : ℂ) : ℂ := squarePoint (planeLevel ‖v‖) (v / ‖v‖)

/-- The levels off the origin are between `0` and `1`. -/
theorem planeLevel_mem {r : ℝ} (hr : 0 < r) : planeLevel r ∈ Ioo (0 : ℝ) 1 :=
  ⟨by unfold planeLevel; positivity, by
    rw [planeLevel, sq_lt_one_iff₀ (by positivity), div_lt_one (by positivity)]
    linarith⟩

/-- The level grows with the distance. -/
theorem planeLevel_lt_iff {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    planeLevel r < planeLevel s ↔ r < s := by
  rw [planeLevel, planeLevel, sq_lt_sq₀ (by positivity) (by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

/-- A direction has length one. -/
theorem re_sq_add_im_sq_div_norm {v : ℂ} (hv : v ≠ 0) :
    (v / ‖v‖).re ^ 2 + (v / ‖v‖).im ^ 2 = 1 := by
  have h : ‖v / (‖v‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hv)]
  rwa [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one] at h

/-- The origin is the centre of the square. -/
theorem planeToSquare_zero : planeToSquare 0 = 0 := by simp [planeToSquare, squarePoint]

/-- The level of the image. -/
theorem squareLevel_planeToSquare (v : ℂ) : squareLevel (planeToSquare v) = planeLevel ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [planeToSquare_zero, squareLevel, planeLevel]
  · obtain ⟨h0, h1⟩ := planeLevel_mem (norm_pos_iff.2 hv)
    exact squareLevel_squarePoint h0 h1.le (re_sq_add_im_sq_div_norm hv)

/-- The image lies in the open square. -/
theorem planeToSquare_mem (v : ℂ) :
    (planeToSquare v).re ^ 2 < 1 ∧ (planeToSquare v).im ^ 2 < 1 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [planeToSquare_zero]
  · obtain ⟨h0, h1⟩ := planeLevel_mem (norm_pos_iff.2 hv)
    exact (squarePoint_mem h0 h1.le (re_sq_add_im_sq_div_norm hv)).2.2 h1

/-- The map keeps directions. -/
theorem phase_planeToSquare {v : ℂ} (hv : v ≠ 0) : phase (planeToSquare v) = phase v := by
  rw [planeToSquare, ← coe_phase hv, squarePoint,
    phase_ofReal_mul (squareRadius_pos (planeLevel_mem (norm_pos_iff.2 hv)).1)]

/-- The plane is embedded in the square. -/
theorem injective_planeToSquare : Injective planeToSquare := by
  intro v w h
  have hn : ‖v‖ = ‖w‖ := by
    have h1 := congrArg squareLevel h
    rw [squareLevel_planeToSquare, squareLevel_planeToSquare] at h1
    exact le_antisymm (not_lt.1 fun hl => h1.not_gt ((planeLevel_lt_iff (norm_nonneg _)
      (norm_nonneg _)).2 hl)) (not_lt.1 fun hl => h1.not_lt ((planeLevel_lt_iff (norm_nonneg _)
      (norm_nonneg _)).2 hl))
  rcases eq_or_ne v 0 with rfl | hv
  · exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
  have hw : w ≠ 0 := norm_ne_zero_iff.1 (hn ▸ norm_ne_zero_iff.2 hv)
  have h1 := congrArg (fun z : Circle => (z : ℂ))
    ((phase_planeToSquare hv).symm.trans ((congrArg phase h).trans (phase_planeToSquare hw)))
  simp only [coe_phase hv, coe_phase hw, hn] at h1
  exact (div_left_inj' (by exact_mod_cast norm_ne_zero_iff.2 hw)).1 h1

/-- The plane fills the square. -/
theorem exists_planeToSquare {z : ℂ} (hu : z.re ^ 2 < 1) (hv : z.im ^ 2 < 1) :
    ∃ v, planeToSquare v = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, planeToSquare_zero⟩
  have hl : squareLevel z < 1 := by
    rw [squareLevel]
    nlinarith [mul_pos (sub_pos.2 hu) (sub_pos.2 hv)]
  have hl0 : 0 < squareLevel z := by
    have h : 0 < z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.sq_norm_sub_sq_re]
      nlinarith [norm_pos_iff.2 hz]
    rw [squareLevel]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  set a := √(squareLevel z) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 hl0
  have ha1 : a < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hl)
  have hr : 0 < a / (2 * (1 - a)) := div_pos ha0 (by linarith)
  refine ⟨((a / (2 * (1 - a)) : ℝ) : ℂ) * phase z, ?_⟩
  have hn : ‖((a / (2 * (1 - a)) : ℝ) : ℂ) * phase z‖ = a / (2 * (1 - a)) := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hp : planeLevel (a / (2 * (1 - a))) = squareLevel z := by
    rw [planeLevel, show a / (2 * (1 - a)) / (a / (2 * (1 - a)) + 1 / 2) = a by
      have : 1 - a ≠ 0 := by linarith
      field_simp
      ring, ha, Real.sq_sqrt hl0.le]
  rw [planeToSquare, hn, hp, mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne'), coe_phase hz,
    squarePoint_squareLevel hz hu.le hv.le]

/-- The map of the plane to the square is continuous. -/
theorem continuous_planeToSquare : Continuous planeToSquare := by
  have hL : Continuous fun v : ℂ => planeLevel ‖v‖ :=
    (continuous_norm.div (continuous_norm.add continuous_const)
      fun v => (add_pos_of_nonneg_of_pos (norm_nonneg v) one_half_pos).ne').pow 2
  refine continuous_iff_continuousAt.2 fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · rw [ContinuousAt, planeToSquare_zero]
    refine squeeze_zero_norm (a := fun v : ℂ => √(2 * planeLevel ‖v‖)) (fun v => ?_) ?_
    · rcases eq_or_ne v 0 with rfl | hv
      · simp [planeToSquare_zero]
      · obtain ⟨h0, -⟩ := planeLevel_mem (norm_pos_iff.2 hv)
        have h1 : ‖v / (‖v‖ : ℂ)‖ = 1 := by
          rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hv)]
        rw [planeToSquare, squarePoint, norm_mul, h1, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (squareRadius_pos h0).le]
        exact Real.sqrt_le_sqrt (div_le_self (by positivity)
          (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
    · have h : Continuous fun v : ℂ => √(2 * planeLevel ‖v‖) :=
        Real.continuous_sqrt.comp (continuous_const.mul hL)
      simpa [planeLevel] using h.tendsto (0 : ℂ)
  · obtain ⟨h0, h1⟩ := planeLevel_mem (norm_pos_iff.2 hv)
    exact ContinuousAt.comp (f := fun v : ℂ => (planeLevel ‖v‖, v / (‖v‖ : ℂ)))
      (contDiffAt_squarePoint h0 (discriminant_pos h0 (re_sq_add_im_sq_div_norm hv)
        (Or.inl h1))).continuousAt
      (hL.continuousAt.prodMk (continuousAt_id.div (Complex.continuous_ofReal.comp
        continuous_norm).continuousAt (by exact_mod_cast norm_ne_zero_iff.2 hv)))

/-- The plane as a chart of the torus, with the open square as image. -/
def squareChart (v : ℂ) : Circle × Circle :=
  (Circle.exp (π / 2 * (planeToSquare v).re), Circle.exp (π * (planeToSquare v).im))

/-- The square is given by its coordinates. -/
theorem torusPoint_squareChart (p : Circle) (v : ℂ) :
    torusPoint p (squareChart v).1 (squareChart v).2 = squareInTorus p (planeToSquare v) := rfl

/-- The chart is an open embedding. -/
theorem isOpenEmbedding_squareChart : IsOpenEmbedding squareChart := by
  have hc : Continuous squareChart :=
    (Circle.exp.continuous.comp (continuous_const.mul
      (Complex.continuous_re.comp continuous_planeToSquare))).prodMk
    (Circle.exp.continuous.comp (continuous_const.mul
      (Complex.continuous_im.comp continuous_planeToSquare)))
  have hi : Injective squareChart := fun v w h => by
    have h1 (v : ℂ) : squareCoord (squareInTorus 1 (planeToSquare v)) = planeToSquare v := by
      obtain ⟨hu, hv⟩ := planeToSquare_mem v
      obtain ⟨h0, h1⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hv)
      exact squareCoord_squareInTorus 1 hu.le ⟨h0, h1.le⟩
    refine injective_planeToSquare ?_
    rw [← h1 v, ← h1 w, ← torusPoint_squareChart, ← torusPoint_squareChart, h]
  exact .of_continuous_injective_isOpenMap hc hi
    (TopManifold.isOpenMap_of_injective_of_euclidean_charts Surface.isPlanarAt_complex
      Surface.isPlanarAt_circle_prod_circle hc hi)

/-- The torus without the part of the square of level below `4/9`. -/
def puncturedTorus : Set (Circle × Circle) := (squareChart '' ball 0 1)ᶜ

/-- **The punctured torus** is a surface of genus one with one boundary circle. -/
theorem isOfType_puncturedTorus : Surface.IsOfType puncturedTorus 1 1 0 :=
  (FarTopology.Rank.Base.isOfType_compl_chartBall isOpenEmbedding_squareChart
    Surface.torusHomeomorphStandard).1

/-- A point of the chart lies in the punctured torus off the open unit disc. -/
theorem squareChart_mem_puncturedTorus_iff {v : ℂ} : squareChart v ∈ puncturedTorus ↔ 1 ≤ ‖v‖ :=
  FarTopology.Rank.Base.mem_compl_chartBall_iff isOpenEmbedding_squareChart

/-- The unit circle of the chart is the boundary of the punctured torus. -/
theorem not_isPlanarAt_puncturedTorus (z : Circle) :
    ¬ Surface.IsPlanarAt (⟨squareChart z, squareChart_mem_puncturedTorus_iff.2
      (Circle.norm_coe z).ge⟩ : puncturedTorus) :=
  (FarTopology.Rank.Base.isOfType_compl_chartBall isOpenEmbedding_squareChart
    Surface.torusHomeomorphStandard).2 _ ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z), rfl⟩

end FurtherProofs.InstantonKnot

end
