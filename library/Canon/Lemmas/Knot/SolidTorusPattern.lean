/-
Curves, tubes and balls in the solid torus, and the standard tube of the unknot of the 3-sphere.
-/
import Canon.Knot.Ambient
import Canon.Knot.SphereUnknot
import Canon.Knot.Tame
import Canon.Lemmas.Knot.CircleWinding
import Canon.Lemmas.Knot.CliffordCurves
import Canon.Lemmas.Knot.StandardTube
import Canon.Lemmas.Knot.TameOfTube
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Curves in the solid torus

The solid torus is `S¹ × D²`, the product of the unit circle with the closed unit disc of the
complex plane, and its core is the circle `S¹ × {0}`.  This file collects explicit curves in it,
with tubes around them, and the two facts that decide whether a curve is essential:

* `Knot.Pattern.not_range_subset_range_of_fst_eq_zpow`: a closed curve that winds `n ≠ 0` times
  around the solid torus is contained in no embedded ball;
* `Knot.Pattern.not_ambientIsotopic_core_of_fst_eq_zpow`: an injective closed curve that winds
  `n ≠ ±1` times around the solid torus is not ambient isotopic to the core.

The explicit curves are

* `Knot.Pattern.coreCurve`, the core `z ↦ (z, 0)`;
* `Knot.Pattern.windingCurve n`, the curve `z ↦ (zⁿ, z / 2)` that winds `n` times around the solid
  torus, with a tube `Knot.Pattern.windingTube n` around it;
* `Knot.Pattern.meridianCircle`, a meridian circle of radius `1 / 2`, which is the curve that
  winds `0` times, with a ball `Knot.Pattern.meridianBall` around it.

Then the standard tube `Knot.sphereTube` of the `3`-sphere is shown to be an embedding whose core
circle is the unknot `Knot.sphereUnknot`.

The next part gives tubes a collar: `Knot.Pattern.exists_isEmbedding_collar` replaces an
embedding of the solid torus by an embedding of the larger solid torus `S¹ × {|w| ≤ 2}` that
agrees with it on a given compact subset of the interior and on the core circle.

Then the graph of a continuous map from the circle to the open unit disc is shown to be ambient
isotopic to the core (`Knot.Pattern.ambientIsotopic_graph_core`), by Möbius transformations of the
disc fibres.

The last part shows, by invariance of domain, that a tame subset of the solid torus lies in its
interior (`Knot.Pattern.norm_lt_one_of_isTube`).
-/

open Topology Set Metric Module

namespace Knot.Pattern

/-! ### Winding criteria -/

/-- A closed curve in the solid torus `S¹ × D²` whose circle coordinate is `z ↦ z ^ n` with
`n ≠ 0` is contained in no embedded ball: it is not inside the image of any embedding of the
closed unit ball of a real normed space. -/
theorem not_range_subset_range_of_fst_eq_zpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℤ} (hn : n ≠ 0) {γ : Circle → Circle × Metric.closedBall (0 : ℂ) 1} (hγ : Continuous γ)
    (h : ∀ z, (γ z).1 = z ^ n)
    {b : Metric.closedBall (0 : E) 1 → Circle × Metric.closedBall (0 : ℂ) 1}
    (hb : IsEmbedding b) : ¬ range γ ⊆ range b := by
  intro hsub
  let φ := hb.toHomeomorph
  let δ : Circle → Metric.closedBall (0 : E) 1 := fun z => φ.symm ⟨γ z, hsub ⟨z, rfl⟩⟩
  have hδ : Continuous δ := φ.symm.continuous.comp (hγ.subtype_mk _)
  have hbδ : ∀ z, b (δ z) = γ z := by
    intro z
    have h1 : φ (δ z) = ⟨γ z, hsub ⟨z, rfl⟩⟩ := φ.apply_symm_apply _
    exact congrArg Subtype.val h1
  refine hn (Circle.zpow_not_factors_through_ball δ hδ (fun x => (b x).1)
    (continuous_fst.comp hb.continuous) fun z => ?_)
  rw [hbδ, h]

/-- A closed curve in the solid torus `S¹ × D²` whose circle coordinate is homotopic to
`z ↦ z ^ n` with `n ≠ 0` is contained in no embedded ball: over a ball the circle coordinate
lifts to the real line. -/
theorem not_range_subset_range_of_fst_homotopic_zpow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℤ} (hn : n ≠ 0) {γ : Circle → Circle × Metric.closedBall (0 : ℂ) 1}
    (hγ : Continuous γ) (H : unitInterval × Circle → Circle) (hH : Continuous H)
    (h0 : ∀ z, H (0, z) = z ^ n) (h1 : ∀ z, H (1, z) = (γ z).1)
    {b : Metric.closedBall (0 : E) 1 → Circle × Metric.closedBall (0 : ℂ) 1}
    (hb : IsEmbedding b) : ¬ range γ ⊆ range b := by
  intro hsub
  let φ := hb.toHomeomorph
  let δ : Circle → Metric.closedBall (0 : E) 1 := fun z => φ.symm ⟨γ z, hsub ⟨z, rfl⟩⟩
  have hδ : Continuous δ := φ.symm.continuous.comp (hγ.subtype_mk _)
  have hbδ : ∀ z, b (δ z) = γ z := by
    intro z
    have h2 : φ (δ z) = ⟨γ z, hsub ⟨z, rfl⟩⟩ := φ.apply_symm_apply _
    exact congrArg Subtype.val h2
  obtain ⟨α, hαc, hα⟩ := Circle.exists_lift_closedBall (N := fun x => (b x).1)
    (continuous_fst.comp hb.continuous)
  refine hn (Circle.zpow_homotopic_exp_comp H hH h0 (θ := fun z => α (δ z)) (hαc.comp hδ)
    fun z => ?_)
  rw [h1, hα, hbδ]

/-- An injective closed curve in the solid torus `S¹ × D²` whose circle coordinate is `z ↦ z ^ n`
with `n ≠ 1` and `n ≠ -1` is not ambient isotopic, inside the solid torus, to the core circle
`S¹ × {0}`. -/
theorem not_ambientIsotopic_core_of_fst_eq_zpow {n : ℤ} (hn : n ≠ 1) (hn' : n ≠ -1)
    {γ : Circle → Circle × Metric.closedBall (0 : ℂ) 1} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (h : ∀ z, (γ z).1 = z ^ n) :
    ¬ AmbientIsotopic (range γ) {p : Circle × Metric.closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} := by
  rintro ⟨f, hc, h0, h1⟩
  have hH : Continuous fun q : unitInterval × Circle => (f q.1 (γ q.2)).1 :=
    continuous_fst.comp (hc.comp (continuous_fst.prodMk (hγ.comp continuous_snd)))
  have hcore : ∀ z, ((f 1 (γ z)).2 : ℂ) = 0 := by
    intro z
    have : f 1 (γ z) ∈ f 1 '' range γ := ⟨γ z, ⟨z, rfl⟩, rfl⟩
    rw [h1] at this
    exact this
  rcases Circle.zpow_homotopic_injective (n := n) (fun q => (f q.1 (γ q.2)).1) hH
    (fun z => by simp [h0, h]) (fun z z' hzz' => by
      have h2 : f 1 (γ z) = f 1 (γ z') :=
        Prod.ext hzz' (Subtype.ext ((hcore z).trans (hcore z').symm))
      exact hinj ((f 1).injective h2)) with h' | h'
  · exact hn h'
  · exact hn' h'

/-! ### The core -/

/-- The core circle of the solid torus, as a closed curve: `z ↦ (z, 0)`. -/
def coreCurve (z : Circle) : Circle × Metric.closedBall (0 : ℂ) 1 :=
  (z, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)

/-- The curve `coreCurve` is continuous. -/
theorem continuous_coreCurve : Continuous coreCurve :=
  continuous_id.prodMk continuous_const

/-- The range of `coreCurve` is the core circle `S¹ × {0}`. -/
theorem range_coreCurve :
    range coreCurve = {p : Circle × Metric.closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro hp
    exact ⟨p.1, Prod.ext rfl (Subtype.ext (Eq.symm hp))⟩

/-- The image of the core circle under an embedding of the solid torus is homeomorphic to the
circle. -/
theorem nonempty_homeomorph_circle_image_core {X : Type*} [TopologicalSpace X]
    {ν : Circle × Metric.closedBall (0 : ℂ) 1 → X} (hν : IsEmbedding ν) :
    Nonempty (↥(ν '' {p : Circle × Metric.closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0}) ≃ₜ Circle) := by
  have hc : IsEmbedding fun z : Circle => ν (z, (⟨0, by simp⟩ : Metric.closedBall (0 : ℂ) 1)) :=
    hν.comp (isEmbedding_prodMkLeft _)
  have hr : ν '' {p : Circle × Metric.closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} =
      range fun z : Circle => ν (z, (⟨0, by simp⟩ : Metric.closedBall (0 : ℂ) 1)) := by
    ext x
    constructor
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      have hw' : w = (⟨0, by simp⟩ : Metric.closedBall (0 : ℂ) 1) := Subtype.ext hw
      exact ⟨z, by rw [hw']⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z, ⟨0, by simp⟩), rfl, rfl⟩
  rw [hr]
  exact ⟨hc.toHomeomorph.symm⟩

/-- The core circle of the solid torus is compact. -/
theorem isCompact_core :
    IsCompact {p : Circle × Metric.closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} :=
  (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).isCompact

/-- The core circle of the solid torus is contained in no embedded ball. -/
theorem not_core_subset_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Metric.closedBall (0 : E) 1 → Circle × Metric.closedBall (0 : ℂ) 1}
    (hb : IsEmbedding b) :
    ¬ {p : Circle × Metric.closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} ⊆ range b := by
  rw [← range_coreCurve]
  exact not_range_subset_range_of_fst_eq_zpow one_ne_zero continuous_coreCurve
    (fun z => (zpow_one z).symm) hb

/-! ### Curves that wind around the solid torus -/

/-- The coercion of the circle into the complex plane is continuous. -/
theorem continuous_circle_coe : Continuous fun z : Circle => (z : ℂ) :=
  continuous_subtype_val

/-- The closed curve `z ↦ (zⁿ, z / 2)` in the solid torus `S¹ × D²`: it lies on the torus of
radius `1 / 2` and winds `n` times around the solid torus. -/
noncomputable def windingCurve (n : ℤ) (z : Circle) : Circle × Metric.closedBall (0 : ℂ) 1 :=
  (z ^ n, ⟨(z : ℂ) / 2, by
    rw [mem_closedBall_zero_iff, norm_div, Circle.norm_coe]
    norm_num⟩)

/-- The curve `windingCurve n` is continuous. -/
theorem continuous_windingCurve (n : ℤ) : Continuous (windingCurve n) := by
  unfold windingCurve
  exact (continuous_zpow n).prodMk (Continuous.subtype_mk (continuous_circle_coe.div_const 2) _)

/-- The curve `windingCurve n` is injective. -/
theorem injective_windingCurve (n : ℤ) : Function.Injective (windingCurve n) := by
  intro z z' h
  have h2 : (z : ℂ) / 2 = (z' : ℂ) / 2 :=
    congrArg (fun q : Circle × Metric.closedBall (0 : ℂ) 1 => (q.2 : ℂ)) h
  exact Circle.coe_injective (by linear_combination 2 * h2)

/-- The circle coordinate of `windingCurve n z` is `z ^ n`. -/
theorem windingCurve_fst (n : ℤ) (z : Circle) : (windingCurve n z).1 = z ^ n := rfl

/-- The disc coordinate of `windingCurve n z` has modulus `1 / 2`. -/
theorem norm_windingCurve_snd (n : ℤ) (z : Circle) : ‖((windingCurve n z).2 : ℂ)‖ = 1 / 2 := by
  change ‖(z : ℂ) / 2‖ = 1 / 2
  rw [norm_div, Circle.norm_coe]
  norm_num

/-- A tube around the curve `windingCurve n`: the point `(z, w)` of the solid torus goes to
`(zⁿ exp (i Re w), (z / 2) (1 + Im w / 2))`. -/
noncomputable def windingTube (n : ℤ) (p : Circle × Metric.closedBall (0 : ℂ) 1) :
    Circle × Metric.closedBall (0 : ℂ) 1 :=
  (p.1 ^ n * Circle.exp (p.2 : ℂ).re, ⟨(p.1 : ℂ) / 2 * ((1 + (p.2 : ℂ).im / 2 : ℝ) : ℂ), by
    have h2 : ‖(p.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
    have h3 : |(p.2 : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans h2
    rw [mem_closedBall_zero_iff, norm_mul, norm_div, Circle.norm_coe, Complex.norm_real,
      Real.norm_eq_abs]
    have h4 := abs_le.1 h3
    rw [abs_of_nonneg (by linarith)]
    norm_num
    linarith⟩)

/-- The tube `windingTube n` is continuous. -/
theorem continuous_windingTube (n : ℤ) : Continuous (windingTube n) := by
  unfold windingTube
  have h1 : Continuous fun p : Circle × Metric.closedBall (0 : ℂ) 1 => (p.1 : ℂ) :=
    continuous_circle_coe.comp continuous_fst
  have h2 : Continuous fun p : Circle × Metric.closedBall (0 : ℂ) 1 => (p.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  refine Continuous.prodMk
    (((continuous_zpow n).comp continuous_fst).mul
      (Circle.exp.continuous.comp (Complex.continuous_re.comp h2)))
    (Continuous.subtype_mk ?_ _)
  have h3 : Continuous fun p : Circle × Metric.closedBall (0 : ℂ) 1 => (p.2 : ℂ).im :=
    Complex.continuous_im.comp h2
  fun_prop

/-- The tube `windingTube n` is injective. -/
theorem injective_windingTube (n : ℤ) : Function.Injective (windingTube n) := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ h
  have h1 : z ^ n * Circle.exp (w : ℂ).re = z' ^ n * Circle.exp (w' : ℂ).re :=
    congrArg Prod.fst h
  have h2 : (z : ℂ) / 2 * ((1 + (w : ℂ).im / 2 : ℝ) : ℂ) =
      (z' : ℂ) / 2 * ((1 + (w' : ℂ).im / 2 : ℝ) : ℂ) :=
    congrArg (fun q : Circle × Metric.closedBall (0 : ℂ) 1 => (q.2 : ℂ)) h
  have bw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  have bw' : ‖(w' : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w'.2
  have rw1 := abs_le.1 ((Complex.abs_re_le_norm _).trans bw)
  have rw2 := abs_le.1 ((Complex.abs_re_le_norm _).trans bw')
  have iw1 := abs_le.1 ((Complex.abs_im_le_norm _).trans bw)
  have iw2 := abs_le.1 ((Complex.abs_im_le_norm _).trans bw')
  have hnorm := congrArg norm h2
  rw [norm_mul, norm_mul, norm_div, norm_div, Circle.norm_coe, Circle.norm_coe, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith)] at hnorm
  have him : (w : ℂ).im = (w' : ℂ).im := by
    norm_num at hnorm
    linarith
  have hne : ((1 + (w' : ℂ).im / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    linarith
  rw [him] at h2
  have h3 : (z : ℂ) / 2 = (z' : ℂ) / 2 := mul_right_cancel₀ hne h2
  have hz : z = z' := Circle.coe_injective (by linear_combination 2 * h3)
  subst hz
  have h4 : Circle.exp (w : ℂ).re = Circle.exp (w' : ℂ).re := mul_left_cancel h1
  have hre : (w : ℂ).re = (w' : ℂ).re := by
    have hinj := Circle.exp_injOn_Ico (a := -1) (b := 2) (by linarith [Real.two_le_pi])
    exact hinj ⟨rw1.1, by linarith [rw1.2]⟩ ⟨rw2.1, by linarith [rw2.2]⟩ h4
  rw [Subtype.ext (Complex.ext hre him)]

/-- The tube `windingTube n` is a topological embedding. -/
theorem isEmbedding_windingTube (n : ℤ) : IsEmbedding (windingTube n) :=
  ((continuous_windingTube n).isClosedEmbedding (injective_windingTube n)).isEmbedding

/-- The tube `windingTube n` maps the core circle of the solid torus onto the curve
`windingCurve n`. -/
theorem windingTube_image_core (n : ℤ) :
    windingTube n '' {p | (p.2 : ℂ) = 0} = range (windingCurve n) := by
  have key : ∀ z : Circle, windingTube n (z, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) =
      windingCurve n z := by
    intro z
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp [windingTube, windingCurve]
    · simp [windingTube, windingCurve]
  ext q
  constructor
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    have hw' : w = ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := Subtype.ext hw
    rw [hw', key]
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z, ⟨0, Metric.mem_closedBall_self zero_le_one⟩), rfl, key z⟩

/-- The curve `windingCurve n` is the set of the points `(zⁿ, z / 2)`. -/
theorem range_windingCurve_eq_setOf (n : ℤ) :
    range (windingCurve n) = {p | ∃ z : Circle, p.1 = z ^ n ∧ (p.2 : ℂ) = (z : ℂ) / 2} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl, rfl⟩
  · rintro ⟨z, h1, h2⟩
    exact ⟨z, Prod.ext h1.symm (Subtype.ext h2.symm)⟩

/-- The curve `windingCurve n` is tame in the solid torus. -/
theorem exists_isTube_range_windingCurve (n : ℤ) : ∃ ν, IsTube (range (windingCurve n)) ν :=
  exists_isTube_of_isEmbedding_solidTorus (isEmbedding_windingTube n) (windingTube_image_core n)

/-! ### A meridian circle -/

/-- The meridian circle of radius `1 / 2` in the disc `{1} × D²` of the solid torus. -/
def meridianCircle : Set (Circle × Metric.closedBall (0 : ℂ) 1) :=
  {p | p.1 = 1 ∧ ‖(p.2 : ℂ)‖ = 1 / 2}

/-- The meridian circle is the curve that winds `0` times around the solid torus. -/
theorem range_windingCurve_zero : range (windingCurve 0) = meridianCircle := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨zpow_zero z, norm_windingCurve_snd 0 z⟩
  · rintro ⟨h1, h2⟩
    have hn : ‖2 * (q.2 : ℂ)‖ = 1 := by
      rw [norm_mul, h2]
      norm_num
    refine ⟨⟨2 * (q.2 : ℂ), mem_sphere_zero_iff_norm.2 hn⟩, ?_⟩
    refine Prod.ext ?_ (Subtype.ext ?_)
    · exact (zpow_zero _).trans h1.symm
    · change (2 * (q.2 : ℂ)) / 2 = (q.2 : ℂ)
      simp

/-- The meridian circle is tame in the solid torus. -/
theorem exists_isTube_meridianCircle : ∃ ν, IsTube meridianCircle ν := by
  rw [← range_windingCurve_zero]
  exact exists_isTube_range_windingCurve 0

/-- The meridian circle is not ambient isotopic to the core circle of the solid torus: it does
not wind around the solid torus. -/
theorem not_ambientIsotopic_meridianCircle_core :
    ¬ AmbientIsotopic meridianCircle
      {p : Circle × Metric.closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} := by
  rw [← range_windingCurve_zero]
  exact not_ambientIsotopic_core_of_fst_eq_zpow (n := 0) (by norm_num) (by norm_num)
    (continuous_windingCurve 0) (injective_windingCurve 0) (windingCurve_fst 0)

/-- The squares of the coordinates of a point of the closed unit ball of Euclidean `3`-space add
up to at most `1`. -/
theorem closedBall_coord_sq_le (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 ≤ 1 := by
  have h1 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  have h2 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin 3))]

/-- A closed `3`-ball in the solid torus that contains the meridian circle in its interior: the
point `(x₀, x₁, x₂)` of the unit ball goes to `(exp (i x₀), (3 / 4) (x₁ + i x₂))`. -/
noncomputable def meridianBall (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Circle × Metric.closedBall (0 : ℂ) 1 :=
  (Circle.exp (x.1 0), ⟨(3 / 4 : ℝ) • (⟨x.1 1, x.1 2⟩ : ℂ), by
    have h := closedBall_coord_sq_le x
    have h2 : ‖(⟨x.1 1, x.1 2⟩ : ℂ)‖ ^ 2 = x.1 1 ^ 2 + x.1 2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have h3 : ‖(⟨x.1 1, x.1 2⟩ : ℂ)‖ ≤ 1 := by
      nlinarith [norm_nonneg (⟨x.1 1, x.1 2⟩ : ℂ), sq_nonneg (x.1 0)]
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    linarith⟩)

/-- The map `meridianBall` is continuous. -/
theorem continuous_meridianBall : Continuous meridianBall := by
  unfold meridianBall
  have h : ∀ i : Fin 3, Continuous fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      x.1 i := fun i =>
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  refine Continuous.prodMk (Circle.exp.continuous.comp (h 0)) (Continuous.subtype_mk ?_ _)
  have h3 : Continuous fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (⟨x.1 1, x.1 2⟩ : ℂ) := by
    have : (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 => (⟨x.1 1, x.1 2⟩ : ℂ)) =
        fun x => Complex.equivRealProdCLM.symm (x.1 1, x.1 2) := by
      funext x
      rfl
    rw [this]
    exact Complex.equivRealProdCLM.symm.continuous.comp ((h 1).prodMk (h 2))
  exact h3.const_smul (3 / 4 : ℝ)

/-- The map `meridianBall` is injective. -/
theorem injective_meridianBall : Function.Injective meridianBall := by
  intro x y h
  have h1 : Circle.exp (x.1 0) = Circle.exp (y.1 0) := congrArg Prod.fst h
  have h2 : (3 / 4 : ℝ) • (⟨x.1 1, x.1 2⟩ : ℂ) = (3 / 4 : ℝ) • (⟨y.1 1, y.1 2⟩ : ℂ) :=
    congrArg (fun q : Circle × Metric.closedBall (0 : ℂ) 1 => (q.2 : ℂ)) h
  have hx := closedBall_coord_sq_le x
  have hy := closedBall_coord_sq_le y
  have hx0 : |x.1 0| ≤ 1 :=
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2)])
  have hy0 : |y.1 0| ≤ 1 :=
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (y.1 1), sq_nonneg (y.1 2)])
  have bx := abs_le.1 hx0
  have bY := abs_le.1 hy0
  have e0 : x.1 0 = y.1 0 := by
    have hinj := Circle.exp_injOn_Ico (a := -1) (b := 2) (by linarith [Real.two_le_pi])
    exact hinj ⟨bx.1, by linarith [bx.2]⟩ ⟨bY.1, by linarith [bY.2]⟩ h1
  have h3 : (⟨x.1 1, x.1 2⟩ : ℂ) = ⟨y.1 1, y.1 2⟩ :=
    smul_right_injective ℂ (by norm_num : (3 / 4 : ℝ) ≠ 0) h2
  have e1 : x.1 1 = y.1 1 := congrArg Complex.re h3
  have e2 : x.1 2 = y.1 2 := congrArg Complex.im h3
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

/-- The map `meridianBall` is a topological embedding of the closed unit ball. -/
theorem isEmbedding_meridianBall : IsEmbedding meridianBall :=
  (continuous_meridianBall.isClosedEmbedding injective_meridianBall).isEmbedding

/-- The meridian circle lies in the image of the open unit ball under `meridianBall`. -/
theorem meridianCircle_subset_image_meridianBall :
    meridianCircle ⊆ meridianBall '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
  rintro q ⟨h1, h2⟩
  have hsq : (q.2 : ℂ).re ^ 2 + (q.2 : ℂ).im ^ 2 = 1 / 4 := by
    have : ‖(q.2 : ℂ)‖ ^ 2 = (q.2 : ℂ).re ^ 2 + (q.2 : ℂ).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [← this, h2]
    norm_num
  have hnorm : ‖(!₂[0, 4 / 3 * (q.2 : ℂ).re, 4 / 3 * (q.2 : ℂ).im] : EuclideanSpace ℝ (Fin 3))‖ ^ 2
      = 4 / 9 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    simp
    nlinarith [hsq]
  have hlt :
      ‖(!₂[0, 4 / 3 * (q.2 : ℂ).re, 4 / 3 * (q.2 : ℂ).im] : EuclideanSpace ℝ (Fin 3))‖ < 1 := by
    nlinarith [norm_nonneg (!₂[0, 4 / 3 * (q.2 : ℂ).re, 4 / 3 * (q.2 : ℂ).im] :
      EuclideanSpace ℝ (Fin 3))]
  refine ⟨⟨!₂[0, 4 / 3 * (q.2 : ℂ).re, 4 / 3 * (q.2 : ℂ).im],
    mem_closedBall_zero_iff.2 hlt.le⟩, hlt, ?_⟩
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simp [meridianBall, h1]
  · apply Complex.ext <;> simp [meridianBall] <;> ring

/-! ### The standard tube of the unknot -/

/-- The standard tube of the great circle in the `3`-sphere is a topological embedding. -/
theorem isEmbedding_sphereTube : IsEmbedding sphereTube :=
  (continuous_sphereTube.isClosedEmbedding injective_sphereTube).isEmbedding

/-- The standard tube in the `3`-sphere maps the core circle of the solid torus onto the
unknot `Knot.sphereUnknot`. -/
theorem sphereTube_image_core : sphereTube '' {p | (p.2 : ℂ) = 0} = sphereUnknot := by
  ext x
  constructor
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    have hw' : (w : ℂ) = 0 := hw
    constructor <;> simp [sphereTube, hw']
  · rintro ⟨h2, h3⟩
    have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have hsq : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
      rw [hx, Fin.sum_univ_four] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      rw [h2, h3] at h
      linarith
    have hn : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ = 1 := by
      have : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith [hsq]
      nlinarith [norm_nonneg (⟨x.1 0, x.1 1⟩ : ℂ)]
    refine ⟨(⟨⟨x.1 0, x.1 1⟩, mem_sphere_zero_iff_norm.2 hn⟩, ⟨0, by simp⟩), rfl, ?_⟩
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> simp [sphereTube, tubeRadius, h2, h3]

/-! ### The great circle `z₁ = 0` -/

/-- The rotation `tilt (π / 2)` of the sphere carries the unknot, the great circle `z₂ = 0`, onto
the great circle `z₁ = 0`. -/
theorem tilt_image_sphereUnknot :
    tilt (Real.pi / 2) '' sphereUnknot =
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} := by
  ext y
  rw [Homeomorph.image_eq_preimage_symm]
  change (tiltFun (-(Real.pi / 2)) y).1 2 = 0 ∧ (tiltFun (-(Real.pi / 2)) y).1 3 = 0 ↔ _
  simp [tiltFun]

/-- The unknot is ambient isotopic to the great circle `z₁ = 0` of the `3`-sphere. -/
theorem ambientIsotopic_sphereUnknot_dualCircle :
    AmbientIsotopic sphereUnknot
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} := by
  rw [← tilt_image_sphereUnknot]
  exact ambientIsotopic_tilt_image _ _

/-- The great circle `z₁ = 0` of the `3`-sphere is tame: the rotated standard tube is a tube
around it. -/
theorem isTame_dualCircle :
    IsTame {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} :=
  IsTame.of_isEmbedding ((tilt (Real.pi / 2)).isEmbedding.comp isEmbedding_sphereTube)
    (by rw [image_comp, sphereTube_image_core, tilt_image_sphereUnknot])

/-! ### Squeezing a larger solid torus into the solid torus -/

/-- The radial squeeze of the complex plane that fixes the disc of radius `r` and moves the
circle of radius `t ≥ r` to the circle of radius `t - (t - r) / (2 - r)`.  For `0 < r < 1` it
maps the disc of radius `2` onto the unit disc. -/
noncomputable def radialSqueeze (r : ℝ) (w : ℂ) : ℂ :=
  (1 - max 0 (‖w‖ - r) / ((2 - r) * max ‖w‖ r)) • w

/-- The radial squeeze fixes the disc of radius `r`. -/
theorem radialSqueeze_of_norm_le {r : ℝ} {w : ℂ} (h : ‖w‖ ≤ r) : radialSqueeze r w = w := by
  simp [radialSqueeze, max_eq_left (sub_nonpos.2 h)]

/-- The factor by which the radial squeeze multiplies a point is positive. -/
theorem radialSqueeze_factor_pos {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (w : ℂ) :
    0 < 1 - max 0 (‖w‖ - r) / ((2 - r) * max ‖w‖ r) := by
  have hd : 0 < (2 - r) * max ‖w‖ r := mul_pos (by linarith) (lt_max_of_lt_right h0)
  rw [sub_pos, div_lt_one hd]
  rcases le_total ‖w‖ r with h | h
  · rw [max_eq_left (sub_nonpos.2 h)]
    exact hd
  · rw [max_eq_right (sub_nonneg.2 h), max_eq_left h]
    nlinarith [norm_nonneg w]

/-- The norm of a squeezed point. -/
theorem norm_radialSqueeze {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (w : ℂ) :
    ‖radialSqueeze r w‖ = ‖w‖ - max 0 (‖w‖ - r) / (2 - r) := by
  have hs := radialSqueeze_factor_pos h0 h1 w
  rw [radialSqueeze, norm_smul, Real.norm_of_nonneg hs.le]
  rcases le_total ‖w‖ r with h | h
  · rw [max_eq_left (sub_nonpos.2 h)]
    simp
  · have ht : 0 < ‖w‖ := lt_of_lt_of_le h0 h
    rw [max_eq_right (sub_nonneg.2 h), max_eq_left h]
    field_simp

/-- The radial squeeze maps the disc of radius `2` into the unit disc. -/
theorem norm_radialSqueeze_le_one {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ‖radialSqueeze r w‖ ≤ 1 := by
  rw [norm_radialSqueeze h0 h1]
  have h2 : 0 < 2 - r := by linarith
  rcases le_total ‖w‖ r with h | h
  · rw [max_eq_left (sub_nonpos.2 h)]
    simp
    linarith
  · rw [max_eq_right (sub_nonneg.2 h), sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h2]
    nlinarith

/-- The radial squeeze is continuous. -/
theorem continuous_radialSqueeze {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Continuous (radialSqueeze r) := by
  have hd : ∀ w : ℂ, (2 - r) * max ‖w‖ r ≠ 0 := fun w =>
    (mul_pos (by linarith) (lt_max_of_lt_right h0)).ne'
  unfold radialSqueeze
  fun_prop (disch := exact hd _)

/-- The radial squeeze is injective. -/
theorem radialSqueeze_injective {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Function.Injective (radialSqueeze r) := by
  intro w w' h
  have h2 : 0 < 2 - r := by linarith
  have hn : ‖w‖ - max 0 (‖w‖ - r) / (2 - r) = ‖w'‖ - max 0 (‖w'‖ - r) / (2 - r) := by
    rw [← norm_radialSqueeze h0 h1, ← norm_radialSqueeze h0 h1, h]
  have key : ∀ a b : ℝ, a ≤ b → a - max 0 (a - r) / (2 - r) = b - max 0 (b - r) / (2 - r) →
      a = b := by
    intro a b hab hEq
    have hm : max 0 (b - r) - max 0 (a - r) ≤ b - a := by
      rcases le_total a r with ha | ha <;> rcases le_total b r with hb | hb
      · rw [max_eq_left (sub_nonpos.2 ha), max_eq_left (sub_nonpos.2 hb)]
        linarith
      · rw [max_eq_left (sub_nonpos.2 ha), max_eq_right (sub_nonneg.2 hb)]
        linarith
      · rw [max_eq_right (sub_nonneg.2 ha), max_eq_left (sub_nonpos.2 hb)]
        linarith
      · rw [max_eq_right (sub_nonneg.2 ha), max_eq_right (sub_nonneg.2 hb)]
        linarith
    have hEq' : (b - a) * (2 - r) = max 0 (b - r) - max 0 (a - r) := by
      field_simp at hEq
      linarith
    nlinarith
  have ht : ‖w‖ = ‖w'‖ := by
    rcases le_total ‖w‖ ‖w'‖ with hle | hle
    · exact key _ _ hle hn
    · exact (key _ _ hle hn.symm).symm
  have hs := radialSqueeze_factor_pos h0 h1 w
  unfold radialSqueeze at h
  rw [← ht] at h
  exact smul_right_injective ℂ hs.ne' h

/-- A compact subset of the interior of the solid torus `S¹ × D²` lies in the solid torus of
some radius `r` with `0 < r < 1`. -/
theorem exists_lt_one_forall_norm_le {P : Set (Circle × Metric.closedBall (0 : ℂ) 1)}
    (hP : IsCompact P) (hint : ∀ p ∈ P, ‖(p.2 : ℂ)‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ p ∈ P, ‖(p.2 : ℂ)‖ ≤ r := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 2, by norm_num, by norm_num, fun p hp => absurd hp (notMem_empty p)⟩
  · have hc : Continuous fun p : Circle × Metric.closedBall (0 : ℂ) 1 => ‖(p.2 : ℂ)‖ :=
      (continuous_subtype_val.comp continuous_snd).norm
    obtain ⟨p₀, hp₀, hmax⟩ := hP.exists_isMaxOn hne hc.continuousOn
    exact ⟨max ‖(p₀.2 : ℂ)‖ (1 / 2), lt_max_of_lt_right (by norm_num),
      max_lt (hint p₀ hp₀) (by norm_num), fun p hp => (hmax hp).trans (le_max_left _ _)⟩

/-- A tube can be taken with a collar.  Let `e` be an embedding of the solid torus `S¹ × D²` in
a space and `P` a compact subset of the interior of the solid torus.  Then some embedding of the
larger solid torus `S¹ × {|w| ≤ 2}` agrees with `e` on `P` and on the core circle. -/
theorem exists_isEmbedding_collar {X : Type*} [TopologicalSpace X]
    {e : Circle × Metric.closedBall (0 : ℂ) 1 → X} (he : IsEmbedding e)
    {P : Set (Circle × Metric.closedBall (0 : ℂ) 1)} (hP : IsCompact P)
    (hint : ∀ p ∈ P, ‖(p.2 : ℂ)‖ < 1) :
    ∃ E : Circle × Metric.closedBall (0 : ℂ) 2 → X, IsEmbedding E ∧
      ∀ p : Circle × Metric.closedBall (0 : ℂ) 1, p ∈ P ∨ (p.2 : ℂ) = 0 →
        E (p.1, Set.inclusion (Metric.closedBall_subset_closedBall one_le_two) p.2) = e p := by
  obtain ⟨r, h0, h1, hr⟩ := exists_lt_one_forall_norm_le hP hint
  let g : Circle × Metric.closedBall (0 : ℂ) 2 → Circle × Metric.closedBall (0 : ℂ) 1 := fun p =>
    (p.1, ⟨radialSqueeze r p.2, mem_closedBall_zero_iff.2
      (norm_radialSqueeze_le_one h0 h1 (mem_closedBall_zero_iff.1 p.2.2))⟩)
  have hg : Continuous g :=
    continuous_fst.prodMk (((continuous_radialSqueeze h0 h1).comp
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hinj : Function.Injective g := by
    intro p q hpq
    have h2 : radialSqueeze r p.2 = radialSqueeze r q.2 := congrArg (fun x => (x.2 : ℂ)) hpq
    have h3 : (g p).1 = (g q).1 := congrArg Prod.fst hpq
    exact Prod.ext h3 (Subtype.ext (radialSqueeze_injective h0 h1 h2))
  refine ⟨e ∘ g, he.comp (hg.isClosedEmbedding hinj).isEmbedding, fun p hp => ?_⟩
  have hle : ‖(p.2 : ℂ)‖ ≤ r := by
    rcases hp with hp | hp
    · exact hr p hp
    · rw [hp, norm_zero]
      exact h0.le
  change e (p.1, ⟨radialSqueeze r (p.2 : ℂ), _⟩) = e p
  congr 1
  exact Prod.ext rfl (Subtype.ext (radialSqueeze_of_norm_le hle))

/-! ### Graphs over the circle are isotopic to the core -/

/-- The Möbius transformation `w ↦ (w - a) / (1 - ā w)` of the unit disc, which moves `a` to the
centre. -/
noncomputable def mobius (a w : ℂ) : ℂ :=
  (w - a) / (1 - (starRingEnd ℂ) a * w)

/-- The Möbius transformation with parameter `0` is the identity. -/
theorem mobius_zero (w : ℂ) : mobius 0 w = w := by
  simp [mobius]

/-- The Möbius transformation with parameter `a` maps `a` to the centre. -/
theorem mobius_self (a : ℂ) : mobius a a = 0 := by
  simp [mobius]

/-- The denominator of the Möbius transformation does not vanish on the closed unit disc. -/
theorem one_sub_conj_mul_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - (starRingEnd ℂ) a * w ≠ 0 := by
  intro h
  have h1 : (starRingEnd ℂ) a * w = 1 := by linear_combination -h
  have h2 : ‖(starRingEnd ℂ) a * w‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h2
  nlinarith [norm_nonneg a, norm_nonneg w]

/-- The Möbius transformation maps the closed unit disc into itself. -/
theorem norm_mobius_le_one {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) : ‖mobius a w‖ ≤ 1 := by
  have hD := one_sub_conj_mul_ne_zero ha hw
  rw [mobius, norm_div, div_le_one (norm_pos_iff.2 hD)]
  have key : Complex.normSq (1 - (starRingEnd ℂ) a * w) - Complex.normSq (w - a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq w) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  have ha' : Complex.normSq a ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have hw' : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have h3 : Complex.normSq (w - a) ≤ Complex.normSq (1 - (starRingEnd ℂ) a * w) := by
    nlinarith [mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hw')]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h3
  exact le_of_sq_le_sq h3 (norm_nonneg _)

/-- The Möbius transformations with parameters `a` and `-a` are inverse to each other on the
closed unit disc. -/
theorem mobius_neg_mobius {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    mobius (-a) (mobius a w) = w := by
  have hD := one_sub_conj_mul_ne_zero ha hw
  have hN := one_sub_conj_mul_ne_zero ha ha.le
  have hE : 1 - (starRingEnd ℂ) (-a) * mobius a w ≠ 0 :=
    one_sub_conj_mul_ne_zero (by rwa [norm_neg]) (norm_mobius_le_one ha hw)
  rw [mobius, div_eq_iff hE]
  unfold mobius
  rw [map_neg]
  generalize (starRingEnd ℂ) a = c at hD
  have hD' : 1 - w * c ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

/-- The Möbius transformation is continuous in its parameter and its argument together. -/
theorem continuous_mobius_comp {X : Type*} [TopologicalSpace X] {a w : X → ℂ}
    (ha : Continuous a) (hw : Continuous w) (ha1 : ∀ x, ‖a x‖ < 1) (hw1 : ∀ x, ‖w x‖ ≤ 1) :
    Continuous fun x => mobius (a x) (w x) :=
  (hw.sub ha).div (continuous_const.sub ((Complex.continuous_conj.comp ha).mul hw))
    fun x => one_sub_conj_mul_ne_zero (ha1 x) (hw1 x)

/-- A multiple `s g` of a number `g` of modulus less than `1` by a real number `s` with
`|s| ≤ 1` has modulus less than `1`. -/
theorem norm_real_mul_lt_one {s : ℝ} (hs : |s| ≤ 1) {g : ℂ} (hg : ‖g‖ < 1) :
    ‖(s : ℂ) * g‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [abs_nonneg s, norm_nonneg g]

/-- The fibrewise Möbius homeomorphism of the solid torus `S¹ × D²` that moves the graph of
`s g`, for a continuous map `g` from the circle to the open unit disc and a real number `s` with
`|s| ≤ 1`, onto the core: `(ζ, w) ↦ (ζ, (w - s g(ζ)) / (1 - s conj(g(ζ)) w))`. -/
noncomputable def graphSlide {g : Circle → ℂ} (hg : Continuous g) (hg1 : ∀ ζ, ‖g ζ‖ < 1)
    (s : ℝ) (hs : |s| ≤ 1) :
    (Circle × Metric.closedBall (0 : ℂ) 1) ≃ₜ (Circle × Metric.closedBall (0 : ℂ) 1) where
  toFun p := (p.1, ⟨mobius ((s : ℂ) * g p.1) p.2, mem_closedBall_zero_iff.2
    (norm_mobius_le_one (norm_real_mul_lt_one hs (hg1 p.1)) (mem_closedBall_zero_iff.1 p.2.2))⟩)
  invFun p := (p.1, ⟨mobius (-((s : ℂ) * g p.1)) p.2, mem_closedBall_zero_iff.2
    (norm_mobius_le_one (by rw [norm_neg]; exact norm_real_mul_lt_one hs (hg1 p.1))
      (mem_closedBall_zero_iff.1 p.2.2))⟩)
  left_inv p := Prod.ext rfl (Subtype.ext
    (mobius_neg_mobius (norm_real_mul_lt_one hs (hg1 p.1)) (mem_closedBall_zero_iff.1 p.2.2)))
  right_inv p := Prod.ext rfl (Subtype.ext (by
    have h := mobius_neg_mobius (a := -((s : ℂ) * g p.1)) (w := (p.2 : ℂ))
      (by rw [norm_neg]; exact norm_real_mul_lt_one hs (hg1 p.1))
      (mem_closedBall_zero_iff.1 p.2.2)
    rwa [neg_neg] at h))
  continuous_toFun := continuous_fst.prodMk (Continuous.subtype_mk
    (continuous_mobius_comp (continuous_const.mul (hg.comp continuous_fst))
      (continuous_subtype_val.comp continuous_snd)
      (fun p => norm_real_mul_lt_one hs (hg1 p.1))
      (fun p => mem_closedBall_zero_iff.1 p.2.2)) _)
  continuous_invFun := continuous_fst.prodMk (Continuous.subtype_mk
    (continuous_mobius_comp (a := fun p : Circle × Metric.closedBall (0 : ℂ) 1 =>
        -((s : ℂ) * g p.1)) (continuous_const.mul (hg.comp continuous_fst)).neg
      (continuous_subtype_val.comp continuous_snd)
      (fun p => by rw [norm_neg]; exact norm_real_mul_lt_one hs (hg1 p.1))
      (fun p => mem_closedBall_zero_iff.1 p.2.2)) _)

/-- The graph of a continuous map from the circle to the open unit disc is ambient isotopic, in
the solid torus `S¹ × D²`, to the core circle `S¹ × {0}`. -/
theorem ambientIsotopic_graph_core {g : Circle → ℂ} (hg : Continuous g)
    (hg1 : ∀ ζ, ‖g ζ‖ < 1) :
    AmbientIsotopic {p : Circle × Metric.closedBall (0 : ℂ) 1 | (p.2 : ℂ) = g p.1}
      {p | (p.2 : ℂ) = 0} := by
  have hs : ∀ t : unitInterval, |(t : ℝ)| ≤ 1 := fun t => by
    rw [abs_of_nonneg t.2.1]; exact t.2.2
  refine ⟨fun t => graphSlide hg hg1 t (hs t), ?_, ?_, ?_⟩
  · exact (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk
      (continuous_mobius_comp
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
          (hg.comp (continuous_fst.comp continuous_snd)))
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
        (fun p => norm_real_mul_lt_one (hs p.1) (hg1 p.2.1))
        (fun p => mem_closedBall_zero_iff.1 p.2.2.2)) _)
  · ext p
    · rfl
    · change mobius (((0 : unitInterval) : ℝ) * g p.1) p.2 = p.2
      simp [mobius_zero]
  · ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      change mobius (((1 : unitInterval) : ℝ) * g q.1) q.2 = 0
      change (q.2 : ℂ) = g q.1 at hq
      rw [hq]
      simp [mobius_self]
    · intro hp
      refine ⟨(graphSlide hg hg1 _ (hs 1)).symm p, ?_, Homeomorph.apply_symm_apply _ p⟩
      change (p.2 : ℂ) = 0 at hp
      change mobius (-(((1 : unitInterval) : ℝ) * g p.1)) p.2 = g p.1
      rw [hp]
      simp [mobius]

/-! ### Tame knots of the solid torus lie in its interior -/

/-- A continuous injective map of the solid torus `S¹ × D²` into itself sends the open solid
torus into the open solid torus: by invariance of domain its image is open in `S¹ × ℂ`, so it
cannot meet the boundary torus. -/
theorem image_openSolidTorus_subset
    {ν : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1} (hν : Continuous ν)
    (hinj : Function.Injective ν) :
    ν '' {p | ‖(p.2 : ℂ)‖ < 1} ⊆ {p | ‖(p.2 : ℂ)‖ < 1} := by
  have hj : Continuous fun p : Circle × closedBall (0 : ℂ) 1 => (p.1, (p.2 : ℂ)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hjinj : Function.Injective fun p : Circle × closedBall (0 : ℂ) 1 => (p.1, (p.2 : ℂ)) := by
    intro p q h
    have h' : (p.1, (p.2 : ℂ)) = (q.1, (q.2 : ℂ)) := h
    rw [Prod.mk.injEq] at h'
    exact Prod.ext h'.1 (Subtype.ext h'.2)
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℂ) = 3 := by
    rw [finrank_prod, finrank_euclideanSpace_fin, Complex.finrank_real_complex]
  have hM : ∀ q : Circle × ℂ,
      ∃ ψ : OpenPartialHomeomorph (Circle × ℂ) (EuclideanSpace ℝ (Fin 1) × ℂ), q ∈ ψ.source :=
    fun q => ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) q.1).prod (OpenPartialHomeomorph.refl ℂ),
      by simp⟩
  have hopen := isOpen_image_openSolidTorus (M := Circle × ℂ) hdim continuous_id
    Function.injective_id hM (hj.comp hν) (hjinj.comp hinj)
  rintro _ ⟨p, hp, rfl⟩
  by_contra hlt
  have hle : ‖((ν p).2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (ν p).2.2
  have h1 : ‖((ν p).2 : ℂ)‖ = 1 := le_antisymm hle (not_lt.1 hlt)
  have hφ : Continuous fun s : ℝ => ((ν p).1, ((1 + s : ℝ) : ℂ) * ((ν p).2 : ℂ)) :=
    continuous_const.prodMk
      ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul
        continuous_const)
  have h0 : (0 : ℝ) ∈ (fun s : ℝ => ((ν p).1, ((1 + s : ℝ) : ℂ) * ((ν p).2 : ℂ))) ⁻¹'
      ((fun p : Circle × closedBall (0 : ℂ) 1 => (p.1, (p.2 : ℂ))) ∘ ν ''
        {p | ‖(p.2 : ℂ)‖ < 1}) := by
    refine ⟨p, hp, ?_⟩
    simp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage hφ) 0 h0
  have hmem : ε / 2 ∈ ball (0 : ℝ) ε := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨q, -, hq⟩ := hball hmem
  have hq' : ((ν q).1, ((ν q).2 : ℂ)) = ((ν p).1, ((1 + ε / 2 : ℝ) : ℂ) * ((ν p).2 : ℂ)) := hq
  rw [Prod.mk.injEq] at hq'
  have hq2 : ((ν q).2 : ℂ) = ((1 + ε / 2 : ℝ) : ℂ) * ((ν p).2 : ℂ) := hq'.2
  have hle' : ‖((ν q).2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (ν q).2.2
  rw [hq2, norm_mul, Complex.norm_real, Real.norm_eq_abs, h1, mul_one,
    abs_of_pos (by linarith)] at hle'
  linarith

/-- A tame subset of the solid torus `S¹ × D²` lies in its interior `S¹ × B²`. -/
theorem norm_lt_one_of_isTube {P : Set (Circle × closedBall (0 : ℂ) 1)} (hP : ∃ ν, IsTube P ν)
    {p : Circle × closedBall (0 : ℂ) 1} (hp : p ∈ P) : ‖(p.2 : ℂ)‖ < 1 := by
  obtain ⟨ν, hν, rfl, -⟩ := hP
  obtain ⟨q, hq, rfl⟩ := hp
  refine image_openSolidTorus_subset hν.continuous hν.injective ⟨q, ?_, rfl⟩
  have hq' : (q.2 : ℂ) = 0 := hq
  change ‖(q.2 : ℂ)‖ < 1
  rw [hq', norm_zero]
  exact zero_lt_one

end Knot.Pattern
