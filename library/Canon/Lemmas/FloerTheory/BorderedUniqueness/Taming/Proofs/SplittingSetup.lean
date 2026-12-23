/-
The tube of a tame bordered diagram at the crossing of its loops.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Basic
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.Push
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingGauge
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Hex.TorusParametrisation

/-!
# The tube at the crossing of the loops

In a tame bordered diagram the product over the torus carries a tube from the middle square of
the boundary torus to a small square about the crossing of the loops.  The tube added to the
handlebody and taken away from the compression body gives the two pieces of a splitting along the
punctured surface.

## Main definitions

* `FloerTheory.BorderedUniqueness.squareMap`: the plane with round and square norm identified, the
  axes turned to those of the parametrisation.
* `FloerTheory.BorderedUniqueness.tubeRadius`: the radius of the tube at each height.
* `FloerTheory.BorderedUniqueness.SplittingSetup`: the choices.
* `FloerTheory.BorderedUniqueness.SplittingSetup.upperPiece`,
  `FloerTheory.BorderedUniqueness.SplittingSetup.lowerPiece`: the pieces.

## Main results

* `FloerTheory.BorderedUniqueness.SplittingSetup.inter_pieces`: they meet in the surface of the
  tube.
* `FloerTheory.BorderedUniqueness.SplittingSetup.isOpen_image_column`: the column over the crossing.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Metric Topology Filter BorderedFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- Twice the larger absolute value of a coordinate. -/
def squareGauge (z : ℂ) : ℝ := 2 * max |z.re| |z.im|

theorem isGauge_squareGauge : IsGauge squareGauge where
  continuous := by unfold squareGauge; fun_prop
  map_smul r hr z := by
    simp only [squareGauge, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul,
      abs_of_nonneg hr, ← mul_max_of_nonneg _ _ hr]
    ring
  pos z hz := by
    have : 0 < max |z.re| |z.im| := by
      by_contra h
      obtain ⟨h1, h2⟩ := max_le_iff.1 (not_lt.1 h)
      exact hz (Complex.ext (abs_nonpos_iff.1 h1) (abs_nonpos_iff.1 h2))
    unfold squareGauge
    positivity

/-- The disc of radius `r` goes to the square of side `r`, each ray to a ray, the real axis to
the vertical and the imaginary to the horizontal one, both reversed. -/
def squareMap : ℂ ≃ₜ ℝ × ℝ :=
  ({ toFun := fun z => (‖z‖ / squareGauge z) • z
     invFun := fun z => (squareGauge z / ‖z‖) • z
     left_inv := isGauge_norm.rescale_rescale isGauge_squareGauge
     right_inv := isGauge_squareGauge.rescale_rescale isGauge_norm
     continuous_toFun := isGauge_norm.continuous_rescale isGauge_squareGauge
     continuous_invFun := isGauge_squareGauge.continuous_rescale isGauge_norm } : ℂ ≃ₜ ℂ).trans
    { toFun := fun z => (-z.im, -z.re)
      invFun := fun p => ⟨-p.2, -p.1⟩
      left_inv := fun z => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_snd.neg.prodMk continuous_fst.neg) }

theorem squareMap_apply (z : ℂ) :
    squareMap z = (-(‖z‖ / squareGauge z * z.im), -(‖z‖ / squareGauge z * z.re)) := by
  show (-((‖z‖ / squareGauge z) • z).im, -((‖z‖ / squareGauge z) • z).re) = _
  simp

theorem norm_squareMap (z : ℂ) : ‖squareMap z‖ = ‖z‖ / 2 := by
  have h := isGauge_norm.apply_rescale isGauge_squareGauge z
  rw [squareMap_apply, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_neg,
    max_comm]
  simp only [squareGauge, Complex.smul_re, Complex.smul_im, smul_eq_mul] at h ⊢
  linarith

theorem squareMap_zero : squareMap 0 = 0 := by
  simp [squareMap_apply]

theorem squareMap_smul {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : squareMap (r • z) = r • squareMap z := by
  rcases hr.eq_or_lt with rfl | hr'
  · simp [squareMap_zero]
  have hk : ‖r • z‖ / squareGauge (r • z) = ‖z‖ / squareGauge z := by
    rw [isGauge_norm.map_smul r hr, isGauge_squareGauge.map_smul r hr,
      mul_div_mul_left _ _ hr'.ne']
  simp only [squareMap_apply, hk, Complex.smul_re, Complex.smul_im, smul_eq_mul, Prod.smul_mk]
  ext <;> ring

/-- The signs of the coordinates. -/
theorem sign_squareMap (z : ℂ) :
    SignType.sign (squareMap z).1 = -SignType.sign z.im ∧
      SignType.sign (squareMap z).2 = -SignType.sign z.re := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [squareMap_zero]
  have hk : 0 < ‖z‖ / squareGauge z := div_pos (norm_pos_iff.2 hz) (isGauge_squareGauge.pos z hz)
  simp only [squareMap_apply, Left.sign_neg, sign_mul, sign_pos hk, one_mul, and_self]

/-- The unit circle, clockwise from `exp (iπ/4)`, is the square coordinate of the circle of the
torus, counterclockwise from `1`. -/
theorem squareMap_exp (r : ℝ) (hr : 0 ≤ r) (t : ℝ) :
    squareMap ((r : ℂ) * Complex.exp (((π / 4 - 2 * π * t : ℝ) : ℂ) * Complex.I)) =
      r • torusCoord (Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)) := by
  rw [← Complex.real_smul, squareMap_smul hr]
  congr 1
  set θ := 2 * π * t
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hre : (Complex.exp (((π / 4 - θ : ℝ) : ℂ) * Complex.I)).re =
      Real.sqrt 2 / 2 * (Real.cos θ + Real.sin θ) := by
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  have him : (Complex.exp (((π / 4 - θ : ℝ) : ℂ) * Complex.I)).im =
      Real.sqrt 2 / 2 * (Real.cos θ - Real.sin θ) := by
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  have hmax : |Real.cos θ| + |Real.sin θ| =
      max |Real.cos θ + Real.sin θ| |Real.cos θ - Real.sin θ| := by
    rcases le_total 0 (Real.cos θ) with h | h <;> rcases le_total 0 (Real.sin θ) with h' | h' <;>
      simp only [abs_of_nonneg, abs_of_nonpos, h, h']
    · rw [max_eq_left (abs_le_abs (by linarith) (by linarith)), abs_of_nonneg (by linarith)]
    · rw [max_eq_right (abs_le_abs (by linarith) (by linarith)), abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith : Real.cos θ - Real.sin θ ≤ 0),
        max_eq_right (abs_le.2 ⟨by linarith, by linarith⟩)]
      ring
    · rw [abs_of_nonpos (by linarith : Real.cos θ + Real.sin θ ≤ 0),
        max_eq_left (abs_le.2 ⟨by linarith, by linarith⟩)]
      ring
  rw [squareMap_apply, torusCoord]
  simp only [squareGauge, hre, him, abs_mul, TorusSurface.squareCoord, TorusSurface.toSquare,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    abs_of_pos (div_pos h2 two_pos), ← mul_max_of_nonneg _ _ (div_pos h2 two_pos).le, ← hmax]
  have hpos : 0 < |Real.cos θ| + |Real.sin θ| := by
    by_contra h
    have h3 : |Real.cos θ| = 0 := le_antisymm (by linarith [abs_nonneg (Real.sin θ)]) (abs_nonneg _)
    have h4 : |Real.sin θ| = 0 := le_antisymm (by linarith [abs_nonneg (Real.cos θ)]) (abs_nonneg _)
    have := Real.sin_sq_add_cos_sq θ
    rw [abs_eq_zero.1 h3, abs_eq_zero.1 h4] at this
    norm_num at this
  ext <;> simp only <;> field_simp

/-- The radius of the tube at the height `r`, falling from one half at the boundary to `σ`. -/
def tubeRadius (σ r : ℝ) : ℝ := 1 / 2 + (σ - 1 / 2) * r

theorem continuous_tubeRadius (σ : ℝ) : Continuous (tubeRadius σ) := by
  unfold tubeRadius; fun_prop

@[simp] theorem tubeRadius_zero (σ : ℝ) : tubeRadius σ 0 = 1 / 2 := by simp [tubeRadius]

@[simp] theorem tubeRadius_one (σ : ℝ) : tubeRadius σ 1 = σ := by simp [tubeRadius]

theorem tubeRadius_mem {σ r : ℝ} (hσ : σ ≤ 1 / 2) (hr : r ∈ Icc (0 : ℝ) 1) :
    tubeRadius σ r ∈ Icc σ (1 / 2) := by
  constructor <;> simp only [tubeRadius] <;> nlinarith [hr.1, hr.2]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The choices for the tube: the slabs and product of the compression body, a collar of the
surface, a chart of the surface at the crossing that is the top of the product in square
coordinates, the width `δ` of the bands about the axes and the radius `σ`. -/
structure SplittingSetup (φ : ℝ × ℝ → M) {g : ℕ} (C U : Set M) (a : Fin g → Circle → M)
    (b : Fin (g + 1) → Circle → M) (l : Fin 2 → Circle → M) where
  /-- The slabs. -/
  slab : Fin g → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M
  /-- The product. -/
  prod : (ℝ × ℝ) × ℝ → M
  /-- The collar. -/
  collar : ↥(C ∩ U) × ℝ → M
  /-- The chart at the crossing. -/
  chart : OpenPartialHomeomorph ↥(C ∩ U) ℂ
  /-- The radius of the top of the tube. -/
  σ : ℝ
  /-- The width of the bands. -/
  δ : ℝ
  isTameDiagram : IsTameDiagram ((𝓡∂ 3).boundary M) φ g C U a b l
  isBorderedStructure : IsBorderedStructure ((𝓡∂ 3).boundary M) φ
  isCompressionBody : IsTameCompressionBody ((𝓡∂ 3).boundary M) φ C U a l slab prod
  collar_spec : IsOpenEmbedding collar ∧ Disjoint (range collar) ((𝓡∂ 3).boundary M) ∧
    (∀ x, collar (x, 0) = x) ∧ (∀ p, collar p ∈ U ↔ p.2 ≤ 0) ∧ ∀ p, collar p ∈ C ↔ 0 ≤ p.2
  σ_pos : 0 < σ
  σ_le : 2 * σ ≤ δ
  δ_lt : δ < 1 / 8
  chart_target : ball (0 : ℂ) (4 * σ) ⊆ chart.target
  chart_apply : ∀ z ∈ ball (0 : ℂ) (4 * σ),
    ((chart.symm z : ↥(C ∩ U)) : M) = prod (squareMap z, 1)
  /-- The β-circles miss the top of the tube. -/
  beta_off : ∀ j, ∀ z ∈ ball (0 : ℂ) (4 * σ), prod (squareMap z, 1) ∉ range (b j)
  /-- The faces of the slabs are off the bands about the axes. -/
  face_off : ∀ i w (x : ℝ × ℝ), ‖x‖ ≤ 1 / 2 → slab i w = prod (x, 1) → δ < |x.1| ∧ δ < |x.2|

namespace SplittingSetup

variable {φ : ℝ × ℝ → M} {g : ℕ} {C U : Set M} {a : Fin g → Circle → M}
  {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} (d : SplittingSetup φ C U a b l)

/-- The point of the product at the height `r` over the point with square coordinates of `z`. -/
def point (z : ℂ) (r : ℝ) : M := d.prod (squareMap z, r)

/-- The parameters of the closed tube. -/
def tubeSet : Set (ℂ × ℝ) := {q | q.2 ∈ Icc (0 : ℝ) 1 ∧ ‖q.1‖ ≤ tubeRadius d.σ q.2}

/-- The parameters of the wall of the tube. -/
def wallSet : Set (ℂ × ℝ) := {q | q.2 ∈ Icc (0 : ℝ) 1 ∧ ‖q.1‖ = tubeRadius d.σ q.2}

/-- The tube. -/
def tube : Set M := (fun q : ℂ × ℝ => d.point q.1 q.2) '' d.tubeSet

/-- The tube without its wall. -/
def openTube : Set M :=
  (fun q : ℂ × ℝ => d.point q.1 q.2) '' {q | q.2 ∈ Icc (0 : ℝ) 1 ∧ ‖q.1‖ < tubeRadius d.σ q.2}

/-- The handlebody with the tube. -/
def upperPiece : Set M := U ∪ d.tube

/-- The compression body without the open tube. -/
def lowerPiece : Set M := C \ d.openTube

/-- The wall of the tube. -/
def wall : Set M := (fun q : ℂ × ℝ => d.point q.1 q.2) '' d.wallSet

theorem σ_lt : d.σ < 1 / 16 := by linarith [d.σ_le, d.δ_lt]

include d in
theorem compactSpace : CompactSpace M := d.isBorderedStructure.compactSpace

include d in
theorem boundary_eq : range φ = (𝓡∂ 3).boundary M := d.isBorderedStructure.range_eq

theorem prod_zero (x : ℝ × ℝ) : d.prod (x, 0) = φ x := d.isCompressionBody.apply_zero x

theorem prod_mem {x : ℝ × ℝ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : d.prod (x, r) ∈ C :=
  (d.isCompressionBody.image_eq.le ⟨(x, r), ⟨mem_univ _, hr⟩, rfl⟩).1

theorem point_mem {z : ℂ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : d.point z r ∈ C := d.prod_mem hr

theorem prod_eq_iff {x y : ℝ × ℝ} {r r' : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1) :
    d.prod (x, r) = d.prod (y, r') ↔ r = r' ∧ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ)) := by
  rw [d.isCompressionBody.apply_eq_iff x y r hr r' hr', d.isBorderedStructure.apply_eq_iff]

/-- The product is one to one over the open square. -/
theorem eq_of_prod_eq {x y : ℝ × ℝ} {r r' : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hr' : r' ∈ Icc (0 : ℝ) 1) (hx : ‖x‖ < 1 / 2) (hy : ‖y‖ ≤ 1 / 2)
    (h : d.prod (x, r) = d.prod (y, r')) : x = y ∧ r = r' := by
  obtain ⟨rfl, i, j, hij⟩ := (d.prod_eq_iff hr hr').1 h
  have h1 : |x.1| < 1 / 2 ∧ |x.2| < 1 / 2 := by
    simpa [Prod.norm_def, max_lt_iff] using hx
  have h2 : |y.1| ≤ 1 / 2 ∧ |y.2| ≤ 1 / 2 := by
    simpa [Prod.norm_def, max_le_iff] using hy
  have key : ∀ (n : ℤ) (u v : ℝ), |u| < 1 / 2 → |v| ≤ 1 / 2 → u = v + n → n = 0 :=
    fun n u v hu hv e => by
      have : |(n : ℝ)| < 1 := by
        rw [show (n : ℝ) = u - v by linarith]
        exact (abs_sub _ _).trans_lt (by linarith)
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [key i _ _ h1.1 h2.1 (congrArg Prod.fst hij :), key j _ _ h1.2 h2.2
    (congrArg Prod.snd hij :)] at hij
  exact ⟨hij.trans (Prod.ext (by simp) (by simp)), rfl⟩

theorem eq_of_point_eq {z w : ℂ} {r r' : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1)
    (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) (h : d.point z r = d.point w r') : z = w ∧ r = r' := by
  obtain ⟨h1, h2⟩ := d.eq_of_prod_eq hr hr' (by rw [norm_squareMap]; linarith)
    (by rw [norm_squareMap]; linarith) h
  exact ⟨squareMap.injective h1, h2⟩

theorem continuousOn_point :
    ContinuousOn (fun q : ℂ × ℝ => d.point q.1 q.2) (univ ×ˢ Icc (0 : ℝ) 1) :=
  d.isCompressionBody.continuousOn.comp
    ((squareMap.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
    fun _ hq => ⟨mem_univ _, hq.2⟩

theorem point_one {z : ℂ} (hz : ‖z‖ < 4 * d.σ) :
    d.point z 1 = (d.chart.symm z : M) :=
  (d.chart_apply z (mem_ball_zero_iff.2 hz)).symm

theorem point_one_mem {z : ℂ} (hz : ‖z‖ < 4 * d.σ) : d.point z 1 ∈ C ∩ U :=
  d.point_one hz ▸ (d.chart.symm z).2

/-- Below the top the product misses the handlebody. -/
theorem prod_notMem {x : ℝ × ℝ} {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : d.prod (x, r) ∉ U :=
  fun h => hr.2.ne ((d.isCompressionBody.top_iff x r (Ico_subset_Icc_self hr)).1 (.inl h))

/-- A point of a slab on the product is on a face and at the top. -/
theorem slab_eq_prod {i : Fin g} {w : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1} {x : ℝ × ℝ} {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (h : d.slab i w = d.prod (x, r)) : |(w.2 : ℝ)| = 1 ∧ r = 1 := by
  have hB := d.isCompressionBody
  have hw : |(w.2 : ℝ)| = 1 := by
    refine le_antisymm (abs_le.2 w.2.2) (not_lt.1 fun hlt => ?_)
    exact (hB.image_eq.le ⟨(x, r), ⟨mem_univ _, hr⟩, rfl⟩).2 (mem_iUnion.2 ⟨i, w, hlt, h⟩)
  exact ⟨hw, (hB.top_iff x r hr).1 (.inr ⟨i, w, hw, h⟩)⟩

/-- The slabs miss the product over the middle square of side `2δ`. -/
theorem point_notMem_slab {z : ℂ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hz : ‖z‖ ≤ 2 * d.δ)
    (i : Fin g) :
    d.point z r ∉ range (d.slab i) := by
  rintro ⟨w, hw⟩
  obtain ⟨-, rfl⟩ := d.slab_eq_prod hr hw
  have hn : ‖squareMap z‖ ≤ d.δ := by rw [norm_squareMap]; linarith
  have := d.face_off i w _ (by linarith [d.δ_lt]) hw
  linarith [this.1, (norm_fst_le (squareMap z)).trans hn, Real.norm_eq_abs (squareMap z).1]

/-- Every point of the product is over a point of the closed square. -/
theorem exists_prod_eq {x : ℝ × ℝ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ y : ℝ × ℝ, ‖y‖ ≤ 1 / 2 ∧ d.prod (y, r) = d.prod (x, r) := by
  obtain ⟨z, hz, i, j, h⟩ := exists_torusCoord_eq x
  refine ⟨torusCoord z, ?_, (d.prod_eq_iff hr hr).2 ⟨rfl, -i, -j, ?_⟩⟩
  · have := max_abs_torusCoord z
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, this]
    linarith
  · rw [h]
    ext <;> simp

theorem mem_openTube_iff {z : ℂ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hz : ‖z‖ ≤ 1) :
    d.point z r ∈ d.openTube ↔ ‖z‖ < tubeRadius d.σ r := by
  refine ⟨?_, fun h => ⟨(z, r), ⟨hr, h⟩, rfl⟩⟩
  rintro ⟨⟨w, r'⟩, ⟨hr', hw⟩, e⟩
  have h1 := (tubeRadius_mem (by linarith [d.σ_lt] : d.σ ≤ 1 / 2) hr').2
  obtain ⟨h2, h3⟩ := d.eq_of_point_eq hr' hr (by linarith) hz e
  simp only at h2 h3
  rwa [← h2, ← h3]

theorem mem_tube_iff {z : ℂ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hz : ‖z‖ ≤ 1) :
    d.point z r ∈ d.tube ↔ ‖z‖ ≤ tubeRadius d.σ r := by
  refine ⟨?_, fun h => ⟨(z, r), ⟨hr, h⟩, rfl⟩⟩
  rintro ⟨⟨w, r'⟩, ⟨hr', hw⟩, e⟩
  have h1 := (tubeRadius_mem (by linarith [d.σ_lt] : d.σ ≤ 1 / 2) hr').2
  obtain ⟨h2, h3⟩ := d.eq_of_point_eq hr' hr (by linarith) hz e
  simp only at h2 h3
  rwa [← h2, ← h3]

theorem openTube_subset_tube : d.openTube ⊆ d.tube :=
  image_mono fun _ hq => ⟨hq.1, hq.2.le⟩

theorem tube_subset : d.tube ⊆ C := by
  rintro _ ⟨q, hq, rfl⟩
  exact d.point_mem hq.1

theorem union_pieces : d.lowerPiece ∪ d.upperPiece = univ := by
  refine eq_univ_of_forall fun x => ?_
  rcases (d.isTameDiagram.union_eq_univ ▸ mem_univ x : x ∈ C ∪ U) with hC | hU
  · by_cases hT : x ∈ d.openTube
    · exact .inr (.inr (d.openTube_subset_tube hT))
    · exact .inl ⟨hC, hT⟩
  · exact .inr (.inl hU)

/-- **The pieces meet in the surface outside the top of the tube and in its wall.** -/
theorem inter_pieces : d.lowerPiece ∩ d.upperPiece = (C ∩ U) \ d.openTube ∪ d.wall := by
  ext x
  constructor
  · rintro ⟨⟨hC, hT⟩, hU | hx⟩
    · exact .inl ⟨⟨hC, hU⟩, hT⟩
    · obtain ⟨q, hq, rfl⟩ := hx
      refine .inr ⟨q, ⟨hq.1, hq.2.antisymm (not_lt.1 fun h => hT ⟨q, ⟨hq.1, h⟩, rfl⟩)⟩, rfl⟩
  · rintro (⟨⟨hC, hU⟩, hT⟩ | ⟨q, hq, rfl⟩)
    · exact ⟨⟨hC, hT⟩, .inl hU⟩
    · have h1 := (tubeRadius_mem (by linarith [d.σ_lt] : d.σ ≤ 1 / 2) hq.1).2
      exact ⟨⟨d.point_mem hq.1, fun h =>
        ((d.mem_openTube_iff hq.1 (hq.2.le.trans (by linarith))).1 h).ne hq.2⟩,
        .inr ⟨q, ⟨hq.1, hq.2.le⟩, rfl⟩⟩

theorem isCompact_tube : IsCompact d.tube := by
  refine IsCompact.image_of_continuousOn ?_
    (d.continuousOn_point.mono fun q hq => ⟨mem_univ _, hq.1⟩)
  refine ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc
    (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
    ?_ fun q hq => ⟨mem_closedBall_zero_iff.2 (hq.2.trans
      ((tubeRadius_mem (by linarith [d.σ_lt] : d.σ ≤ 1 / 2) hq.1).2.trans (by norm_num))), hq.1⟩
  exact (isClosed_Icc.preimage continuous_snd).inter
    (isClosed_le continuous_fst.norm ((continuous_tubeRadius d.σ).comp continuous_snd))

section Hausdorff

variable [T2Space M]

theorem isClosed_upperPiece : IsClosed d.upperPiece :=
  d.isTameDiagram.isClosed.2.union d.isCompact_tube.isClosed

/-- The image of an open set of the product below the top is open. -/
theorem isOpen_image_point {V : Set (ℂ × ℝ)} (hV : IsOpen V) :
    IsOpen ((fun q : ℂ × ℝ => d.point q.1 q.2) ''
      (V ∩ {q | ‖q.1‖ < 1 ∧ 0 ≤ q.2 ∧ q.2 < 1})) := by
  have := d.compactSpace
  set W := V ∩ {q : ℂ × ℝ | ‖q.1‖ < 1 ∧ q.2 < 1}
  have hW : IsOpen W := hV.inter
    ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd continuous_const))
  set K : Set ((ℝ × ℝ) × ℝ) := (closedBall 0 (1 / 2) ×ˢ Icc (0 : ℝ) 1) \
    (fun y : (ℝ × ℝ) × ℝ => (squareMap.symm y.1, y.2)) ⁻¹' W
  have hK : IsCompact (d.prod '' K) := by
    refine IsCompact.image_of_continuousOn (((isCompact_closedBall _ _).prod isCompact_Icc).diff
      (hW.preimage ((squareMap.symm.continuous.comp continuous_fst).prodMk continuous_snd)))
      (d.isCompressionBody.continuousOn.mono fun y hy => ⟨mem_univ _, hy.1.2⟩)
  have hS : IsClosed (⋃ i, range (d.slab i)) := isClosed_iUnion_of_finite fun i => by
    exact (isCompact_range (d.isCompressionBody.slab_isEmbedding i).1.continuous).isClosed
  have hcl : IsClosed (U ∪ (⋃ i, range (d.slab i)) ∪ d.prod '' K) :=
    (d.isTameDiagram.isClosed.2.union hS).union hK.isClosed
  convert hcl.isOpen_compl using 1
  ext x
  constructor
  · rintro ⟨⟨z, r⟩, ⟨hqV, hz, hr0, hr1⟩, rfl⟩ ((hU | hs) | ⟨⟨y, r'⟩, ⟨⟨hy, hr'⟩, hyW⟩, e⟩)
    · exact d.prod_notMem ⟨hr0, hr1⟩ hU
    · obtain ⟨i, w, hw⟩ := mem_iUnion.1 hs
      exact hr1.ne (d.slab_eq_prod ⟨hr0, hr1.le⟩ hw).2
    · obtain ⟨h1, h2⟩ := d.eq_of_prod_eq ⟨hr0, hr1.le⟩ hr' (by rw [norm_squareMap]; linarith)
        (mem_closedBall_zero_iff.1 hy) e.symm
      refine hyW ?_
      simp only at h1 h2
      show (squareMap.symm y, r') ∈ W
      rw [← h1, ← h2, squareMap.symm_apply_apply]
      exact ⟨hqV, hz, hr1⟩
  · intro hx
    simp only [mem_compl_iff, mem_union, not_or] at hx
    obtain ⟨⟨hxU, hxs⟩, hxK⟩ := hx
    have hxC : x ∈ C :=
      (d.isTameDiagram.union_eq_univ ▸ mem_univ x : x ∈ C ∪ U).resolve_right hxU
    obtain ⟨⟨y, r⟩, ⟨-, hr⟩, rfl⟩ := d.isCompressionBody.image_eq.ge
      ⟨hxC, fun h => hxs (iUnion_mono (fun i => image_subset_range _ _) h)⟩
    obtain ⟨y', hy', e⟩ := d.exists_prod_eq hr (x := y)
    have hW' : (squareMap.symm y', r) ∈ W := by
      by_contra h
      exact hxK ⟨(y', r), ⟨⟨mem_closedBall_zero_iff.2 hy', hr⟩, h⟩, e⟩
    refine ⟨(squareMap.symm y', r), ⟨hW'.1, hW'.2.1, hr.1, hW'.2.2⟩, ?_⟩
    show d.prod (squareMap (squareMap.symm y'), r) = _
    rw [squareMap.apply_symm_apply, e]

end Hausdorff

/-- The column over the crossing: above the surface the product, the unit disc going onto the
tube, and below it the collar. -/
def column (q : ℂ × ℝ) : M :=
  if 0 ≤ q.2 then d.point (tubeRadius d.σ (1 - q.2) • q.1) (1 - q.2)
  else d.collar (d.chart.symm (d.σ • q.1), q.2)

theorem column_of_nonneg {q : ℂ × ℝ} (hq : 0 ≤ q.2) :
    d.column q = d.point (tubeRadius d.σ (1 - q.2) • q.1) (1 - q.2) := if_pos hq

theorem column_of_nonpos {q : ℂ × ℝ} (hz : ‖q.1‖ < 4) (hq : q.2 ≤ 0) :
    d.column q = d.collar (d.chart.symm (d.σ • q.1), q.2) := by
  rcases hq.lt_or_eq with h | h
  · exact if_neg (not_le.2 h)
  · rw [d.column_of_nonneg h.ge, h, sub_zero, tubeRadius_one, d.collar_spec.2.2.1, d.point_one]
    rw [norm_smul, Real.norm_of_nonneg d.σ_pos.le]
    nlinarith [d.σ_pos]

theorem continuousOn_column : ContinuousOn d.column (ball 0 2 ×ˢ Icc (-1 : ℝ) 1) := by
  have h1 : ContinuousOn d.column (ball 0 2 ×ˢ Icc (0 : ℝ) 1) := by
    refine ContinuousOn.congr ?_ fun q hq => d.column_of_nonneg hq.2.1
    refine d.continuousOn_point.comp
      (f := fun q : ℂ × ℝ => (tubeRadius d.σ (1 - q.2) • q.1, 1 - q.2))
      ?_ fun q hq => ⟨mem_univ _, ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩⟩
    exact ((((continuous_tubeRadius d.σ).comp (by fun_prop)).smul continuous_fst).prodMk
      (by fun_prop)).continuousOn
  have h2 : ContinuousOn d.column (ball 0 2 ×ˢ Icc (-1 : ℝ) 0) := by
    refine ContinuousOn.congr ?_ fun q hq =>
      d.column_of_nonpos ((mem_ball_zero_iff.1 hq.1).trans (by norm_num)) hq.2.2
    refine d.collar_spec.1.continuous.comp_continuousOn ((ContinuousOn.comp
      d.chart.continuousOn_symm (f := fun q : ℂ × ℝ => d.σ • q.1) (by fun_prop)
        fun q hq => ?_).prodMk
        continuous_snd.continuousOn)
    refine d.chart_target (mem_ball_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_of_nonneg d.σ_pos.le]
    nlinarith [d.σ_pos, mem_ball_zero_iff.1 hq.1]
  intro q hq
  have hi : ∀ s : Set ℝ, IsClosed s → ContinuousOn d.column (ball 0 2 ×ˢ s) →
      ContinuousWithinAt d.column (ball 0 2 ×ˢ s) q := fun s hs h => by
    by_cases hqs : q.2 ∈ s
    · exact h q ⟨hq.1, hqs⟩
    · refine continuousWithinAt_of_notMem_closure fun hc => hqs ?_
      have := closure_prod_eq (s := ball (0 : ℂ) 2) (t := s) ▸ hc
      rw [hs.closure_eq] at this
      exact this.2
  have h := (hi _ isClosed_Icc h1).union (hi _ isClosed_Icc h2)
  rwa [← prod_union, Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one |>.symm.trans
    (union_comm _ _) |>.symm] at h

theorem injOn_column : InjOn d.column (ball 0 2 ×ˢ Icc (-1 : ℝ) 1) := by
  have hT : ∀ {q : ℂ × ℝ}, q ∈ ball (0 : ℂ) 2 ×ˢ Icc (0 : ℝ) 1 →
      ‖tubeRadius d.σ (1 - q.2) • q.1‖ < 1 ∧ 1 - q.2 ∈ Icc (0 : ℝ) 1 := fun {q} hq => by
    have hr : 1 - q.2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
    have hk := tubeRadius_mem (by linarith [d.σ_lt] : d.σ ≤ 1 / 2) hr
    have hk0 : 0 < tubeRadius d.σ (1 - q.2) := d.σ_pos.trans_le hk.1
    refine ⟨?_, hr⟩
    rw [norm_smul, Real.norm_of_nonneg hk0.le]
    nlinarith [mem_ball_zero_iff.1 hq.1, hk.2, norm_nonneg q.1]
  have hsep : ∀ q ∈ ball (0 : ℂ) 2 ×ˢ Icc (-1 : ℝ) 1, d.column q ∈ C ↔ 0 ≤ q.2 := fun q hq => by
    rcases le_or_gt 0 q.2 with h | h
    · exact iff_of_true (d.column_of_nonneg h ▸ d.point_mem (hT ⟨hq.1, h, hq.2.2⟩).2) h
    · rw [d.column_of_nonpos ((mem_ball_zero_iff.1 hq.1).trans (by norm_num)) h.le]
      exact d.collar_spec.2.2.2.2 _
  intro q hq q' hq' e
  have hiff : 0 ≤ q.2 ↔ 0 ≤ q'.2 := by rw [← hsep q hq, e, hsep q' hq']
  rcases le_or_gt 0 q.2 with h | h
  · have h' := hiff.1 h
    rw [d.column_of_nonneg h, d.column_of_nonneg h'] at e
    obtain ⟨h1, h2⟩ := d.eq_of_point_eq (hT ⟨hq.1, h, hq.2.2⟩).2 (hT ⟨hq'.1, h', hq'.2.2⟩).2
      (hT ⟨hq.1, h, hq.2.2⟩).1 (hT ⟨hq'.1, h', hq'.2.2⟩).1.le e
    have hk := tubeRadius_mem (by linarith [d.σ_lt] : d.σ ≤ 1 / 2) (hT ⟨hq.1, h, hq.2.2⟩).2
    rw [← h2] at h1
    exact Prod.ext (smul_right_injective ℂ (d.σ_pos.trans_le hk.1).ne' h1) (by linarith)
  · have h' : q'.2 < 0 := not_le.1 fun h' => h.not_ge (hiff.2 h')
    rw [d.column_of_nonpos ((mem_ball_zero_iff.1 hq.1).trans (by norm_num)) h.le,
      d.column_of_nonpos ((mem_ball_zero_iff.1 hq'.1).trans (by norm_num)) h'.le] at e
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (d.collar_spec.1.injective e)
    have ht : ∀ {u : ℂ × ℝ}, u.1 ∈ ball (0 : ℂ) 2 → d.σ • u.1 ∈ d.chart.target := fun {u} hu => by
      refine d.chart_target (mem_ball_zero_iff.2 ?_)
      rw [norm_smul, Real.norm_of_nonneg d.σ_pos.le]
      nlinarith [d.σ_pos, mem_ball_zero_iff.1 hu]
    exact Prod.ext (smul_right_injective ℂ d.σ_pos.ne' (d.chart.symm.injOn (ht hq.1) (ht hq'.1) h1))
      h2

/-- **The column over the crossing is open.** -/
theorem isOpen_image_column {V : Set (ℂ × ℝ)} (hV : IsOpen V)
    (hVd : V ⊆ ball 0 2 ×ˢ Icc (-1 : ℝ) 1) : IsOpen (d.column '' V) :=
  isOpen_image_manifold (n := 2) (by simp [Module.finrank_prod, Complex.finrank_real_complex]) hV
    (d.continuousOn_column.mono hVd) (d.injOn_column.mono hVd)

end SplittingSetup

end FloerTheory.BorderedUniqueness

end
