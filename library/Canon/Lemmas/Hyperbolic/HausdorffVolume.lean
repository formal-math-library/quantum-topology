import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The hyperbolic volume is a Hausdorff measure

The hyperbolic volume `dx dy dt / t³` of `Hyperbolic.UpperHalfSpace` is the three-dimensional
Hausdorff measure of the hyperbolic distance, in the normalisation `μHE[3]` of Mathlib that gives
the Lebesgue measure on Euclidean three-space. Hence the volume is determined by the distance
alone: every distance-preserving map between two subsets of hyperbolic space preserves it.

The proof compares the hyperbolic distance near a point of height `t₀` with the Euclidean
distance divided by `t₀`: on a small ball the two differ by a factor close to one.

## Main results

* `MeasureTheory.Measure.le_mul_of_locally_le`: an inequality `μ ≤ c ν` between measures on a
  second countable space follows from the same inequality near every point.
* `Hyperbolic.UpperHalfSpace.dist_le_mul_dist_toEuclid`, `dist_toEuclid_le_mul_dist`: comparison
  of the hyperbolic and the Euclidean distance on a hyperbolic ball.
* `Hyperbolic.UpperHalfSpace.volume_eq_euclideanHausdorffMeasure`: the volume is `μHE[3]`.
* `Hyperbolic.UpperHalfSpace.volume_image_of_dist_eq`: a distance-preserving map between two
  subsets preserves the volume.
* `Hyperbolic.hausdorffVolume`: the total Hausdorff measure of a metric space;
  `Hyperbolic.hausdorffVolume_eq_of_locally_isometric`: it is the Hausdorff measure of a
  measurable set that a local isometry maps bijectively onto the space;
  `Hyperbolic.hausdorffVolume_le_of_lipschitz`: it is at most the Hausdorff measure of a set that
  a map not increasing distances maps onto the space;
  `Hyperbolic.UpperHalfSpace.hausdorffVolume_three_subtype`: for a subset of hyperbolic space,
  in dimension three, it is the hyperbolic volume.
-/

open MeasureTheory Measure Metric Set Real
open scoped ENNReal NNReal

noncomputable section

/-- If `μ A ≤ c * ν A` for the measurable subsets `A` of a neighbourhood of every point of a
second countable space, then `μ A ≤ c * ν A` for every measurable set `A`. -/
theorem MeasureTheory.Measure.le_mul_of_locally_le {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ ν : Measure X) (c : ℝ≥0∞)
    (h : ∀ x : X, ∃ N ∈ nhds x, ∀ A, MeasurableSet A → A ⊆ N → μ A ≤ c * ν A)
    {A : Set X} (hA : MeasurableSet A) : μ A ≤ c * ν A := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [Set.eq_empty_of_isEmpty A]
  choose N hN hle using h
  obtain ⟨T, hT, hcover⟩ := TopologicalSpace.countable_cover_nhds (f := fun x => interior (N x))
    (fun x => interior_mem_nhds.mpr (hN x))
  have hTne : T.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne] at hcover
    exact (Set.univ_nonempty (α := X)).ne_empty hcover.symm
  obtain ⟨f, rfl⟩ := hT.exists_eq_range hTne
  set U : ℕ → Set X := fun n => interior (N (f n)) with hU
  have hUm : ∀ n, MeasurableSet (U n) := fun n => isOpen_interior.measurableSet
  have hUcover : ⋃ n, U n = univ := by
    rw [← hcover]
    simp [hU]
  have hD : ∀ n, MeasurableSet (A ∩ disjointed U n) := fun n =>
    hA.inter (MeasurableSet.disjointed hUm n)
  have hdisj : Pairwise (Function.onFun Disjoint fun n => A ∩ disjointed U n) := fun i j hij =>
    ((disjoint_disjointed U) hij).mono inter_subset_right inter_subset_right
  have hAeq : A = ⋃ n, A ∩ disjointed U n := by
    rw [← inter_iUnion, iUnion_disjointed, hUcover, inter_univ]
  calc μ A = μ (⋃ n, A ∩ disjointed U n) := by rw [← hAeq]
    _ = ∑' n, μ (A ∩ disjointed U n) := measure_iUnion hdisj hD
    _ ≤ ∑' n, c * ν (A ∩ disjointed U n) := by
        refine ENNReal.tsum_le_tsum fun n => hle (f n) _ (hD n) ?_
        exact inter_subset_right.trans ((disjointed_subset U n).trans interior_subset)
    _ = c * ∑' n, ν (A ∩ disjointed U n) := ENNReal.tsum_mul_left
    _ = c * ν (⋃ n, A ∩ disjointed U n) := by rw [measure_iUnion hdisj hD]
    _ = c * ν A := by rw [← hAeq]

/-- The total `d`-dimensional Euclidean Hausdorff measure of a metric space, for the Borel
σ-algebra of its distance. -/
def Hyperbolic.hausdorffVolume (d : ℕ) (Y : Type*) [EMetricSpace Y] : ℝ≥0∞ :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  MeasureTheory.Measure.euclideanHausdorffMeasure d (Set.univ : Set Y)

/-- The total Hausdorff measure does not depend on the way in which the Borel σ-algebra is
given. -/
theorem Hyperbolic.hausdorffVolume_eq (d : ℕ) (Y : Type*) [EMetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] : Hyperbolic.hausdorffVolume d Y = (μHE[d] : Measure Y) Set.univ := by
  have h : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  subst h
  rfl

/-- Isometric spaces have the same total Hausdorff measure. -/
theorem Hyperbolic.hausdorffVolume_eq_of_isometryEquiv {Y Z : Type*} [EMetricSpace Y]
    [EMetricSpace Z] (e : Y ≃ᵢ Z) (d : ℕ) :
    Hyperbolic.hausdorffVolume d Y = Hyperbolic.hausdorffVolume d Z := by
  let _ : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  have h := e.isometry.euclideanHausdorffMeasure_image (d := d) (Set.univ : Set Y)
  rw [Set.image_univ, e.surjective.range_eq] at h
  exact h.symm

/-- The `d`-dimensional Hausdorff measure of a subset of Euclidean `d`-space, taken in the subset
with its induced distance, is its Lebesgue measure. -/
theorem Hyperbolic.hausdorffVolume_subtype_euclidean (d : ℕ)
    (s : Set (EuclideanSpace ℝ (Fin d))) : Hyperbolic.hausdorffVolume d ↥s = volume s := by
  rw [Hyperbolic.hausdorffVolume_eq, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume d]
  have h := (isometry_subtype_coe : Isometry (Subtype.val : s → EuclideanSpace ℝ (Fin d)))
    |>.euclideanHausdorffMeasure_image (d := d) Set.univ
  rw [Set.image_univ, Subtype.range_coe] at h
  exact h.symm

/-- If a map `φ : E → X` of metric spaces restricts, near every point, to a distance-preserving
map from a ball onto the ball of the same radius about the image of its centre, then the total
Hausdorff measure of `X` is the Hausdorff measure of any measurable subset of `E` that `φ` maps
bijectively onto `X`. -/
theorem Hyperbolic.hausdorffVolume_eq_of_locally_isometric {E X : Type*} [MetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MetricSpace X] (d : ℕ)
    (φ : E → X)
    (hφ : ∀ p : E, ∃ r > 0, (∀ q ∈ ball p r, ∀ q' ∈ ball p r, dist (φ q) (φ q') = dist q q') ∧
      φ '' ball p r = ball (φ p) r)
    {F : Set E} (hFm : MeasurableSet F) (hinj : Set.InjOn φ F) (hsurj : φ '' F = Set.univ) :
    Hyperbolic.hausdorffVolume d X = (μHE[d] : Measure E) F := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  rw [Hyperbolic.hausdorffVolume_eq]
  rcases isEmpty_or_nonempty E with hE | hE
  · have hX : IsEmpty X := by
      refine ⟨fun x => ?_⟩
      have hx : x ∈ φ '' F := hsurj ▸ Set.mem_univ x
      obtain ⟨p, -, -⟩ := hx
      exact hE.elim p
    simp [Set.eq_empty_of_isEmpty]
  choose r hr hiso himg using hφ
  obtain ⟨T, hT, hcover⟩ := TopologicalSpace.countable_cover_nhds (f := fun p => ball p (r p))
    (fun p => ball_mem_nhds p (hr p))
  have hTne : T.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne] at hcover
    exact (Set.univ_nonempty (α := E)).ne_empty hcover.symm
  obtain ⟨f, rfl⟩ := hT.exists_eq_range hTne
  set U : ℕ → Set E := fun n => ball (f n) (r (f n)) with hU
  have hUm : ∀ n, MeasurableSet (U n) := fun n => isOpen_ball.measurableSet
  have hUcover : ⋃ n, U n = univ := by
    rw [← hcover]
    simp [hU]
  set A : ℕ → Set E := fun n => F ∩ disjointed U n with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n => hFm.inter (MeasurableSet.disjointed hUm n)
  have hAU : ∀ n, A n ⊆ U n := fun n => inter_subset_right.trans (disjointed_subset U n)
  have hAF : ∀ n, A n ⊆ F := fun n => inter_subset_left
  have hdisj : Pairwise (Function.onFun Disjoint A) := fun i j hij =>
    ((disjoint_disjointed U) hij).mono inter_subset_right inter_subset_right
  have hFeq : F = ⋃ n, A n := by
    rw [hA, ← inter_iUnion, iUnion_disjointed, hUcover, inter_univ]
  -- the images of the pieces
  have hdisj' : Pairwise (Function.onFun Disjoint fun n => φ '' A n) := fun i j hij => by
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have := hinj (hAF j hb) (hAF i ha) hab
    subst this
    exact Set.disjoint_left.1 (hdisj hij) ha hb
  have hpiece : ∀ n, MeasurableSet (φ '' A n) ∧ (μHE[d] : Measure X) (φ '' A n) = μHE[d] (A n) := by
    intro n
    set g : U n → X := fun x => φ x with hg
    have hgiso : Isometry g := Isometry.of_dist_eq fun x y => hiso (f n) x x.2 y y.2
    have hrange : Set.range g = ball (φ (f n)) (r (f n)) := by
      rw [← himg (f n)]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, x.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    have hopen : Topology.IsOpenEmbedding g :=
      ⟨hgiso.isEmbedding, by rw [hrange]; exact isOpen_ball⟩
    have himage : φ '' A n = g '' (Subtype.val ⁻¹' A n) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hAU n hx⟩, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    have hval : Subtype.val '' (Subtype.val ⁻¹' A n : Set (U n)) = A n := by
      rw [Subtype.image_preimage_coe]
      exact inter_eq_right.2 (hAU n)
    refine ⟨?_, ?_⟩
    · rw [himage]
      exact hopen.measurableEmbedding.measurableSet_image.2 (measurable_subtype_coe (hAm n))
    · rw [himage, hgiso.euclideanHausdorffMeasure_image]
      have h3 := (isometry_subtype_coe : Isometry (Subtype.val : U n → E))
        |>.euclideanHausdorffMeasure_image (d := d) (Subtype.val ⁻¹' A n)
      rw [hval] at h3
      exact h3.symm
  calc (μHE[d] : Measure X) Set.univ = μHE[d] (⋃ n, φ '' A n) := by
        rw [← Set.image_iUnion, ← hFeq, hsurj]
    _ = ∑' n, (μHE[d] : Measure X) (φ '' A n) := measure_iUnion hdisj' fun n => (hpiece n).1
    _ = ∑' n, (μHE[d] : Measure E) (A n) := by
        congr 1
        funext n
        exact (hpiece n).2
    _ = (μHE[d] : Measure E) (⋃ n, A n) := (measure_iUnion hdisj hAm).symm
    _ = (μHE[d] : Measure E) F := by rw [← hFeq]

/-- A map that does not increase distances and maps a set `F` onto a metric space `X` shows that
the total Hausdorff measure of `X` is at most the Hausdorff measure of `F`. -/
theorem Hyperbolic.hausdorffVolume_le_of_lipschitz {E X : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [MetricSpace X] (d : ℕ) (φ : E → X)
    (hφ : LipschitzWith 1 φ) {F : Set E} (hsurj : φ '' F = Set.univ) :
    Hyperbolic.hausdorffVolume d X ≤ (μHE[d] : Measure E) F := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  rw [Hyperbolic.hausdorffVolume_eq, ← hsurj, Measure.euclideanHausdorffMeasure_def,
    Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, Measure.smul_apply]
  have h := hφ.hausdorffMeasure_image_le (d := (d : ℝ)) (by positivity) F
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h
  gcongr

namespace Hyperbolic.UpperHalfSpace

/-- The coordinates of a point of the upper half-space, as a point of the Euclidean space
`ℂ × ℝ` with the `L²` distance. -/
def toEuclid (p : UpperHalfSpace) : WithLp 2 (ℂ × ℝ) :=
  WithLp.toLp 2 (coords p)

/-- The Euclidean distance of two points of the upper half-space in coordinates. -/
theorem dist_toEuclid (p q : UpperHalfSpace) :
    dist (toEuclid p) (toEuclid q) = √(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) := by
  rw [WithLp.prod_dist_eq_of_L2]
  simp [toEuclid, Complex.dist_eq, Complex.sq_norm, Real.dist_eq, sq_abs]

/-- A point of the upper half-space is determined by its Euclidean coordinates. -/
theorem toEuclid_injective : Function.Injective toEuclid := fun p q h =>
  coords_injective (by simpa [toEuclid] using h)

/-- The heights of the points of the hyperbolic ball of radius `δ` about `p₀` lie between
`t₀ exp (-δ)` and `t₀ exp δ`, where `t₀` is the height of `p₀`. -/
theorem t_mem_of_dist_lt {p₀ p : UpperHalfSpace} {δ : ℝ} (hp : dist p p₀ < δ) :
    p₀.t * exp (-δ) ≤ p.t ∧ p.t ≤ p₀.t * exp δ := by
  have h1 := t_le_mul_exp_dist p p₀
  have h2 := t_le_mul_exp_dist p₀ p
  rw [dist_comm] at h2
  have hp0 := p₀.t_pos
  have hpp := p.t_pos
  constructor
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos δ)]
    exact h2.trans (by gcongr)
  · exact h1.trans (by gcongr)

/-- On the hyperbolic ball of radius `δ` about a point of height `t₀`, the hyperbolic distance
is at most `exp δ / t₀` times the Euclidean distance. -/
theorem dist_le_mul_dist_toEuclid {p₀ p q : UpperHalfSpace} {δ : ℝ} (hp : dist p p₀ < δ)
    (hq : dist q p₀ < δ) : dist p q ≤ exp δ / p₀.t * dist (toEuclid p) (toEuclid q) := by
  have hp0 := p₀.t_pos
  have hpt := (t_mem_of_dist_lt hp).1
  have hqt := (t_mem_of_dist_lt hq).1
  have hlow : 0 < p₀.t * exp (-δ) := by positivity
  have hsq : p₀.t * exp (-δ) ≤ √(p.t * q.t) := by
    rw [Real.le_sqrt' hlow]
    nlinarith
  set E := √(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) with hE
  have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  have hptq : 0 ≤ p.t * q.t := (mul_pos p.t_pos q.t_pos).le
  have hx0 : 0 ≤ E / (2 * √(p.t * q.t)) := by positivity
  rw [dist_toEuclid, dist_eq, ← hE]
  have h1 : arsinh (E / (2 * √(p.t * q.t))) ≤ E / (2 * √(p.t * q.t)) := by
    have := (Real.self_le_sinh_iff (x := arsinh (E / (2 * √(p.t * q.t))))).2
      (Real.arsinh_nonneg_iff.2 hx0)
    rwa [Real.sinh_arsinh] at this
  have hspos : 0 < √(p.t * q.t) := lt_of_lt_of_le hlow hsq
  calc 2 * arsinh (E / (2 * √(p.t * q.t))) ≤ 2 * (E / (2 * √(p.t * q.t))) := by gcongr
    _ = E / √(p.t * q.t) := by field_simp
    _ ≤ E / (p₀.t * exp (-δ)) := by gcongr
    _ = exp δ / p₀.t * E := by
        rw [Real.exp_neg]; field_simp

/-- The hyperbolic sine of `x` is at most `x exp x`. -/
theorem sinh_le_mul_exp (x : ℝ) : sinh x ≤ x * exp x := by
  have h1 : 1 - 2 * x ≤ exp (-(2 * x)) := by
    have := Real.add_one_le_exp (-(2 * x))
    linarith
  have h2 : exp (-x) = exp (-(2 * x)) * exp x := by
    rw [← Real.exp_add]; ring_nf
  rw [Real.sinh_eq, h2]
  nlinarith [exp_pos x]

/-- On the hyperbolic ball of radius `δ` about a point of height `t₀`, the Euclidean distance
is at most `t₀ exp (2 δ)` times the hyperbolic distance. -/
theorem dist_toEuclid_le_mul_dist {p₀ p q : UpperHalfSpace} {δ : ℝ} (hp : dist p p₀ < δ)
    (hq : dist q p₀ < δ) : dist (toEuclid p) (toEuclid q) ≤ p₀.t * exp (2 * δ) * dist p q := by
  have hp0 := p₀.t_pos
  have hpt := (t_mem_of_dist_lt hp).2
  have hqt := (t_mem_of_dist_lt hq).2
  have hδ : 0 < δ := lt_of_le_of_lt dist_nonneg hp
  have hd : dist p q < 2 * δ := by
    calc dist p q ≤ dist p p₀ + dist p₀ q := dist_triangle _ _ _
      _ < 2 * δ := by rw [dist_comm p₀ q]; linarith
  have hsq : √(p.t * q.t) ≤ p₀.t * exp δ := by
    rw [Real.sqrt_le_left (by positivity)]
    have := p.t_pos
    have := q.t_pos
    nlinarith
  have hs := sinh_half_dist p q
  have hpos : 0 < 2 * √(p.t * q.t) := by
    have := Real.sqrt_pos.mpr (mul_pos p.t_pos q.t_pos)
    positivity
  rw [eq_div_iff hpos.ne'] at hs
  rw [dist_toEuclid, ← hs]
  have hd0 : 0 ≤ dist p q / 2 := by positivity
  have h3 : sinh (dist p q / 2) ≤ dist p q / 2 * exp δ :=
    (sinh_le_mul_exp _).trans (by gcongr; linarith)
  have h4 : 0 ≤ sinh (dist p q / 2) := Real.sinh_nonneg_iff.mpr hd0
  calc sinh (dist p q / 2) * (2 * √(p.t * q.t))
      ≤ (dist p q / 2 * exp δ) * (2 * (p₀.t * exp δ)) := by gcongr
    _ = p₀.t * exp (2 * δ) * dist p q := by
        have : exp (2 * δ) = exp δ * exp δ := by rw [← Real.exp_add]; ring_nf
        rw [this]; ring

/-- A left inverse of `toEuclid`: the point of the upper half-space with given Euclidean
coordinates, and the point `(0, 1)` when the last coordinate is not positive. -/
def ofEuclid (x : WithLp 2 (ℂ × ℝ)) : UpperHalfSpace :=
  if h : 0 < x.snd then mk x.fst x.snd h else mk 0 1 one_pos

/-- `ofEuclid` is a left inverse of `toEuclid`. -/
theorem ofEuclid_toEuclid (p : UpperHalfSpace) : ofEuclid (toEuclid p) = p := by
  have h : 0 < (toEuclid p).snd := p.t_pos
  rw [ofEuclid, dif_pos h]
  rfl

/-- The Euclidean space `ℂ × ℝ` has dimension three. -/
theorem finrank_euclid : Module.finrank ℝ (WithLp 2 (ℂ × ℝ)) = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℝ)).finrank_eq]
  simp [Module.finrank_prod, Complex.finrank_real_complex]

/-- The Euclidean Hausdorff measure of the coordinate image of a subset `A` of a hyperbolic ball
about a point of height `t₀` is at most `(t₀ exp (2 δ))³` times the hyperbolic Hausdorff measure
of `A`. -/
theorem euclideanHausdorffMeasure_toEuclid_image_le {p₀ : UpperHalfSpace} {δ : ℝ}
    {A : Set UpperHalfSpace} (hA : A ⊆ ball p₀ δ) :
    μHE[3] (toEuclid '' A) ≤ ENNReal.ofReal ((p₀.t * exp (2 * δ)) ^ 3) * μHE[3] A := by
  have hK : 0 ≤ p₀.t * exp (2 * δ) := by have := p₀.t_pos; positivity
  have hL : LipschitzOnWith (p₀.t * exp (2 * δ)).toNNReal toEuclid A :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.coe_toNNReal _ hK]
      exact dist_toEuclid_le_mul_dist (hA hx) (hA hy)
  have h := hL.hausdorffMeasure_image_le (d := ((3 : ℕ) : ℝ)) (Nat.cast_nonneg 3)
  simp only [euclideanHausdorffMeasure_def, Measure.smul_apply]
  calc _ ≤ addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 3))) μH[((3 : ℕ) : ℝ)] •
        ((((p₀.t * exp (2 * δ)).toNNReal : ℝ≥0∞)) ^ ((3 : ℕ) : ℝ) * μH[((3 : ℕ) : ℝ)] A) := by
        gcongr
    _ = _ := by
        rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow hK, ENNReal.ofReal]
        simp only [ENNReal.smul_def, smul_eq_mul]
        ring

/-- The hyperbolic Hausdorff measure of a subset `A` of a hyperbolic ball about a point of
height `t₀` is at most `(exp δ / t₀)³` times the Euclidean Hausdorff measure of its coordinate
image. -/
theorem euclideanHausdorffMeasure_le_toEuclid_image {p₀ : UpperHalfSpace} {δ : ℝ}
    {A : Set UpperHalfSpace} (hA : A ⊆ ball p₀ δ) :
    μHE[3] A ≤ ENNReal.ofReal ((exp δ / p₀.t) ^ 3) * μHE[3] (toEuclid '' A) := by
  have hK : 0 ≤ exp δ / p₀.t := by have := p₀.t_pos; positivity
  have hL : LipschitzOnWith (exp δ / p₀.t).toNNReal ofEuclid (toEuclid '' A) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨q, hq, rfl⟩ := hy
      rw [Real.coe_toNNReal _ hK, ofEuclid_toEuclid, ofEuclid_toEuclid]
      exact dist_le_mul_dist_toEuclid (hA hp) (hA hq)
  have h := hL.hausdorffMeasure_image_le (d := ((3 : ℕ) : ℝ)) (Nat.cast_nonneg 3)
  have himg : ofEuclid '' (toEuclid '' A) = A := by
    rw [Set.image_image]
    simp [ofEuclid_toEuclid]
  rw [himg] at h
  simp only [euclideanHausdorffMeasure_def, Measure.smul_apply]
  calc _ ≤ addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 3))) μH[((3 : ℕ) : ℝ)] •
        ((((exp δ / p₀.t).toNNReal : ℝ≥0∞)) ^ ((3 : ℕ) : ℝ) *
          μH[((3 : ℕ) : ℝ)] (toEuclid '' A)) := by
        gcongr
    _ = _ := by
        rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow hK, ENNReal.ofReal]
        simp only [ENNReal.smul_def, smul_eq_mul]
        ring

/-- The Euclidean Hausdorff measure of the coordinate image of a measurable set is the Lebesgue
measure of its image in `ℂ × ℝ`. -/
theorem euclideanHausdorffMeasure_toEuclid_image {A : Set UpperHalfSpace} (hA : MeasurableSet A) :
    μHE[3] (toEuclid '' A) = volume (coords '' A) := by
  have h1 : (μHE[3] : Measure (WithLp 2 (ℂ × ℝ))) = volume := by
    rw [← finrank_euclid]
    exact InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have h2 : toEuclid '' A = WithLp.ofLp ⁻¹' (coords '' A) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, hpx⟩
      exact ⟨p, hp, by rw [toEuclid, hpx]⟩
  rw [h1, h2]
  exact (WithLp.volume_preserving_ofLp ℂ ℝ).measure_preimage
    (measurableEmbedding_coords.measurableSet_image.mpr hA).nullMeasurableSet

/-- The hyperbolic volume of a measurable subset `A` of a hyperbolic ball about a point of
height `t₀` is at most `exp (3 δ) / t₀³` times the Lebesgue measure of its image in `ℂ × ℝ`. -/
theorem volume_le_mul_volume_coords {p₀ : UpperHalfSpace} {δ : ℝ}
    {A : Set UpperHalfSpace} (hAm : MeasurableSet A) (hA : A ⊆ ball p₀ δ) :
    volume A ≤ ENNReal.ofReal (exp (3 * δ) / p₀.t ^ 3) * volume (coords '' A) := by
  have hp0 := p₀.t_pos
  rw [volume_eq_lintegral hAm, ← setLIntegral_const]
  refine setLIntegral_mono' (measurableEmbedding_coords.measurableSet_image.mpr hAm) fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := hx
  have h1 := (t_mem_of_dist_lt (mem_ball.mp (hA hp))).1
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [coords_snd]
  have hlow : 0 < p₀.t * exp (-δ) := by positivity
  have h3 : exp (3 * δ) / p₀.t ^ 3 = 1 / (p₀.t * exp (-δ)) ^ 3 := by
    have : exp (3 * δ) = (exp δ) ^ 3 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [this, Real.exp_neg]
    field_simp
  rw [h3]
  gcongr

/-- The hyperbolic volume of a measurable subset `A` of a hyperbolic ball about a point of
height `t₀` is at least `exp (-3 δ) / t₀³` times the Lebesgue measure of its image in `ℂ × ℝ`. -/
theorem mul_volume_coords_le_volume {p₀ : UpperHalfSpace} {δ : ℝ}
    {A : Set UpperHalfSpace} (hAm : MeasurableSet A) (hA : A ⊆ ball p₀ δ) :
    ENNReal.ofReal (exp (-(3 * δ)) / p₀.t ^ 3) * volume (coords '' A) ≤ volume A := by
  have hp0 := p₀.t_pos
  rw [volume_eq_lintegral hAm, ← setLIntegral_const]
  refine setLIntegral_mono' (measurableEmbedding_coords.measurableSet_image.mpr hAm) fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := hx
  have h1 := (t_mem_of_dist_lt (mem_ball.mp (hA hp))).2
  have hpt := p.t_pos
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [coords_snd]
  have h3 : exp (-(3 * δ)) / p₀.t ^ 3 = 1 / (p₀.t * exp δ) ^ 3 := by
    have : exp (3 * δ) = (exp δ) ^ 3 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [Real.exp_neg, this]
    field_simp
  rw [h3]
  gcongr

/-- On the measurable subsets of a hyperbolic ball of radius `δ`, the Hausdorff measure is at
most `exp (6 δ)` times the hyperbolic volume. -/
theorem euclideanHausdorffMeasure_le_mul_volume {p₀ : UpperHalfSpace} {δ : ℝ}
    {A : Set UpperHalfSpace} (hAm : MeasurableSet A) (hA : A ⊆ ball p₀ δ) :
    μHE[3] A ≤ ENNReal.ofReal (exp (6 * δ)) * volume A := by
  have hp0 := p₀.t_pos
  calc μHE[3] A ≤ ENNReal.ofReal ((exp δ / p₀.t) ^ 3) * μHE[3] (toEuclid '' A) :=
        euclideanHausdorffMeasure_le_toEuclid_image hA
    _ = ENNReal.ofReal (exp (6 * δ)) *
          (ENNReal.ofReal (exp (-(3 * δ)) / p₀.t ^ 3) * volume (coords '' A)) := by
        rw [euclideanHausdorffMeasure_toEuclid_image hAm, ← mul_assoc,
          ← ENNReal.ofReal_mul (exp_pos _).le]
        congr 2
        have h6 : exp (6 * δ) = (exp δ) ^ 6 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
        have h3 : exp (3 * δ) = (exp δ) ^ 3 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
        rw [Real.exp_neg, h6, h3]
        field_simp
    _ ≤ ENNReal.ofReal (exp (6 * δ)) * volume A := by
        gcongr
        exact mul_volume_coords_le_volume hAm hA

/-- On the measurable subsets of a hyperbolic ball of radius `δ`, the hyperbolic volume is at
most `exp (9 δ)` times the Hausdorff measure. -/
theorem volume_le_mul_euclideanHausdorffMeasure {p₀ : UpperHalfSpace} {δ : ℝ}
    {A : Set UpperHalfSpace} (hAm : MeasurableSet A) (hA : A ⊆ ball p₀ δ) :
    volume A ≤ ENNReal.ofReal (exp (9 * δ)) * μHE[3] A := by
  have hp0 := p₀.t_pos
  calc volume A ≤ ENNReal.ofReal (exp (3 * δ) / p₀.t ^ 3) * volume (coords '' A) :=
        volume_le_mul_volume_coords hAm hA
    _ = ENNReal.ofReal (exp (3 * δ) / p₀.t ^ 3) * μHE[3] (toEuclid '' A) := by
        rw [euclideanHausdorffMeasure_toEuclid_image hAm]
    _ ≤ ENNReal.ofReal (exp (3 * δ) / p₀.t ^ 3) *
          (ENNReal.ofReal ((p₀.t * exp (2 * δ)) ^ 3) * μHE[3] A) := by
        gcongr
        exact euclideanHausdorffMeasure_toEuclid_image_le hA
    _ = ENNReal.ofReal (exp (9 * δ)) * μHE[3] A := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have h9 : exp (9 * δ) = (exp δ) ^ 9 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
        have h3 : exp (3 * δ) = (exp δ) ^ 3 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
        have h2 : exp (2 * δ) = (exp δ) ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
        rw [h9, h3, h2]
        field_simp

/-- If `a ≤ exp (k δ) b` for every `δ > 0`, then `a ≤ b`. -/
theorem le_of_forall_le_ofReal_exp_mul {a b : ℝ≥0∞} {k : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → a ≤ ENNReal.ofReal (exp (k * δ)) * b) : a ≤ b := by
  have ht : Filter.Tendsto (fun δ : ℝ => ENNReal.ofReal (exp (k * δ)) * b)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ENNReal.ofReal (exp (k * 0)) * b)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl ?_)
    · refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 0
    · simp
  rw [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at ht
  exact ge_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ => h δ hδ)

/-- **The hyperbolic volume is the three-dimensional Hausdorff measure of the hyperbolic
distance**, normalised to be the Lebesgue measure on Euclidean three-space. -/
theorem volume_eq_euclideanHausdorffMeasure :
    (volume : Measure UpperHalfSpace) = μHE[3] := by
  refine Measure.ext fun A hA => le_antisymm ?_ ?_
  · refine le_of_forall_le_ofReal_exp_mul (k := 9) fun δ hδ => ?_
    refine MeasureTheory.Measure.le_mul_of_locally_le _ _ _ (fun x => ?_) hA
    exact ⟨ball x δ, ball_mem_nhds x hδ, fun B hB hBs =>
      volume_le_mul_euclideanHausdorffMeasure hB hBs⟩
  · refine le_of_forall_le_ofReal_exp_mul (k := 6) fun δ hδ => ?_
    refine MeasureTheory.Measure.le_mul_of_locally_le _ _ _ (fun x => ?_) hA
    exact ⟨ball x δ, ball_mem_nhds x hδ, fun B hB hBs =>
      euclideanHausdorffMeasure_le_mul_volume hB hBs⟩

/-- A map that preserves the distances between the points of a subset `A` of hyperbolic 3-space
carries `A` to a set of the same hyperbolic volume. -/
theorem volume_image_of_dist_eq {A : Set UpperHalfSpace} {f : UpperHalfSpace → UpperHalfSpace}
    (hf : ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) = dist x y) : volume (f '' A) = volume A := by
  rw [volume_eq_euclideanHausdorffMeasure]
  have h : Isometry (fun x : A => f x) := Isometry.of_dist_eq fun x y => hf x x.2 y y.2
  have h1 := h.euclideanHausdorffMeasure_image (d := 3) Set.univ
  have h2 : Isometry (Subtype.val : A → UpperHalfSpace) := isometry_subtype_coe
  have h3 := h2.euclideanHausdorffMeasure_image (d := 3) Set.univ
  rw [Set.image_univ, Subtype.range_coe] at h3
  have h4 : (fun x : A => f x) '' Set.univ = f '' A := by
    ext y
    simp
  rw [h4] at h1
  rw [h1, h3]

/-- The three-dimensional Hausdorff measure of a subset of hyperbolic 3-space, taken in the subset
with its induced distance, is its hyperbolic volume. -/
theorem hausdorffVolume_three_subtype (s : Set UpperHalfSpace) :
    Hyperbolic.hausdorffVolume 3 ↥s = volume s := by
  rw [Hyperbolic.hausdorffVolume_eq, volume_eq_euclideanHausdorffMeasure]
  have h := (isometry_subtype_coe : Isometry (Subtype.val : s → UpperHalfSpace))
    |>.euclideanHausdorffMeasure_image (d := 3) Set.univ
  rw [Set.image_univ, Subtype.range_coe] at h
  exact h.symm

/-- The three-dimensional Hausdorff measure of hyperbolic 3-space is its total hyperbolic
volume. -/
theorem hausdorffVolume_three :
    Hyperbolic.hausdorffVolume 3 UpperHalfSpace = volume (Set.univ : Set UpperHalfSpace) := by
  rw [Hyperbolic.hausdorffVolume_eq, volume_eq_euclideanHausdorffMeasure]

/-- A subset of hyperbolic 3-space of positive volume has infinite two-dimensional Hausdorff
measure. -/
theorem hausdorffVolume_two_subtype {s : Set UpperHalfSpace} (hs : volume s ≠ 0) :
    Hyperbolic.hausdorffVolume 2 ↥s = ⊤ := by
  have h3 := hausdorffVolume_three_subtype s
  rw [Hyperbolic.hausdorffVolume_eq] at h3 ⊢
  rcases MeasureTheory.Measure.euclideanHausdorffMeasure_zero_or_top (X := ↥s)
    (show 2 < 3 by norm_num) Set.univ with h | h
  · rw [h3] at h
    exact absurd h hs
  · exact h

end Hyperbolic.UpperHalfSpace
