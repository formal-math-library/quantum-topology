/-
The volume of the column under a tetrahedron with one ideal vertex, as an integral over the plane.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.ColumnFrames

/-!
# The integral over the triangle of a tetrahedron with one ideal vertex

Above the triangle of a `Hyperbolic.OneIdealVertexPicture` the truncated tetrahedron is bounded
below by the highest of the unit hemisphere and the three truncation hemispheres.  The triangle is
the union of a hexagon, where the unit hemisphere is the highest, and three corners, so the
integral of `1 / (2 f²)`, `f` being that height, is a sum of polygon integrals about the four
centres, and their terms combine into `Hyperbolic.oneIdealVertexVolume`.

* `Hyperbolic.columnHeight`: the height of the lower boundary.
* `Hyperbolic.OneIdealVertexPicture.lintegral_column`: the integral.
-/

noncomputable section

open Real ComplexConjugate MeasureTheory Set
open scoped ENNReal

namespace Hyperbolic

/-- The height over `z` of the highest of the unit hemisphere and the hemispheres with centres
`A i` and radii `r i`; a hemisphere not over `z` counts as height `0`. -/
def columnHeight (A : Fin 3 → ℂ) (r : Fin 3 → ℝ) (z : ℂ) : ℝ :=
  max (√(1 - Complex.normSq z)) (max (√(r 0 ^ 2 - Complex.normSq (z - A 0)))
    (max (√(r 1 ^ 2 - Complex.normSq (z - A 1))) (√(r 2 ^ 2 - Complex.normSq (z - A 2)))))

/-- The height is a measurable function. -/
theorem measurable_columnHeight (A : Fin 3 → ℂ) (r : Fin 3 → ℝ) :
    Measurable (columnHeight A r) := by
  have h : ∀ (c : ℝ) (w : ℂ), Measurable fun z : ℂ => √(c - Complex.normSq (z - w)) := fun c w =>
    (Continuous.sqrt (continuous_const.sub
      (Complex.continuous_normSq.comp (continuous_id.sub continuous_const)))).measurable
  refine Measurable.max ?_ ((h _ _).max ((h _ _).max (h _ _)))
  simpa using h 1 0

/-- Each hemisphere lies below the height. -/
theorem sqrt_le_columnHeight (A : Fin 3 → ℂ) (r : Fin 3 → ℝ) (i : Fin 3) (z : ℂ) :
    √(r i ^ 2 - Complex.normSq (z - A i)) ≤ columnHeight A r z := by
  fin_cases i <;> simp [columnHeight]

/-- The height is at most a common bound of the four heights. -/
theorem columnHeight_le {A : Fin 3 → ℂ} {r : Fin 3 → ℝ} {z : ℂ} {x : ℝ}
    (h0 : √(1 - Complex.normSq z) ≤ x) (h : ∀ i, √(r i ^ 2 - Complex.normSq (z - A i)) ≤ x) :
    columnHeight A r z ≤ x :=
  max_le h0 (max_le (h 0) (max_le (h 1) (h 2)))

namespace OneIdealVertexPicture

/-- The two triangles seen from the centre on the piece of the side `i` outside the corners. -/
def sideTerm (a b : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  edgeTerm 1 (cos (b i)) (sin (b i) ^ 2 / footDistance (a (i + 2)) (b i) (b (i + 1))) -
    edgeTerm 1 (cos (b i)) (-(sin (b i) ^ 2 / footDistance (a (i + 1)) (b i) (b (i + 2))))

/-- The two triangles on the piece of the `i`-th radical line in the triangle, seen from a centre
at signed distance `c` from that line, for a disc of radius `ρ`. -/
def radicalTerm (A : Fin 3 → ℂ) (r a b : Fin 3 → ℝ) (ρ c : ℝ) (i : Fin 3) : ℝ :=
  edgeTerm ρ c (cos (b (i + 1)) * r i ^ 2 /
      (√(Complex.normSq (A i)) * footDistance (a i) (b (i + 1)) (b (i + 2)))) -
    edgeTerm ρ c (-(cos (b (i + 2)) * r i ^ 2 /
      (√(Complex.normSq (A i)) * footDistance (a i) (b (i + 2)) (b (i + 1)))))

variable {u A : Fin 3 → ℂ} {r a b : Fin 3 → ℝ} (h : OneIdealVertexPicture u A r a b)
include h

/-- The difference of the powers with respect to a truncation circle and the unit circle. -/
theorem power_eq (i : Fin 3) (z : ℂ) :
    r i ^ 2 - Complex.normSq (z - A i) = 1 - Complex.normSq z + 2 * ((z * conj (A i)).re - 1) := by
  rw [Complex.normSq_sub, h.orthogonal]
  ring

/-- Outside the corners the unit hemisphere is the highest. -/
theorem columnHeight_sq_of_le {z : ℂ} (hz : ∀ k, (z * conj (u k)).re ≤ cos (b k))
    (hg : ∀ k, (z * conj (A k)).re ≤ 1) : columnHeight A r z ^ 2 = 1 - Complex.normSq z := by
  have heq : columnHeight A r z = √(1 - Complex.normSq z) := le_antisymm
    (columnHeight_le le_rfl fun i => sqrt_le_sqrt (by rw [h.power_eq]; linarith [hg i]))
    (le_max_left _ _)
  rw [heq, Real.sq_sqrt (sub_nonneg.2 (h.normSq_le_one hz hg))]

/-- In a corner its truncation hemisphere is the highest. -/
theorem columnHeight_sq_of_ge {z : ℂ} (hz : ∀ k, (z * conj (u k)).re ≤ cos (b k)) {i : Fin 3}
    (hi : 1 ≤ (z * conj (A i)).re) :
    columnHeight A r z ^ 2 = r i ^ 2 - Complex.normSq (z - A i) := by
  have heq : columnHeight A r z = √(r i ^ 2 - Complex.normSq (z - A i)) := by
    refine le_antisymm (columnHeight_le ?_ fun j => ?_) (sqrt_le_columnHeight A r i z)
    · exact sqrt_le_sqrt (by rw [h.power_eq]; linarith)
    · rcases eq_or_ne j i with rfl | hji
      · exact le_rfl
      · refine sqrt_le_sqrt ?_
        rw [h.power_eq, h.power_eq]
        linarith [h.dot_le_one hz hji.symm hi]
  rw [heq, Real.sq_sqrt]
  linarith [h.normSq_sub_le hz hi]

/-- Over the triangle the height is positive off the unit circle. -/
theorem columnHeight_pos {z : ℂ} (hz : ∀ k, (z * conj (u k)).re ≤ cos (b k))
    (hne : Complex.normSq z ≠ 1) : 0 < columnHeight A r z := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact (sqrt_pos.2 (sub_pos.2 hlt)).trans_le (le_max_left _ _)
  · obtain ⟨i, hi⟩ : ∃ i, 1 < (z * conj (A i)).re := by
      by_contra hle
      push Not at hle
      exact (h.normSq_le_one hz hle).not_gt hgt
    refine (sqrt_pos.2 ?_).trans_le (sqrt_le_columnHeight A r i z)
    linarith [h.normSq_sub_le hz hi.le]

/-- Three right triangle terms on the side `i`, radical line and corner, in the form of halves. -/
theorem halfCornerTerm_eq (i : Fin 3) :
    halfCornerTerm (b (i + 1)) √(Complex.normSq (A i)) =
      rightTriangleTerm (π / 2 - arctan (r i))
          (arctan (cos (b (i + 1)) / footDistance (a i) (b (i + 1)) (b (i + 2)))) +
        rightTriangleTerm (arctan (r i))
          (arctan (cos (b (i + 1)) * r i ^ 2 / footDistance (a i) (b (i + 1)) (b (i + 2)))) +
        rightTriangleTerm (b (i + 1)) (arctan (sin (b (i + 1)) ^ 2 /
          (footDistance (a i) (b (i + 1)) (b (i + 2)) * cos (b (i + 1))))) ∧
    halfCornerTerm (b (i + 2)) √(Complex.normSq (A i)) =
      rightTriangleTerm (π / 2 - arctan (r i))
          (arctan (cos (b (i + 2)) / footDistance (a i) (b (i + 2)) (b (i + 1)))) +
        rightTriangleTerm (arctan (r i))
          (arctan (cos (b (i + 2)) * r i ^ 2 / footDistance (a i) (b (i + 2)) (b (i + 1)))) +
        rightTriangleTerm (b (i + 2)) (arctan (sin (b (i + 2)) ^ 2 /
          (footDistance (a i) (b (i + 2)) (b (i + 1)) * cos (b (i + 2))))) := by
  obtain ⟨e1, e2⟩ := h.sqrt_sub_eq i
  have e3 : √(Complex.normSq (A i)) ^ 2 - 1 = r i ^ 2 := by rw [h.sqrt_normSq_sq]; ring
  simp only [halfCornerTerm, sideAngle, e1, e2, e3, sqrt_sq (h.radius_pos i).le, and_self]

/-- The two side angles at a corner make the angle of the triangle. -/
theorem sideAngle_add (i : Fin 3) :
    sideAngle (b (i + 1)) √(Complex.normSq (A i)) +
      sideAngle (b (i + 2)) √(Complex.normSq (A i)) = a i := by
  obtain ⟨hb1, -, hsum⟩ := h.bottom_lt_pi i
  have hR := h.one_lt_sqrt_normSq i
  obtain ⟨e1, e2⟩ := h.sqrt_sub_eq i
  obtain ⟨hcos, hsin⟩ := h.sin_cos_angle i
  have hR2 := h.sqrt_normSq_sq i
  set R := √(Complex.normSq (A i))
  have hpos := CornerAngles.sin_sideAngle_add_pos (h.bottom (i + 1)).1 (h.bottom (i + 2)).1 hsum hR
  obtain ⟨s1, c1⟩ := CornerAngles.sin_cos_sideAngle (b (i + 1)) hR
  obtain ⟨s2, c2⟩ := CornerAngles.sin_cos_sideAngle (b (i + 2)) hR
  rw [e1] at c1
  rw [e2] at c2
  set φ := sideAngle (b (i + 1)) R with hφ
  set φ' := sideAngle (b (i + 2)) R with hφ'
  have hlt : -π < φ + φ' ∧ φ + φ' < π := by
    have h1 := arctan_mem_Ioo (cos (b (i + 1)) / √(R ^ 2 - cos (b (i + 1)) ^ 2))
    have h2 := arctan_mem_Ioo (cos (b (i + 2)) / √(R ^ 2 - cos (b (i + 2)) ^ 2))
    simp only [hφ, hφ', sideAngle]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h0 : 0 ≤ φ + φ' := by
    by_contra hn
    push Not at hn
    linarith [sin_neg_of_neg_of_neg_pi_lt hn hlt.1]
  refine injOn_cos ⟨h0, hlt.2.le⟩ (h.angle i).1 ?_
  rw [cos_add, s1, c1, s2, c2]
  have hR0 : R ≠ 0 := by linarith
  field_simp
  rw [hR2]
  linarith

omit h in
/-- The triangle, the hexagon and the corners are measurable. -/
theorem measurableSet_regions (u A : Fin 3 → ℂ) (b : Fin 3 → ℝ) (i : Fin 3) :
    MeasurableSet {z : ℂ | ∀ k, (z * conj (u k)).re ≤ cos (b k)} ∧
      MeasurableSet {z : ℂ | (∀ k, (z * conj (u k)).re ≤ cos (b k)) ∧ ∀ k, (z * conj (A k)).re ≤
          1} ∧
      MeasurableSet {z : ℂ | (∀ k, (z * conj (u k)).re ≤ cos (b k)) ∧ 1 ≤ (z * conj (A i)).re} := by
  have hmeas : ∀ (w : ℂ) (c : ℝ), MeasurableSet {z : ℂ | (z * conj w).re ≤ c} := fun w c =>
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hmeas' : ∀ (w : ℂ) (c : ℝ), MeasurableSet {z : ℂ | c ≤ (z * conj w).re} := fun w c =>
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hK : MeasurableSet {z : ℂ | ∀ k, (z * conj (u k)).re ≤ cos (b k)} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun k => hmeas _ _
  refine ⟨hK, ?_, hK.inter (hmeas' _ _)⟩
  rw [show {z : ℂ | (∀ k, (z * conj (u k)).re ≤ cos (b k)) ∧ ∀ k, (z * conj (A k)).re ≤ 1} =
    {z : ℂ | ∀ k, (z * conj (u k)).re ≤ cos (b k)} ∩ ⋂ k, {z | (z * conj (A k)).re ≤
        1} by ext; simp]
  exact hK.inter (MeasurableSet.iInter fun k => hmeas _ _)

/-- The radical lines have area zero. -/
theorem ae_dot_ne_one : ∀ᵐ z : ℂ, ∀ i, (z * conj (A i)).re ≠ 1 := by
  set R : Fin 3 → ℝ := fun i => √(Complex.normSq (A i)) with hR_def
  have hR0 : ∀ i, 0 < R i := fun i => zero_lt_one.trans (h.one_lt_sqrt_normSq i)
  have hR2 : ∀ i, R i ^ 2 = 1 + r i ^ 2 := h.sqrt_normSq_sq
  refine ae_all_iff.2 fun i => ?_
  rw [ae_iff]
  simp only [ne_eq, not_not]
  set φ : ℂ →ₗ[ℝ] ℝ := Complex.reLm.comp ((LinearMap.mulRight ℝ (conj (A i))))
  have hz0 : φ ((((1 : ℝ) / R i ^ 2 : ℝ) : ℂ) * A i) = 1 := by
    simp only [φ, LinearMap.comp_apply, LinearMap.mulRight_apply, Complex.reLm_coe, mul_assoc,
      Complex.re_ofReal_mul, h.dot_self, ← hR2]
    field_simp [(hR0 i).ne']
  have hset : {z : ℂ | (z * conj (A i)).re = 1} =
      (fun z => z + -((((1 : ℝ) / R i ^ 2 : ℝ) : ℂ) * A i)) ⁻¹' (LinearMap.ker φ : Set ℂ) := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker]
    rw [map_add, map_neg, hz0, add_neg_eq_zero]
    rfl
  rw [hset, measure_preimage_add_right]
  refine Measure.addHaar_submodule volume _ fun htop => ?_
  rw [LinearMap.ker_eq_top] at htop
  simp [htop] at hz0

/-- The integral over the triangle splits into the hexagon and the three corners. -/
theorem lintegral_split {F : ℂ → ℝ≥0∞} (hFm : Measurable F) :
    ∫⁻ z in {z : ℂ | ∀ k, (z * conj (u k)).re ≤ cos (b k)}, F z =
      (∫⁻ z in {z : ℂ | (∀ k, (z * conj (u k)).re ≤ cos (b k)) ∧ ∀ k, (z * conj (A k)).re ≤ 1},
          F z) +
        ∑ i, ∫⁻ z in {z : ℂ | (∀ k, (z * conj (u k)).re ≤ cos (b k)) ∧ 1 ≤ (z * conj (A i)).re},
            F z := by
  set K : Set ℂ := {z : ℂ | ∀ k, (z * conj (u k)).re ≤ cos (b k)}
  set H : Set ℂ := {z : ℂ | (∀ k, (z * conj (u k)).re ≤ cos (b k)) ∧ ∀ k, (z * conj (A k)).re ≤ 1}
  set C : Fin 3 → Set ℂ := fun i => {z : ℂ | (∀ k, (z * conj (u k)).re ≤ cos (b k)) ∧ 1 ≤
      (z * conj (A i)).re}
  have hKm : MeasurableSet K := (measurableSet_regions u A b 0).1
  have hHm : MeasurableSet H := (measurableSet_regions u A b 0).2.1
  have hCm : ∀ i, MeasurableSet (C i) := fun i => (measurableSet_regions u A b i).2.2
  change _ = _ + ∑ i, ∫⁻ z in C i, F z
  simp only [← lintegral_indicator hKm, ← lintegral_indicator hHm,
    ← lintegral_indicator (hCm _)]
  rw [← lintegral_finsetSum _ fun i _ => hFm.indicator (hCm i),
    ← lintegral_add_left (hFm.indicator hHm)]
  refine lintegral_congr_ae ?_
  filter_upwards [h.ae_dot_ne_one] with z hz
  by_cases hzK : z ∈ K
  swap
  · rw [indicator_of_notMem hzK, indicator_of_notMem fun h' : z ∈ H => hzK h'.1,
      Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h' : z ∈ C i => hzK h'.1) _,
      add_zero]
  by_cases hg : ∀ i, (z * conj (A i)).re ≤ 1
  · rw [indicator_of_mem hzK, indicator_of_mem (show z ∈ H from ⟨hzK, hg⟩),
      Finset.sum_eq_zero fun i _ => indicator_of_notMem
        (fun h' : z ∈ C i => hz i (le_antisymm (hg i) h'.2)) _, add_zero]
  · push Not at hg
    obtain ⟨i, hi⟩ := hg
    rw [indicator_of_mem hzK, indicator_of_notMem fun h' : z ∈ H => (h'.2 i).not_gt hi,
      zero_add, Finset.sum_eq_single i (fun j _ hji => indicator_of_notMem
        (fun h' : z ∈ C j => hz j (le_antisymm (h.dot_le_one hzK hji.symm hi.le) h'.2)) _)
        (by simp), indicator_of_mem (show z ∈ C i from ⟨hzK, hi.le⟩)]

/-- The integral over the hexagon. -/
theorem lintegral_hexagon :
    0 ≤ ∑ i, sideTerm a b i + ∑ i, radicalTerm A r a b 1 (√(Complex.normSq (A i)))⁻¹ i ∧
    ∫⁻ z in {z : ℂ | (∀ k, (z * conj (u k)).re ≤ cos (b k)) ∧ ∀ k, (z * conj (A k)).re ≤ 1},
        ENNReal.ofReal (1 / (2 * columnHeight A r z ^ 2)) =
      ENNReal.ofReal (∑ i, sideTerm a b i +
        ∑ i, radicalTerm A r a b 1 (√(Complex.normSq (A i)))⁻¹ i) := by
  choose m hm1 hm2 hmle hm using h.exists_side_direction
  choose τ hτ1 hτ2 hτle hτ using h.exists_radical_direction
  set R : Fin 3 → ℝ := fun i => √(Complex.normSq (A i)) with hR_def
  have hR0 : ∀ i, 0 < R i := fun i => zero_lt_one.trans (h.one_lt_sqrt_normSq i)
  have hR2 : ∀ i, R i ^ 2 = 1 + r i ^ 2 := h.sqrt_normSq_sq
  have hRne : ∀ i, ((R i : ℝ) : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (hR0 i).ne'
  have hnormR : ∀ i, Complex.normSq (((R i)⁻¹ : ℝ) * A i) = 1 := fun i => by
    rw [map_mul, Complex.normSq_ofReal, h.orthogonal, ← hR2]
    field_simp [(hR0 i).ne']
  have hscale : ∀ (i : Fin 3) (x : ℂ), (x * conj (((R i)⁻¹ : ℝ) * A i)).re =
      (R i)⁻¹ * (x * conj (A i)).re := by
    intro i x
    rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul]
  have hrad : ∀ (i : Fin 3) (x : ℂ),
      (x * conj (((R i)⁻¹ : ℝ) * A i)).re ≤ (R i)⁻¹ ↔ (x * conj (A i)).re ≤ 1 := fun i x => by
    rw [hscale, mul_le_iff_le_one_right (inv_pos.2 (hR0 i))]
  have hpoint : ∀ (i : Fin 3) (t : ℝ),
      (((((R i ^ 2)⁻¹ : ℝ) : ℂ) * A i + t * τ i) * conj (A i)).re = 1 := fun i t => by
    rw [add_mul, Complex.add_re, mul_assoc, mul_assoc, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, hτ2, mul_zero, add_zero, h.dot_self, ← hR2]
    field_simp [(hR0 i).ne']
  have hτ' : ∀ (i : Fin 3) (t : ℝ),
      ((∀ k, (((((R i ^ 2)⁻¹ : ℝ) : ℂ) * A i + t * τ i) * conj (u k)).re ≤ cos (b k)) ↔
        t ∈ Icc (-(cos (b (i + 2)) * r i ^ 2 /
            (R i * footDistance (a i) (b (i + 2)) (b (i + 1)))))
          (cos (b (i + 1)) * r i ^ 2 / (R i * footDistance (a i) (b (i + 1)) (b (i + 2))))) := by
    intro i t
    refine ⟨fun hk => (hτ i t).1 ⟨hk _, hk _⟩, fun ht k => ?_⟩
    obtain ⟨h1, h2⟩ := (hτ i t).2 ht
    exact h.dot_normal_le h1 h2 (hpoint i t).ge k
  obtain ⟨hH0, hH1⟩ := lintegral_polygon_of_normals (r := 1)
    (e := Sum.elim u fun i => ((R i)⁻¹ : ℝ) * A i) (τ := Sum.elim m τ)
    (c := Sum.elim (fun i => cos (b i)) fun i => (R i)⁻¹)
    (lo := Sum.elim (fun i => -(sin (b i) ^ 2 / footDistance (a (i + 1)) (b i) (b (i + 2))))
      fun i => -(cos (b (i + 2)) * r i ^ 2 /
        (R i * footDistance (a i) (b (i + 2)) (b (i + 1)))))
    (hi := Sum.elim (fun i => sin (b i) ^ 2 / footDistance (a (i + 2)) (b i) (b (i + 1)))
      fun i => cos (b (i + 1)) * r i ^ 2 /
        (R i * footDistance (a i) (b (i + 1)) (b (i + 2))))
    one_pos (by rintro (i | i); exacts [h.norm_u i, hnormR i])
    (by rintro (i | i); exacts [hm1 i, hτ1 i])
    (by
      rintro (i | i)
      · exact hm2 i
      · simp only [Sum.elim_inr, hscale, hτ2, mul_zero])
    (fun z hz => by
      rw [one_pow]
      exact h.normSq_le_one (fun k => hz (Sum.inl k)) fun k => (hrad k z).1 (hz (Sum.inr k)))
    (by
      rintro (i | i) -
      · refine ⟨hmle i, fun t => ?_⟩
        rw [Sum.forall]
        simp only [Sum.elim_inl, Sum.elim_inr, hrad]
        exact hm i t
      · refine ⟨hτle i, fun t => ?_⟩
        rw [Sum.forall]
        simp only [Sum.elim_inl, Sum.elim_inr, hrad]
        have e : ((R i)⁻¹ : ℝ) * (((R i)⁻¹ : ℝ) * A i) = (((R i ^ 2)⁻¹ : ℝ) : ℂ) * A i := by
          rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_inv, ← sq]
        rw [e]
        refine ⟨fun hk => (hτ' i t).1 hk.1, fun ht => ?_⟩
        have hK' := (hτ' i t).2 ht
        refine ⟨hK', fun k => ?_⟩
        rcases eq_or_ne i k with rfl | hik
        · exact (hpoint i t).le
        · exact h.dot_le_one hK' hik (hpoint i t).ge)
    (by
      have contra : ∀ k l, cos (b l) • A k = u l → False := by
        intro k l he
        have hne : cos (b l) ≠ 0 := fun e => by
          simpa [← he, e] using h.norm_u l
        rcases eq_or_ne l k with rfl | hlk
        · have hd := h.dot_lt_one (i := l + 1) (j := l) (by simp)
          have h1 : (A (l + 1) * conj (u l)).re = cos (b l) := by
            have := h.corner_right (l + 1); rwa [(fin_three_succ l).2.1] at this
          rw [← he, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_left_comm,
            Complex.re_ofReal_mul, mul_eq_left₀ hne] at h1
          linarith [hd.1]
        · have h1 : (A k * conj (u l)).re = cos (b l) := by
            rcases (by decide : ∀ k l : Fin 3, l ≠ k → l = k + 1 ∨ l = k + 2) k l hlk with rfl | rfl
            exacts [h.corner_left k, h.corner_right k]
          have h2 := h.norm_u l
          rw [← he, Complex.real_smul, map_mul, Complex.normSq_ofReal, h.orthogonal] at h2
          rw [← he, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_left_comm,
            Complex.re_ofReal_mul, h.dot_self, mul_eq_left₀ hne] at h1
          nlinarith [pow_pos (h.radius_pos k) 2, cos_sq_le_one (b l)]
      rintro (k | k) (l | l) hkl hc <;> simp only [Sum.elim_inl, Sum.elim_inr] at hc ⊢
      · have hkl' : k ≠ l := fun e => hkl (congrArg Sum.inl e)
        obtain ⟨j, hj⟩ : ∃ j, (k = j + 1 ∧ l = j + 2) ∨ (k = j + 2 ∧ l = j + 1) :=
          (by decide : ∀ k l : Fin 3, k ≠ l → ∃ j, (k = j + 1 ∧ l = j + 2) ∨
            (k = j + 2 ∧ l = j + 1)) k l hkl'
        by_contra hne
        refine h.cross_ne_zero j ?_
        have hr := congrArg Complex.re hc
        have hi := congrArg Complex.im hc
        simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hr hi
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine (mul_eq_zero.1 (?_ : cos (b (j + 1)) * _ = 0)).resolve_left hne
          unfold planeCross
          linear_combination (u (j + 1)).re * hi - (u (j + 1)).im * hr
        · refine (mul_eq_zero.1 (?_ : cos (b (j + 2)) * _ = 0)).resolve_left hne
          unfold planeCross
          linear_combination (u (j + 2)).im * hr - (u (j + 2)).re * hi
      · refine (contra l k ?_).elim
        rw [Complex.real_smul]
        refine mul_left_cancel₀ (inv_ne_zero (hRne l)) ?_
        rw [← Complex.ofReal_inv, ← hc, mul_left_comm]
      · refine (contra k l ?_).elim
        rw [Complex.real_smul]
        refine mul_left_cancel₀ (inv_ne_zero (hRne k)) ?_
        rw [← Complex.ofReal_inv, hc, mul_left_comm]
      · have hkl' : k ≠ l := fun e => hkl (congrArg Sum.inr e)
        have he : A l = A k := by
          refine mul_left_cancel₀
            (mul_ne_zero (inv_ne_zero (hRne k)) (inv_ne_zero (hRne l))) ?_
          rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, mul_assoc, hc, ← mul_assoc,
            mul_comm ((((R l)⁻¹ : ℝ)) : ℂ)]
        have hd := (h.dot_lt_one hkl').1
        rw [he, h.dot_self] at hd
        nlinarith [pow_pos (h.radius_pos k) 2])
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hH0 hH1
  refine ⟨hH0, Eq.trans ?_ hH1⟩
  have e : {z : ℂ | (∀ k, (z * conj (u k)).re ≤ cos (b k)) ∧ ∀ k, (z * conj (A k)).re ≤ 1} =
      {z | ∀ k : Fin 3 ⊕ Fin 3,
        (z * conj (Sum.elim u (fun i => ((R i)⁻¹ : ℝ) * A i) k)).re ≤
          Sum.elim (fun i => cos (b i)) (fun i => (R i)⁻¹) k} := by
    ext z
    simp only [mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr, hrad]
  rw [← e]
  refine setLIntegral_congr_fun (measurableSet_regions u A b 0).2.1 fun z hz => ?_
  simp only [h.columnHeight_sq_of_le hz.1 hz.2, one_pow]

/-- The integral over a corner. -/
theorem lintegral_corner (i : Fin 3) :
    0 ≤ radicalTerm A r a b (r i) (r i ^ 2 / √(Complex.normSq (A i))) i ∧
    ∫⁻ z in {z : ℂ | (∀ k, (z * conj (u k)).re ≤ cos (b k)) ∧ 1 ≤ (z * conj (A i)).re},
        ENNReal.ofReal (1 / (2 * columnHeight A r z ^ 2)) =
      ENNReal.ofReal (radicalTerm A r a b (r i) (r i ^ 2 / √(Complex.normSq (A i))) i) := by
  choose τ hτ1 hτ2 hτle hτ using h.exists_radical_direction
  set R : Fin 3 → ℝ := fun i => √(Complex.normSq (A i)) with hR_def
  have hR0 : ∀ i, 0 < R i := fun i => zero_lt_one.trans (h.one_lt_sqrt_normSq i)
  have hR2 : ∀ i, R i ^ 2 = 1 + r i ^ 2 := h.sqrt_normSq_sq
  have hnormR : ∀ i, Complex.normSq (((R i)⁻¹ : ℝ) * A i) = 1 := fun i => by
    rw [map_mul, Complex.normSq_ofReal, h.orthogonal, ← hR2]
    field_simp [(hR0 i).ne']
  have hscale : ∀ (i : Fin 3) (x : ℂ), (x * conj (((R i)⁻¹ : ℝ) * A i)).re =
      (R i)⁻¹ * (x * conj (A i)).re := by
    intro i x
    rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul]
  have hpoint : ∀ (i : Fin 3) (t : ℝ),
      (((((R i ^ 2)⁻¹ : ℝ) : ℂ) * A i + t * τ i) * conj (A i)).re = 1 := fun i t => by
    rw [add_mul, Complex.add_re, mul_assoc, mul_assoc, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, hτ2, mul_zero, add_zero, h.dot_self, ← hR2]
    field_simp [(hR0 i).ne']
  have hτ' : ∀ (i : Fin 3) (t : ℝ),
      ((∀ k, (((((R i ^ 2)⁻¹ : ℝ) : ℂ) * A i + t * τ i) * conj (u k)).re ≤ cos (b k)) ↔
        t ∈ Icc (-(cos (b (i + 2)) * r i ^ 2 /
            (R i * footDistance (a i) (b (i + 2)) (b (i + 1)))))
          (cos (b (i + 1)) * r i ^ 2 / (R i * footDistance (a i) (b (i + 1)) (b (i + 2))))) := by
    intro i t
    refine ⟨fun hk => (hτ i t).1 ⟨hk _, hk _⟩, fun ht k => ?_⟩
    obtain ⟨h1, h2⟩ := (hτ i t).2 ht
    exact h.dot_normal_le h1 h2 (hpoint i t).ge k
  set C : Fin 3 → Set ℂ := fun i => {z : ℂ | (∀ k, (z * conj (u k)).re ≤ cos (b k)) ∧ 1 ≤
      (z * conj (A i)).re} with hC
  set F : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (1 / (2 * columnHeight A r z ^ 2)) with hF
  have hCm : ∀ i, MeasurableSet (C i) := fun i => (measurableSet_regions u A b i).2.2
  set e : Fin 3 → ℂ := ![u (i + 1), u (i + 2), -(((R i)⁻¹ : ℝ) * A i)] with he
  set c : Fin 3 → ℝ := ![0, 0, r i ^ 2 / R i] with hc
  have hiff : ∀ w : ℂ, (∀ k, (w * conj (e k)).re ≤ c k) ↔ w + A i ∈ C i := by
    intro w
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, he, hc,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    have a1 : ((w + A i) * conj (u (i + 1))).re = (w * conj (u (i + 1))).re + cos (b (i + 1)) := by
      rw [add_mul, Complex.add_re, h.corner_left]
    have a2 : ((w + A i) * conj (u (i + 2))).re = (w * conj (u (i + 2))).re + cos (b (i + 2)) := by
      rw [add_mul, Complex.add_re, h.corner_right]
    have a3 : (w * conj (-(((R i)⁻¹ : ℝ) * A i))).re ≤ r i ^ 2 / R i ↔ 1 ≤ ((w +
        A i) * conj (A i)).re := by
      rw [map_neg, mul_neg, Complex.neg_re, hscale, add_mul, Complex.add_re, h.dot_self,
        div_eq_inv_mul, ← mul_neg, mul_le_mul_iff_right₀ (inv_pos.2 (hR0 i))]
      constructor <;> intro <;> linarith
    rw [a3]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h.dot_normal_le (by rw [a1]; linarith) (by rw [a2]; linarith) h3, h3⟩
    · rintro ⟨h1, h3⟩
      have k1 := h1 (i + 1)
      have k2 := h1 (i + 2)
      exact ⟨by linarith, by linarith, h3⟩
  obtain ⟨h0, h1⟩ := lintegral_polygon_of_normals (r := r i) (e := e) (c := c)
    (τ := ![Complex.I * u (i + 1), Complex.I * u (i + 2), τ i])
    (lo := ![0, 0, -(cos (b (i + 2)) * r i ^ 2 /
      (R i * footDistance (a i) (b (i + 2)) (b (i + 1))))])
    (hi := ![0, 0, cos (b (i + 1)) * r i ^ 2 /
      (R i * footDistance (a i) (b (i + 1)) (b (i + 2)))])
    (h.radius_pos i)
    (fun k => by
      fin_cases k <;> simp only [he, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.normSq_neg,
        h.norm_u, hnormR])
    (fun k => by fin_cases k <;> simp [h.norm_u, hτ1])
    (fun k => by
      have hI : ∀ v : ℂ, ((Complex.I * v) * conj v).re = 0 := fun v => by
        rw [mul_assoc, Complex.mul_conj, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
      fin_cases k <;> simp only [he, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_neg, mul_neg,
        Complex.neg_re, hI, hscale, hτ2, mul_zero, neg_zero])
    (fun w hw => by
      have hmem := (hiff w).1 hw
      have := h.normSq_sub_le hmem.1 hmem.2
      rw [add_sub_cancel_right] at this
      linarith [hmem.2])
    (fun k hk => by
      fin_cases k
      · simp [hc] at hk
      · simp [hc] at hk
      simp only [Fin.reduceFinMk, he, hc, Matrix.cons_val]
      refine ⟨hτle i, fun t => ?_⟩
      rw [← he, ← hc, hiff]
      have e2 : ((r i ^ 2 / R i : ℝ) : ℂ) * -(((R i)⁻¹ : ℝ) * A i) + t * τ i + A i =
          (((R i ^ 2)⁻¹ : ℝ) : ℂ) * A i + t * τ i := by
        have : (((R i ^ 2)⁻¹ : ℝ) : ℂ) = 1 - ((r i ^ 2 / R i : ℝ) : ℂ) * ((R i)⁻¹ : ℝ) := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
          congr 1
          rw [show r i ^ 2 = R i ^ 2 - 1 by linarith [hR2 i]]
          field_simp [(hR0 i).ne']
          ring
        rw [this]
        ring
      rw [e2]
      exact ⟨fun hmem => (hτ' i t).1 hmem.1, fun ht => ⟨(hτ' i t).2 ht, (hpoint i t).ge⟩⟩)
    (fun k l hkl hcc => by
      by_contra hne
      fin_cases k
      · simp [hc] at hne
      · simp [hc] at hne
      fin_cases l
      · refine hne ?_
        have hu : u (i + 1) ≠ 0 := fun e' => by simpa [e'] using h.norm_u (i + 1)
        simpa [hc, he, hu] using hcc
      · refine hne ?_
        have hu : u (i + 2) ≠ 0 := fun e' => by simpa [e'] using h.norm_u (i + 2)
        simpa [hc, he, hu] using hcc
      · exact hkl rfl)
  simp only [Fin.sum_univ_three, hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    edgeTerm_zero_left, sub_self, zero_add] at h0 h1
  refine ⟨h0, ?_⟩
  change ∫⁻ z in C i, F z = _
  refine Eq.trans ?_ h1
  rw [← lintegral_indicator (hCm i),
    ← lintegral_add_right_eq_self ((C i).indicator F) (A i)]
  have hS : {w : ℂ | ∀ k, (w * conj (e k)).re ≤ c k} = (fun w => w + A i) ⁻¹' C i :=
    Set.ext fun w => hiff w
  have hpre : MeasurableSet ((fun w => w + A i) ⁻¹' C i) :=
    (measurable_id.add_const (A i)) (hCm i)
  rw [hS, ← lintegral_indicator hpre]
  refine lintegral_congr fun w => ?_
  by_cases hw : w + A i ∈ C i
  · rw [indicator_of_mem hw, indicator_of_mem (show w ∈ (fun w => w + A i) ⁻¹' C i from hw)]
    simp only [hF, h.columnHeight_sq_of_ge hw.1 hw.2, add_sub_cancel_right]
  · rw [indicator_of_notMem hw,
      indicator_of_notMem (show w ∉ (fun w => w + A i) ⁻¹' C i from hw)]

/-- The four triangles at a radical line, seen from the centre and from the polar point. -/
theorem radicalTerm_add (i : Fin 3) :
    radicalTerm A r a b 1 (√(Complex.normSq (A i)))⁻¹ i +
        radicalTerm A r a b (r i) (r i ^ 2 / √(Complex.normSq (A i))) i =
      rightTriangleTerm (π / 2 - arctan (r i))
          (arctan (cos (b (i + 1)) / footDistance (a i) (b (i + 1)) (b (i + 2)))) +
        rightTriangleTerm (arctan (r i))
          (arctan (cos (b (i + 1)) * r i ^ 2 / footDistance (a i) (b (i + 1)) (b (i + 2)))) +
      (rightTriangleTerm (π / 2 - arctan (r i))
          (arctan (cos (b (i + 2)) / footDistance (a i) (b (i + 2)) (b (i + 1)))) +
        rightTriangleTerm (arctan (r i))
          (arctan (cos (b (i + 2)) * r i ^ 2 / footDistance (a i) (b (i + 2)) (b (i + 1))))) := by
  set R : Fin 3 → ℝ := fun i => √(Complex.normSq (A i)) with hR_def
  have hR0 : ∀ i, 0 < R i := fun i => zero_lt_one.trans (h.one_lt_sqrt_normSq i)
  have hR2 : ∀ i, R i ^ 2 = 1 + r i ^ 2 := h.sqrt_normSq_sq
  obtain ⟨-, -, hp, hq⟩ := h.corner i
  have hr := h.radius_pos i
  have hsq : √(1 + r i ^ 2) = R i := by rw [← hR2, sqrt_sq (hR0 i).le]
  have hπ := Real.pi_pos
  have hη := arctan_mem_Ioo (r i)
  have hη0 : 0 < arctan (r i) := arctan_pos.2 hr
  have c1 : arccos ((R i)⁻¹ / 1) = arctan (r i) := by
    rw [div_one, ← one_div, ← hsq, ← cos_arctan, arccos_cos hη0.le (by linarith [hη.2])]
  have c2 : arccos (r i ^ 2 / R i / r i) = π / 2 - arctan (r i) := by
    rw [show r i ^ 2 / R i / r i = r i / R i by field_simp, ← hsq, ← sin_arctan,
      ← cos_pi_div_two_sub, arccos_cos (by linarith [hη.2]) (by linarith)]
  have d1 : ∀ x P : ℝ, 0 < P → x * r i ^ 2 / (R i * P) / (R i)⁻¹ = x * r i ^ 2 / P := by
    intro x P hP
    field_simp [(hR0 i).ne']
  have d2 : ∀ x P : ℝ, 0 < P → x * r i ^ 2 / (R i * P) / (r i ^ 2 / R i) = x / P := by
    intro x P hP
    field_simp [(hR0 i).ne']
  have hRi : √(Complex.normSq (A i)) = R i := rfl
  simp only [radicalTerm, hRi, edgeTerm, c1, c2, neg_div, arctan_neg, rightTriangleTerm_neg,
    d1 _ _ hp,
    d1 _ _ hq, d2 _ _ hp, d2 _ _ hq]
  ring

/-- The two triangles on a side, seen from the centre. -/
theorem sideTerm_eq (i : Fin 3) : sideTerm a b i =
      rightTriangleTerm (b i) (arctan (sin (b i) ^ 2 /
          (footDistance (a (i + 2)) (b i) (b (i + 1)) * cos (b i)))) +
        rightTriangleTerm (b i) (arctan (sin (b i) ^ 2 /
          (footDistance (a (i + 1)) (b i) (b (i + 2)) * cos (b i)))) := by
  simp only [sideTerm, edgeTerm, div_one, arccos_cos (h.bottom i).1 (h.bottom i).2, neg_div,
    arctan_neg, rightTriangleTerm_neg, div_div]
  ring

/-- **The integral over the triangle** of `1 / (2 f²)`, `f` the height of the lower boundary,
with the sign of the volume expression. -/
theorem lintegral_column_and_nonneg :
    (∫⁻ z in {z : ℂ | ∀ i, (z * conj (u i)).re ≤ cos (b i)},
        ENNReal.ofReal (1 / (2 * columnHeight A r z ^ 2)) =
      ENNReal.ofReal (oneIdealVertexVolume a b)) ∧ 0 ≤ oneIdealVertexVolume a b := by
  have hFm : Measurable fun z => ENNReal.ofReal (1 / (2 * columnHeight A r z ^ 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div
      (measurable_const.mul ((measurable_columnHeight A r).pow_const 2)))
  obtain ⟨hH0, hH1⟩ := h.lintegral_hexagon
  have hC : ∀ i, _ := fun i => (h.lintegral_corner i).1
  suffices hsum : oneIdealVertexVolume a b = _ from
    ⟨by rw [h.lintegral_split hFm, hH1, Finset.sum_congr rfl fun i _ => (h.lintegral_corner i).2,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ => hC i,
      ← ENNReal.ofReal_add hH0 (Finset.sum_nonneg fun i _ => hC i), ← hsum],
    hsum.symm ▸ add_nonneg hH0 (Finset.sum_nonneg fun i _ => hC i)⟩
  symm
  have hcorner : ∀ i, verticalEdgeTerm (a i) (b (i + 1)) (b (i + 2)) =
      halfCornerTerm (b (i + 1)) √(Complex.normSq (A i)) +
        halfCornerTerm (b (i + 2)) √(Complex.normSq (A i)) := fun i => by
    obtain ⟨-, -, hsum⟩ := h.bottom_lt_pi i
    rw [halfCornerTerm_add (h.bottom _).1 (h.bottom _).1 hsum (h.one_lt_sqrt_normSq i),
      h.sideAngle_add]
  rw [add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => h.radicalTerm_add i,
    Finset.sum_congr rfl fun i _ => h.sideTerm_eq i, oneIdealVertexVolume, Fin.sum_univ_three,
    Fin.sum_univ_three]
  have c0 := hcorner 0
  have c1 := hcorner 1
  have c2 := hcorner 2
  rw [(h.halfCornerTerm_eq 0).1, (h.halfCornerTerm_eq 0).2] at c0
  rw [(h.halfCornerTerm_eq 1).1, (h.halfCornerTerm_eq 1).2] at c1
  rw [(h.halfCornerTerm_eq 2).1, (h.halfCornerTerm_eq 2).2] at c2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at c0 c1 c2 ⊢
  linarith

/-- The integral over the triangle. -/
theorem lintegral_column :
    ∫⁻ z in {z : ℂ | ∀ i, (z * conj (u i)).re ≤ cos (b i)},
        ENNReal.ofReal (1 / (2 * columnHeight A r z ^ 2)) =
      ENNReal.ofReal (oneIdealVertexVolume a b) :=
  h.lintegral_column_and_nonneg.1

/-- The volume expression of a picture is nonnegative. -/
theorem oneIdealVertexVolume_nonneg : 0 ≤ oneIdealVertexVolume a b :=
  h.lintegral_column_and_nonneg.2

end OneIdealVertexPicture

end Hyperbolic
