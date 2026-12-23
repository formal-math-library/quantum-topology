import Canon.Geometry.Hyperbolic.TruncatedTetrahedron
import Canon.Lemmas.Hyperbolic.Borromean.Octahedra
import Canon.Lemmas.Hyperbolic.Borromean.VolumeExact
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry

/-!
# The volume of the regular ideal octahedron

The three coordinate planes of the Klein model cut the regular ideal octahedron
`|k₀| + |k₁| + |k₂| ≤ 1` into eight congruent pieces, one of which is, up to a null set, the part
of hyperbolic space over the triangle `0, 1, i` outside the unit half-ball.  Hence the volume is
`8 Λ(π/4)`.  The hull of the six null matrices that defines
`UpperHalfSpace.regularIdealOctahedron` in the coordinates `(x, y, t)` is the same set.

* `Hyperbolic.Borromean.volume_idealOctahedron`: the volume in the Klein description.
* `UpperHalfSpace.mem_regularIdealOctahedron_iff`: the hull in coordinates.
* `UpperHalfSpace.volRegularIdealOctahedron_eq`: `v₈ = 8 Λ(π/4)`.
-/

noncomputable section

open MeasureTheory Set Real

namespace Hyperbolic

namespace Borromean

open _root_.Hyperbolic.UpperHalfSpace IsBorromeanStructure Picard

/-- The Klein coordinates are continuous. -/
theorem continuous_kleinCoord_apply (j : Fin 3) :
    Continuous fun p : UpperHalfSpace => kleinCoord p j := by
  have hz : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_coords
  have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_coords
  have hD : ∀ p : UpperHalfSpace, Complex.normSq p.z + p.t ^ 2 + 1 ≠ 0 := fun p =>
    (by linarith [normSq_add_sq_pos p] : (0 : ℝ) < _).ne'
  have hn : Continuous fun p : UpperHalfSpace => Complex.normSq p.z :=
    Complex.continuous_normSq.comp hz
  fin_cases j
  · exact (continuous_const.mul (Complex.continuous_re.comp hz)).div
      ((hn.add (ht.pow 2)).add continuous_const) hD
  · exact (continuous_const.mul (Complex.continuous_im.comp hz)).div
      ((hn.add (ht.pow 2)).add continuous_const) hD
  · exact ((hn.add (ht.pow 2)).sub continuous_const).div
      ((hn.add (ht.pow 2)).add continuous_const) hD

/-- The plane where a Klein coordinate vanishes has volume zero. -/
theorem volume_setOf_kleinCoord_eq_zero (j : Fin 3) :
    volume {p : UpperHalfSpace | kleinCoord p j = 0} = 0 := by
  have hD : ∀ p : UpperHalfSpace, Complex.normSq p.z + p.t ^ 2 + 1 ≠ 0 := fun p =>
    (by linarith [normSq_add_sq_pos p] : (0 : ℝ) < _).ne'
  fin_cases j
  · refine measure_mono_null (fun p hp => ?_) (volume_setOf_z_mem_eq_zero (volume_setOf_re_eq 0))
    have hp' : 2 * p.z.re / (Complex.normSq p.z + p.t ^ 2 + 1) = 0 := hp
    rw [div_eq_zero_iff] at hp'
    show p.z.re = 0
    exact (mul_eq_zero.1 (hp'.resolve_right (hD p))).resolve_left two_ne_zero
  · refine measure_mono_null (fun p hp => ?_) (volume_setOf_z_mem_eq_zero (volume_setOf_im_eq 0))
    have hp' : 2 * p.z.im / (Complex.normSq p.z + p.t ^ 2 + 1) = 0 := hp
    rw [div_eq_zero_iff] at hp'
    show p.z.im = 0
    exact (mul_eq_zero.1 (hp'.resolve_right (hD p))).resolve_left two_ne_zero
  · refine measure_mono_null (fun p hp => ?_)
      (volume_setOf_t_eq (f := fun w => √(1 - Complex.normSq w))
        ((measurable_const.sub Complex.continuous_normSq.measurable).sqrt))
    have hp' : (Complex.normSq p.z + p.t ^ 2 - 1) / (Complex.normSq p.z + p.t ^ 2 + 1) = 0 := hp
    rw [div_eq_zero_iff] at hp'
    show p.t = √(1 - Complex.normSq p.z)
    rw [show 1 - Complex.normSq p.z = p.t ^ 2 by linarith [hp'.resolve_right (hD p)],
      Real.sqrt_sq p.t_pos.le]

/-- Halving a set that is symmetric in a coordinate plane of the Klein model. -/
theorem volume_eq_two_mul_inter {S : Set UpperHalfSpace} (hS : MeasurableSet S) (j : Fin 3)
    (hsym : ∀ p, signFlip (Function.update 1 j (-1)) p ∈ S ↔ p ∈ S) :
    volume S = 2 * volume (S ∩ {p | 0 ≤ kleinCoord p j}) := by
  set g := signFlip (Function.update 1 j (-1)) with hg
  set H := {p : UpperHalfSpace | 0 ≤ kleinCoord p j} with hH
  have hHm : MeasurableSet H :=
    measurableSet_le measurable_const (continuous_kleinCoord_apply j).measurable
  have hk : ∀ p, kleinCoord (g p) j = -kleinCoord p j := fun p => by
    rw [hg, kleinCoord_signFlip]
    simp
  have hpre : g ⁻¹' (S ∩ H) = S ∩ {p | kleinCoord p j ≤ 0} := by
    ext p
    simp only [mem_preimage, mem_inter_iff, hH, mem_ofPred_eq, hk, hsym p, neg_nonneg]
  have h1 : volume (S ∩ {p | kleinCoord p j ≤ 0}) = volume (S ∩ H) := by
    rw [← hpre]
    exact (measurePreserving_isometryEquiv g).measure_preimage (hS.inter hHm).nullMeasurableSet
  have h2 : volume (S \ H) = volume (S ∩ {p | kleinCoord p j ≤ 0}) := by
    refine measure_eq_measure_of_null_sdiff (fun p hp => ⟨hp.1, ?_⟩) ?_
    · have h : ¬ 0 ≤ kleinCoord p j := hp.2
      show kleinCoord p j ≤ 0
      linarith
    refine measure_mono_null (fun p hp => ?_) (volume_setOf_kleinCoord_eq_zero j)
    exact le_antisymm hp.1.2 (not_lt.1 fun h => hp.2 ⟨hp.1.1, fun h' : 0 ≤ kleinCoord p j =>
      absurd h' (not_le.2 h)⟩)
  rw [← measure_inter_add_sdiff S hHm, h2, h1, two_mul]

/-- The regular ideal octahedron of the Klein model has volume `8 Λ(π/4)`. -/
theorem volume_idealOctahedron :
    volume idealOctahedron = ENNReal.ofReal (8 * lobachevsky (π / 4)) := by
  have hL : 0 ≤ lobachevsky (π / 4) := by linarith [lobachevsky_pi_div_four_bounds.1]
  have hm : MeasurableSet idealOctahedron :=
    measurableSet_le (Finset.measurable_sum _ fun j _ =>
      (continuous_kleinCoord_apply j).abs.measurable) measurable_const
  have hH : ∀ j : Fin 3, MeasurableSet {p : UpperHalfSpace | 0 ≤ kleinCoord p j} := fun j =>
    measurableSet_le measurable_const (continuous_kleinCoord_apply j).measurable
  have hO : ∀ j p, signFlip (Function.update 1 j (-1)) p ∈ idealOctahedron ↔
      p ∈ idealOctahedron := fun j p => by
    simp only [idealOctahedron, mem_ofPred_eq, kleinCoord_signFlip, abs_mul]
    have : ∀ i, |((Function.update (1 : Fin 3 → ℤˣ) j (-1) i : ℤ) : ℝ)| = 1 := fun i => by
      rcases eq_or_ne i j with rfl | h <;> simp [*]
    simp only [this, one_mul]
  rw [volume_eq_two_mul_inter hm 0 (hO 0),
    volume_eq_two_mul_inter (hm.inter (hH 0)) 1 fun p =>
      and_congr (hO 1 p) (by simp [kleinCoord_signFlip]),
    volume_eq_two_mul_inter ((hm.inter (hH 0)).inter (hH 1)) 2 fun p =>
      and_congr (and_congr (hO 2 p) (by simp [kleinCoord_signFlip]))
        (by simp [kleinCoord_signFlip])]
  have e : volume (idealOctahedron ∩ {p | 0 ≤ kleinCoord p 0} ∩ {p | 0 ≤ kleinCoord p 1} ∩
      {p | 0 ≤ kleinCoord p 2}) = volume lowerPart := by
    have hset : idealOctahedron ∩ {p : UpperHalfSpace | 0 ≤ kleinCoord p 0} ∩
        {p | 0 ≤ kleinCoord p 1} ∩ {p | 0 ≤ kleinCoord p 2} =
        {p | 0 ≤ p.z.re ∧ 0 ≤ p.z.im ∧ 1 ≤ Complex.normSq p.z + p.t ^ 2 ∧
          p.z.re + p.z.im ≤ 1} := by
      ext p
      have hD : 0 < Complex.normSq p.z + p.t ^ 2 + 1 := by linarith [normSq_add_sq_pos p]
      simp only [mem_inter_iff, idealOctahedron, mem_ofPred_eq, Fin.sum_univ_three,
        kleinCoord_zero, kleinCoord_one, kleinCoord_two, abs_div, abs_of_pos hD,
        ← add_div, div_le_one hD, le_div_iff₀ hD, zero_mul]
      constructor
      · rintro ⟨⟨⟨h, h0⟩, h1⟩, h2⟩
        rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg h2] at h
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h0, h1, h2, h3⟩
        refine ⟨⟨⟨?_, by linarith⟩, by linarith⟩, by linarith⟩
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
        linarith
    rw [hset]
    refine (measure_eq_measure_of_null_sdiff ?_ ?_).symm
    · rintro p ⟨⟨h1, h2, h3⟩, h4⟩
      rw [Real.sqrt_le_left p.t_pos.le] at h4
      exact ⟨h1, h2, by linarith, h3.le⟩
    · refine measure_mono_null (fun p hp => ?_)
        (volume_setOf_z_mem_eq_zero volume_setOf_re_add_im_eq_one)
      obtain ⟨⟨h1, h2, h3, h4⟩, hn⟩ := hp
      by_contra hne
      refine hn ⟨⟨h1, h2, lt_of_le_of_ne h4 hne⟩, ?_⟩
      rw [Real.sqrt_le_left p.t_pos.le]
      linarith
  rw [e, volume_lowerPart, ← mul_assoc, ← mul_assoc,
    show (2 : ENNReal) * 2 * 2 = ENNReal.ofReal 8 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]

end Borromean

end Hyperbolic

namespace UpperHalfSpace

/-- The inclusion of the upper half-space in `ℝ³` is a measurable embedding. -/
theorem measurableEmbedding_halfSpace_coe :
    MeasurableEmbedding (UpperHalfSpace.coe (n := 2)) := by
  have hrange : Set.range (UpperHalfSpace.coe (n := 2)) =
      {v : EuclideanSpace ℝ (Fin 3) | 0 < v 2} := by
    ext v
    exact ⟨fun ⟨p, hp⟩ => hp ▸ p.last_pos, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | 0 < v 2} :=
    isOpen_lt continuous_const (by fun_prop)
  refine ⟨fun p q h => UpperHalfSpace.ext h, Measurable.of_comap_le le_rfl, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [Set.image_preimage_eq_inter_range, hrange]
  exact ht.inter hopen.measurableSet

/-- The point with the same coordinates in the model over `ℝ³`. -/
def ofCoords (p : Hyperbolic.UpperHalfSpace) : UpperHalfSpace :=
  ⟨!₂[p.z.re, p.z.im, p.t], p.t_pos⟩

/-- The volume of a measurable set is the volume of the set with the same coordinates in the
model over `ℂ × ℝ`. -/
theorem hyperbolicMeasure_eq_volume_preimage {S : Set UpperHalfSpace} (hS : MeasurableSet S) :
    hyperbolicMeasure S = volume (ofCoords ⁻¹' S) := by
  let e₁ : (ℂ × ℝ) ≃ᵐ (Fin 2 → ℝ) × ℝ :=
    Complex.measurableEquivPi.prodCongr (MeasurableEquiv.refl ℝ)
  let e₂ : (Fin 2 → ℝ) × ℝ ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.prodComm
  let e₃ : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 2).symm
  let ψ := ((e₁.trans e₂).trans e₃).trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have hψ : MeasurePreserving ψ volume volume :=
    (((Complex.volume_preserving_equiv_pi.prod (MeasurePreserving.id volume)).trans
      Measure.measurePreserving_swap).trans
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) 2).symm).trans
      (PiLp.volume_preserving_toLp (Fin 3))
  have hψe : ∀ z t, ψ (z, t) = !₂[z.re, z.im, t] := fun z t => by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [ψ, e₁, e₂, e₃, Complex.measurableEquivPi,
      MeasurableEquiv.piFinSuccAbove] <;> rfl
  have he := measurableEmbedding_halfSpace_coe
  have hsurj : ∀ q : UpperHalfSpace, ∃ p, ofCoords p = q := fun q =>
    ⟨Hyperbolic.UpperHalfSpace.mk ⟨q.1 0, q.1 1⟩ (q.1 2) q.last_pos, UpperHalfSpace.ext
      (PiLp.ext fun i => by fin_cases i <;> rfl)⟩
  have himage : UpperHalfSpace.coe '' S = ψ '' (Hyperbolic.UpperHalfSpace.coords ''
      (ofCoords ⁻¹' S)) := by
    ext v
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, rfl⟩ := hsurj q
      exact ⟨_, ⟨p, hq, rfl⟩, hψe p.z p.t⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨ofCoords p, hp, (hψe p.z p.t).symm⟩
  rw [hyperbolicMeasure, withDensity_apply _ hS]
  nth_rw 1 [← Set.preimage_image_eq S he.injective]
  rw [← he.comap_restrict]
  rw [show (fun p : UpperHalfSpace => ENNReal.ofReal (volumeDensity p)) =
      fun p : UpperHalfSpace => (fun v : EuclideanSpace ℝ (Fin 3) =>
        ENNReal.ofReal ((v 2 ^ 3)⁻¹)) p.coe from rfl,
    ← he.lintegral_map (f := fun v : EuclideanSpace ℝ (Fin 3) => ENNReal.ofReal ((v 2 ^ 3)⁻¹)),
    he.map_comap, Measure.restrict_restrict he.measurableSet_range,
    Set.inter_eq_self_of_subset_right (Set.image_subset_range _ _), himage,
    ← hψ.setLIntegral_comp_emb ψ.measurableEmbedding,
    Hyperbolic.UpperHalfSpace.volume_eq_withDensity, withDensity_apply']
  refine lintegral_congr_ae ?_
  refine Filter.Eventually.of_forall fun ⟨z, t⟩ => ?_
  simp only [hψe, one_div]
  rfl

/-- The regular ideal octahedron in coordinates: `|x| + |y| ≤ min (x² + y² + t²) 1`. -/
theorem mem_regularIdealOctahedron_iff (p : UpperHalfSpace) :
    p ∈ regularIdealOctahedron ↔ |p.1 0| + |p.1 1| ≤ p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 ∧
      |p.1 0| + |p.1 1| ≤ 1 := by
  have ht := p.height_pos
  constructor
  · rintro ⟨c, hc, hp⟩
    simp only [hermitianMatrix, regularIdealOctahedronVertex, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, idealPointMatrix] at hp
    have e00 := congrArg Complex.re (congrFun (congrFun hp 0) 0)
    have e01r := congrArg Complex.re (congrFun (congrFun hp 0) 1)
    have e01i := congrArg Complex.im (congrFun (congrFun hp 0) 1)
    have e11 := congrArg Complex.re (congrFun (congrFun hp 1) 1)
    simp [pow_two] at e00 e01r e01i e11
    rw [div_eq_iff ht.ne'] at e00 e01r e01i
    rw [inv_eq_one_div, div_eq_iff ht.ne'] at e11
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    have h3 := hc 3
    have h4 := hc 4
    have h5 := hc 5
    have hx : |p.1 0| ≤ (c 2 + c 3) * p.1 2 := by
      rw [abs_le]; constructor <;> nlinarith
    have hy : |p.1 1| ≤ (c 4 + c 5) * p.1 2 := by
      rw [abs_le]; constructor <;> nlinarith
    constructor <;> nlinarith [mul_nonneg h0 ht.le, mul_nonneg h1 ht.le]
  · rintro ⟨hA, hB⟩
    set x := p.1 0
    set y := p.1 1
    set t := p.1 2
    refine ⟨![(x ^ 2 + y ^ 2 + t ^ 2 - |x| - |y|) / t, (1 - |x| - |y|) / t, (|x| + x) / 2 / t,
      (|x| - x) / 2 / t, (|y| + y) / 2 / t, (|y| - y) / 2 / t], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp <;> apply div_nonneg <;> try linarith
      all_goals linarith [le_abs_self x, neg_abs_le x, le_abs_self y, neg_abs_le y]
    · simp only [hermitianMatrix, regularIdealOctahedronVertex, Fin.sum_univ_succ,
        Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, idealPointMatrix]
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [pow_two, show p.1 0 = x from rfl, show p.1 1 = y from rfl,
          show p.1 2 = t from rfl] <;> field_simp <;> ring

/-- The volume of the regular ideal octahedron is `8 Λ(π/4)`. -/
theorem volRegularIdealOctahedron_eq :
    volRegularIdealOctahedron = 8 * Hyperbolic.lobachevsky (π / 4) := by
  have hS : MeasurableSet regularIdealOctahedron := by
    have h : regularIdealOctahedron = UpperHalfSpace.coe ⁻¹' {v : EuclideanSpace ℝ (Fin 3) |
        |v 0| + |v 1| ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ∧ |v 0| + |v 1| ≤ 1} :=
      Set.ext mem_regularIdealOctahedron_iff
    rw [h]
    exact measurableEmbedding_halfSpace_coe.measurable
      ((isClosed_le
        (f := fun v : EuclideanSpace ℝ (Fin 3) => |v 0| + |v 1|)
        (g := fun v : EuclideanSpace ℝ (Fin 3) => v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
        (by fun_prop) (by fun_prop)).inter
        (isClosed_le (f := fun v : EuclideanSpace ℝ (Fin 3) => |v 0| + |v 1|)
          (g := fun _ => (1 : ℝ)) (by fun_prop) continuous_const)).measurableSet
  have hpre : ofCoords ⁻¹' regularIdealOctahedron =
      Hyperbolic.IsBorromeanStructure.idealOctahedron := by
    ext p
    have hD : 0 < Complex.normSq p.z + p.t ^ 2 + 1 := by
      linarith [Hyperbolic.normSq_add_sq_pos p]
    rw [Set.mem_preimage, mem_regularIdealOctahedron_iff]
    show |p.z.re| + |p.z.im| ≤ p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 ∧ |p.z.re| + |p.z.im| ≤ 1 ↔ _
    simp only [Hyperbolic.IsBorromeanStructure.idealOctahedron, Set.mem_ofPred_eq,
      Fin.sum_univ_three, Hyperbolic.kleinCoord_zero,
      Hyperbolic.kleinCoord_one, Hyperbolic.kleinCoord_two,
      abs_div, abs_of_pos hD, ← add_div, div_le_one hD, abs_mul,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    rw [show Complex.normSq p.z = p.z.re ^ 2 + p.z.im ^ 2 by
      rw [Complex.normSq_apply]; ring]
    rcases abs_cases (p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 - 1) with ⟨e, hs⟩ | ⟨e, hs⟩ <;>
      rw [e] <;> constructor <;> intro h <;> (try constructor) <;>
      linarith [h, hs]
  rw [volRegularIdealOctahedron, hyperbolicMeasure_eq_volume_preimage hS, hpre,
    Hyperbolic.Borromean.volume_idealOctahedron, ENNReal.toReal_ofReal]
  linarith [Hyperbolic.lobachevsky_pi_div_four_bounds.1]

end UpperHalfSpace
