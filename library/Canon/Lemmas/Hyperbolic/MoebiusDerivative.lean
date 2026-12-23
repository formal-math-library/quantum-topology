/-
The differentials of the isometries of hyperbolic 3-space in the coordinates of the half-space.
-/
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Lemmas.Hyperbolic.IsometrySmoothCoords
import Canon.Lemmas.Hyperbolic.LiftedHolonomy
import Canon.Lemmas.Hyperbolic.OrientationCharacter
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Differentials of hyperbolic isometries

An isometry `f` of hyperbolic 3-space is read on the half-space of `ℂ × ℝ` as the map
`Hyperbolic.coordinateMap f`, differentiable at every point of positive height.

* `Hyperbolic.fderiv_coordinateMap_mul`: the chain rule.
* `Hyperbolic.inner_fderiv_coordinateMap`: the differential preserves the hyperbolic metric.
* `Hyperbolic.continuous_fderiv_moebius`: the differential of the Möbius transformation of a
  matrix depends continuously on the matrix and the point.
* `Hyperbolic.eq_or_eq_neg_of_fderiv_moebius_eq`: a matrix is determined up to sign by the image
  of one point and the differential there.
* `Hyperbolic.toPointMatrix`: a continuous choice of a matrix carrying `(0, 1)` to a point.
* `Hyperbolic.mem_range_moebius_iff_det_fderiv_pos`: the Möbius transformations are the
  isometries whose differential has positive determinant.
-/

open Filter Topology Matrix ComplexConjugate
open scoped Manifold MatrixGroups

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- The Poincaré extension as a function of the entries of a matrix and of the coordinates. -/
def entryFormula (x : (Fin 2 → Fin 2 → ℂ) × (ℂ × ℝ)) : ℂ × ℝ :=
  (((x.1 0 0 * x.2.1 + x.1 0 1) * conj (x.1 1 0 * x.2.1 + x.1 1 1) +
      x.1 0 0 * conj (x.1 1 0) * (x.2.2 : ℂ) ^ 2) /
      ((Complex.normSq (x.1 1 0 * x.2.1 + x.1 1 1) +
        Complex.normSq (x.1 1 0) * x.2.2 ^ 2 : ℝ) : ℂ),
    x.2.2 / (Complex.normSq (x.1 1 0 * x.2.1 + x.1 1 1) + Complex.normSq (x.1 1 0) * x.2.2 ^ 2))

/-- The formula is continuously differentiable at the matrices of determinant one and the points
of positive height. -/
theorem contDiffAt_entryFormula (g : SL(2, ℂ)) {y : ℂ × ℝ} (hy : 0 < y.2) :
    ContDiffAt ℝ 1 entryFormula ((fun i j => g i j), y) := by
  have hN : Complex.normSq (g 1 0 * y.1 + g 1 1) + Complex.normSq (g 1 0) * y.2 ^ 2 ≠ 0 :=
    (HalfSpaceAux.den_pos (HalfSpaceAux.det_entries g) y.1 hy).ne'
  have he : ∀ i j, ContDiffAt ℝ 1
      (fun x : (Fin 2 → Fin 2 → ℂ) × (ℂ × ℝ) => x.1 i j) ((fun i j => g i j), y) := fun i j =>
    (contDiff_apply_apply ℝ ℂ i j).contDiffAt.comp _ contDiffAt_fst
  have hc : ∀ {f : (Fin 2 → Fin 2 → ℂ) × (ℂ × ℝ) → ℂ},
      ContDiffAt ℝ 1 f ((fun i j => g i j), y) →
        ContDiffAt ℝ 1 (fun x => conj (f x)) ((fun i j => g i j), y) :=
    fun hf => Complex.conjCLE.contDiff.contDiffAt.comp _ hf
  have hn : ∀ {f : (Fin 2 → Fin 2 → ℂ) × (ℂ × ℝ) → ℂ},
      ContDiffAt ℝ 1 f ((fun i j => g i j), y) →
        ContDiffAt ℝ 1 (fun x => Complex.normSq (f x)) ((fun i j => g i j), y) := by
    intro f hf
    simp only [Complex.normSq_apply]
    have hre := Complex.reCLM.contDiff.contDiffAt.comp _ hf
    have him := Complex.imCLM.contDiff.contDiffAt.comp _ hf
    exact (hre.mul hre).add (him.mul him)
  have hz : ContDiffAt ℝ 1 (fun x : (Fin 2 → Fin 2 → ℂ) × (ℂ × ℝ) => x.2.1)
      ((fun i j => g i j), y) := contDiffAt_fst.comp _ contDiffAt_snd
  have ht : ContDiffAt ℝ 1 (fun x : (Fin 2 → Fin 2 → ℂ) × (ℂ × ℝ) => x.2.2)
      ((fun i j => g i j), y) := contDiffAt_snd.comp _ contDiffAt_snd
  have hden := (hn (((he 1 0).mul hz).add (he 1 1))).add ((hn (he 1 0)).mul (ht.pow 2))
  refine ContDiffAt.prodMk ?_ (ht.div hden hN)
  refine ((((he 0 0).mul hz).add (he 0 1)).mul (hc (((he 1 0).mul hz).add (he 1 1))) |>.add
    (((he 0 0).mul (hc (he 1 0))).mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ ht).pow 2))
    ).mul ?_
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hden).inv (Complex.ofReal_ne_zero.2 hN)

/-- Near a point of positive height the map of a matrix in coordinates is given by the
formula. -/
theorem coordinateMap_moebius_eventuallyEq (g : SL(2, ℂ)) {y : ℂ × ℝ} (hy : 0 < y.2) :
    coordinateMap (moebius g) =ᶠ[𝓝 y] fun y' => entryFormula ((fun i j => g i j), y') := by
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hy] with y' hy'
  exact dif_pos hy'

/-- The differential of the Möbius transformation of a matrix is the partial differential of the
formula. -/
theorem fderiv_moebius_eq (g : SL(2, ℂ)) (z : UpperHalfSpace) :
    fderiv ℝ (coordinateMap (moebius g)) (coords z) =
      (fderiv ℝ entryFormula ((fun i j => g i j), coords z)).comp
        (ContinuousLinearMap.inr ℝ (Fin 2 → Fin 2 → ℂ) (ℂ × ℝ)) := by
  rw [(coordinateMap_moebius_eventuallyEq g (y := coords z) z.t_pos).fderiv_eq]
  have h := ((contDiffAt_entryFormula g (y := coords z) z.t_pos).differentiableAt
    one_ne_zero).hasFDerivAt
  exact (h.comp (coords z) (hasFDerivAt_prodMk_right (fun i j => g i j) (coords z))).fderiv

/-- The differential of the Möbius transformation of a matrix depends continuously on the matrix
and the point. -/
theorem continuous_fderiv_moebius :
    Continuous fun x : SL(2, ℂ) × UpperHalfSpace =>
      fderiv ℝ (coordinateMap (moebius x.1)) (coords x.2) := by
  simp only [fderiv_moebius_eq]
  refine Continuous.clm_comp ?_ continuous_const
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h := (contDiffAt_entryFormula x.1 (y := coords x.2) x.2.t_pos).continuousAt_fderiv
    one_ne_zero
  exact h.comp (x := x) (f := fun x : SL(2, ℂ) × UpperHalfSpace =>
    ((fun i j => x.1 i j), coords x.2)) ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_coords.comp continuous_snd)).continuousAt

/-- The image of a vector under the differential at a fixed point depends continuously on the
matrix and the vector. -/
theorem continuous_fderiv_moebius_apply (z : UpperHalfSpace) :
    Continuous fun x : SL(2, ℂ) × (ℂ × ℝ) =>
      fderiv ℝ (coordinateMap (moebius x.1)) (coords z) x.2 := by
  have h1 : Continuous fun x : SL(2, ℂ) × (ℂ × ℝ) => (x.1, z) :=
    continuous_fst.prodMk continuous_const
  have h2 := Continuous.comp (g := fun x : SL(2, ℂ) × UpperHalfSpace =>
      fderiv ℝ (coordinateMap (moebius x.1)) (coords x.2)) continuous_fderiv_moebius h1
  exact h2.clm_apply continuous_snd

/-- An isometry is differentiable in coordinates. -/
theorem differentiableAt_coordinateMap (f : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (z : UpperHalfSpace) : DifferentiableAt ℝ (coordinateMap f) (coords z) := by
  obtain ⟨G, hG, hfG⟩ := exists_contDiffAt_isometry f
  refine ((hG (coords z) z.t_pos).differentiableAt (by norm_num)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
    (show (0 : ℝ) < (coords z).2 from z.t_pos)] with y hy
  rw [coordinateMap, dif_pos hy]
  exact hfG _

/-- The chain rule for isometries in coordinates. -/
theorem fderiv_coordinateMap_mul (f g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (z : UpperHalfSpace) :
    fderiv ℝ (coordinateMap (f * g : UpperHalfSpace ≃ᵢ UpperHalfSpace)) (coords z) =
      (fderiv ℝ (coordinateMap f) (coords (g z))).comp
        (fderiv ℝ (coordinateMap g) (coords z)) := by
  have h : coordinateMap (f * g : UpperHalfSpace ≃ᵢ UpperHalfSpace) =ᶠ[𝓝 (coords z)]
      coordinateMap f ∘ coordinateMap g := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (show (0 : ℝ) < (coords z).2 from z.t_pos)] with y hy
    have hg' : coordinateMap g y = coords (g (UpperHalfSpace.mk y.1 y.2 hy)) := dif_pos hy
    rw [Function.comp_apply, hg', coordinateMap_coords, coordinateMap, dif_pos hy]
    rfl
  rw [h.fderiv_eq, fderiv_comp (coords z) ?_ (differentiableAt_coordinateMap g z),
    coordinateMap_coords]
  rw [coordinateMap_coords]
  exact differentiableAt_coordinateMap f (g z)

/-- The differential of the identity. -/
theorem fderiv_coordinateMap_one (z : UpperHalfSpace) :
    fderiv ℝ (coordinateMap (1 : UpperHalfSpace ≃ᵢ UpperHalfSpace)) (coords z) =
      ContinuousLinearMap.id ℝ (ℂ × ℝ) := by
  have h : coordinateMap (1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) =ᶠ[𝓝 (coords z)] id :=
    Eventually.of_forall fun y => by
      unfold coordinateMap
      split_ifs <;> rfl
  rw [h.fderiv_eq, fderiv_id]

/-- The differential of an isometry preserves lengths of the hyperbolic metric. -/
theorem normSq_fderiv_coordinateMap (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (z : UpperHalfSpace)
    (v : ℂ × ℝ) :
    (Complex.normSq (fderiv ℝ (coordinateMap f) (coords z) v).1 +
        (fderiv ℝ (coordinateMap f) (coords z) v).2 ^ 2) * z.t ^ 2 =
      (Complex.normSq v.1 + v.2 ^ 2) * (f z).t ^ 2 := by
  set G : ℝ → ℂ × ℝ := fun s => coordinateMap f (coords z + s • v)
  have hG : HasDerivAt G (fderiv ℝ (coordinateMap f) (coords z) v) 0 :=
    (differentiableAt_coordinateMap f z).hasFDerivAt.hasLineDerivAt v
  have hG0 : G 0 = coords (f z) := by simp [G, coordinateMap_coords]
  have hpos : ∀ᶠ s : ℝ in 𝓝[≠] 0, 0 < (coords z + s • v).2 :=
    nhdsWithin_le_nhds ((continuous_snd.comp (continuous_const.add
      (continuous_id.smul continuous_const))).continuousAt.eventually
        (lt_mem_nhds (show (0 : ℝ) < (coords z + (0 : ℝ) • v).2 by simpa using z.t_pos)))
  have hev : ∀ᶠ s : ℝ in 𝓝[≠] 0,
      (Complex.normSq (slope G 0 s).1 + (slope G 0 s).2 ^ 2) * ((z.t + s * v.2) * z.t) =
        (Complex.normSq v.1 + v.2 ^ 2) * ((G s).2 * (f z).t) := by
    filter_upwards [hpos, self_mem_nhdsWithin] with s hs hne
    have hs0 : s ≠ 0 := hne
    let w := UpperHalfSpace.mk (coords z + s • v).1 (coords z + s • v).2 hs
    have hGs : G s = coords (f w) := dif_pos hs
    have hd := congrArg Real.cosh (f.dist_eq w z)
    rw [cosh_dist, cosh_dist] at hd
    have hwz : w.z = z.z + (s : ℂ) * v.1 := by simp [w, UpperHalfSpace.mk_z]
    have hwt : w.t = z.t + s * v.2 := by simp [w, UpperHalfSpace.mk_t]
    have h1 := (f w).t_pos
    have h2 := (f z).t_pos
    have h3 := w.t_pos
    have h4 := z.t_pos
    rw [slope_def_module, sub_zero, hG0, hGs]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, coords_fst, coords_snd,
      smul_eq_mul, Complex.real_smul, map_mul, Complex.normSq_ofReal]
    rw [← hwt]
    have hz' : w.z - z.z = (s : ℂ) * v.1 := by rw [hwz]; ring
    have ht' : w.t - z.t = s * v.2 := by rw [hwt]; ring
    rw [hz', ht', Complex.normSq_mul, Complex.normSq_ofReal] at hd
    field_simp at hd ⊢
    linear_combination hd
  have hsl : Tendsto (slope G 0) (𝓝[≠] 0) (𝓝 (fderiv ℝ (coordinateMap f) (coords z) v)) :=
    hasDerivAt_iff_tendsto_slope.1 hG
  have hl := (((Complex.continuous_normSq.comp continuous_fst).add
    (continuous_snd.pow 2)).tendsto _).comp hsl |>.mul
      ((((continuous_const (y := z.t)).add (continuous_id.mul (continuous_const (y := v.2)))).mul
        (continuous_const (y := z.t))).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds)
  have hr := (((continuous_snd.tendsto _).comp hG.continuousAt.tendsto).mul
    (tendsto_const_nhds (x := (f z).t))).const_mul (Complex.normSq v.1 + v.2 ^ 2) |>.mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have := tendsto_nhds_unique (hl.congr' (hev.mono fun s hs => by simpa using hs)) hr
  rw [hG0] at this
  simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, id_eq, zero_mul,
    add_zero, coords_snd] at this
  linear_combination this

/-- The differential of an isometry preserves the hyperbolic metric. -/
theorem inner_fderiv_coordinateMap (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (z : UpperHalfSpace)
    (v w : ℂ × ℝ) :
    (((fderiv ℝ (coordinateMap f) (coords z) v).1 *
          conj (fderiv ℝ (coordinateMap f) (coords z) w).1).re +
        (fderiv ℝ (coordinateMap f) (coords z) v).2 *
          (fderiv ℝ (coordinateMap f) (coords z) w).2) * z.t ^ 2 =
      ((v.1 * conj w.1).re + v.2 * w.2) * (f z).t ^ 2 := by
  have hv := normSq_fderiv_coordinateMap f z v
  have hw := normSq_fderiv_coordinateMap f z w
  have hvw := normSq_fderiv_coordinateMap f z (v + w)
  simp only [map_add, Prod.fst_add, Prod.snd_add, Complex.normSq_add] at hvw
  linear_combination (hvw - hv - hw) / 2

/-- A matrix that fixes the base point and whose differential there is the identity is `1` or
`-1`. -/
theorem eq_one_or_eq_neg_one_of_fderiv_eq_id (A : SL(2, ℂ)) (h : moebius A basePoint = basePoint)
    (hD : ∀ v, fderiv ℝ (coordinateMap (moebius A)) (coords basePoint) v = v) :
    A = 1 ∨ A = -1 := by
  set a := A 0 0 with ha
  set b := A 0 1 with hb
  set c := A 1 0 with hc
  set d := A 1 1 with hd
  have hdet : a * d - b * c = 1 := by
    have := A.det_coe
    rwa [Matrix.det_fin_two] at this
  have hden : denom A basePoint = Complex.normSq d + Complex.normSq c := by
    simp [denom, basePoint_z, basePoint_t, hc, hd]
  have ht : Complex.normSq d + Complex.normSq c = 1 := by
    have h1 : (A • basePoint).t = basePoint.t := congrArg UpperHalfSpace.t h
    rw [smul_t, hden, basePoint_t, one_div, inv_eq_one] at h1
    exact h1
  have hz : b * conj d + a * conj c = 0 := by
    have h1 : (A • basePoint).z = basePoint.z := congrArg UpperHalfSpace.z h
    rw [smul_z, hden, ht] at h1
    simpa [basePoint_z, basePoint_t, ha, hb, hc, hd] using h1
  have hline : ∀ v : ℂ × ℝ,
      HasDerivAt (fun s : ℝ => entryFormula ((fun i j => A i j), coords basePoint + s • v)) v
        0 := fun v => by
    have h1 : HasDerivAt (fun s : ℝ => coordinateMap (moebius A) (coords basePoint + s • v))
        (fderiv ℝ (coordinateMap (moebius A)) (coords basePoint) v) 0 :=
      (differentiableAt_coordinateMap (moebius A) basePoint).hasFDerivAt.hasLineDerivAt v
    rw [hD v] at h1
    refine h1.congr_of_eventuallyEq ?_
    have ht0 : Tendsto (fun s : ℝ => coords basePoint + s • v) (𝓝 0) (𝓝 (coords basePoint)) := by
      have h2 : Continuous fun s : ℝ => coords basePoint + s • v :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using h2.tendsto 0
    exact ((coordinateMap_moebius_eventuallyEq A (y := coords basePoint)
      basePoint.t_pos).comp_tendsto ht0).symm
  have hc0 : c = 0 := by
    have h1 := hline (0, 1)
    have h2 : HasDerivAt (fun s : ℝ => (entryFormula ((fun i j => A i j),
        coords basePoint + s • ((0, 1) : ℂ × ℝ))).2) 1 0 := by
      simpa [Function.comp_def] using
        ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1)
    have h3 : HasDerivAt
        (fun s : ℝ => (1 + s) / (Complex.normSq d + Complex.normSq c * (1 + s) ^ 2))
        (1 - 2 * Complex.normSq c) 0 := by
      have hn : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
      have hm : HasDerivAt (fun s : ℝ => Complex.normSq d + Complex.normSq c * (1 + s) ^ 2)
          (2 * Complex.normSq c) 0 := by
        refine (((hn.pow 2).const_mul (Complex.normSq c)).const_add (Complex.normSq d)).congr_deriv
          ?_
        simp [mul_comm]
      refine (hn.div hm (by simp [ht])).congr_deriv ?_
      simp [ht]
    have h4 : (fun s : ℝ => (entryFormula ((fun i j => A i j),
        coords basePoint + s • ((0, 1) : ℂ × ℝ))).2) =
        fun s : ℝ => (1 + s) / (Complex.normSq d + Complex.normSq c * (1 + s) ^ 2) := by
      funext s
      simp [entryFormula, basePoint_z, basePoint_t, hc, hd]
    rw [h4] at h2
    have h5 := h2.unique h3
    exact Complex.normSq_eq_zero.1 (by linarith)
  have hd0 : Complex.normSq d = 1 := by simpa [hc0] using ht
  have hdne : d ≠ 0 := fun h0 => by simp [h0] at hd0
  have hb0 : b = 0 := by
    simpa [hc0, hdne] using hz
  have had : a * d = 1 := by simpa [hc0] using hdet
  have hconj : conj d = a := by
    have h1 : d * conj d = 1 := by rw [Complex.mul_conj, hd0]; simp
    linear_combination a * h1 - conj d * had
  have ha2 : a ^ 2 = 1 := by
    have h1 := hline (1, 0)
    have h2 : HasDerivAt (fun s : ℝ => (entryFormula ((fun i j => A i j),
        coords basePoint + s • ((1, 0) : ℂ × ℝ))).1) 1 0 := by
      simpa [Function.comp_def] using
        ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1)
    have h3 : HasDerivAt (fun s : ℝ => (s : ℂ) * a ^ 2) (a ^ 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (a ^ 2)
    have h4 : (fun s : ℝ => (entryFormula ((fun i j => A i j),
        coords basePoint + s • ((1, 0) : ℂ × ℝ))).1) = fun s : ℝ => (s : ℂ) * a ^ 2 := by
      funext s
      simp [entryFormula, basePoint_z, basePoint_t, ← ha, ← hb, ← hc, ← hd, hc0, hb0, hd0, hconj]
      ring
    rw [h4] at h2
    exact h3.unique h2
  rcases eq_or_eq_neg_of_sq_eq_sq a 1 (by rw [ha2, one_pow]) with h1 | h1
  · refine Or.inl (Subtype.ext (Matrix.ext fun i j => ?_))
    have hd1 : d = 1 := by simpa [h1] using had
    fin_cases i <;> fin_cases j <;> simp [← ha, ← hb, ← hc, ← hd, h1, hb0, hc0, hd1]
  · refine Or.inr (Subtype.ext (Matrix.ext fun i j => ?_))
    have hd1 : d = -1 := by rw [h1] at had; linear_combination -had
    fin_cases i <;> fin_cases j <;> simp [← ha, ← hb, ← hc, ← hd, h1, hb0, hc0, hd1]

/-- The upper triangular matrix whose Möbius transformation carries the base point `(0, 1)` to
the point `(z, t)`. -/
def toPointMatrix (z : UpperHalfSpace) : SL(2, ℂ) :=
  ⟨!![((Real.sqrt z.t : ℝ) : ℂ), z.z / (Real.sqrt z.t : ℝ);
    0, ((Real.sqrt z.t : ℝ) : ℂ)⁻¹], by
      rw [det_fin_two_of, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2
        (Real.sqrt_pos.2 z.t_pos).ne')]
      simp⟩

/-- The matrix of a point carries the base point to it. -/
theorem moebius_toPointMatrix (z : UpperHalfSpace) : moebius (toPointMatrix z) basePoint = z := by
  have hs : ((Real.sqrt z.t : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 z.t_pos).ne'
  show toPointMatrix z • basePoint = z
  refine UpperHalfSpace.ext ?_ ?_
  · rw [smul_z]
    simp [toPointMatrix, denom, basePoint_z, basePoint_t, Real.mul_self_sqrt z.t_pos.le]
    field_simp
    rw [← Complex.ofReal_pow, Real.sq_sqrt z.t_pos.le]
  · rw [smul_t]
    simp [toPointMatrix, denom, basePoint_z, basePoint_t, Real.mul_self_sqrt z.t_pos.le]

/-- The matrix of a point depends continuously on the point. -/
theorem continuous_toPointMatrix : Continuous toPointMatrix := by
  have hs : Continuous fun z : UpperHalfSpace => ((Real.sqrt z.t : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_snd.comp continuous_coords))
  have hne : ∀ z : UpperHalfSpace, ((Real.sqrt z.t : ℝ) : ℂ) ≠ 0 := fun z =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 z.t_pos).ne'
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j
  · exact hs
  · exact (continuous_fst.comp continuous_coords).div hs hne
  · exact continuous_const
  · exact hs.inv₀ hne

/-- A matrix of `SL(2, ℂ)` is determined up to sign by the image of one point and the
differential there. -/
theorem eq_or_eq_neg_of_fderiv_moebius_eq {A B : SL(2, ℂ)} {z : UpperHalfSpace}
    (h : moebius A z = moebius B z)
    (hD : fderiv ℝ (coordinateMap (moebius A)) (coords z) =
      fderiv ℝ (coordinateMap (moebius B)) (coords z)) : A = B ∨ A = -B := by
  obtain ⟨T, hT⟩ : ∃ T, moebius T basePoint = z := ⟨_, moebius_toPointMatrix z⟩
  have hz : moebius ((B * T)⁻¹ * (A * T)) basePoint = basePoint := by
    rw [map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, hT, h, ← hT,
      ← IsometryEquiv.mul_apply (moebius B), ← map_mul, ← IsometryEquiv.mul_apply, ← map_mul,
      inv_mul_cancel, map_one]
    rfl
  have hD' : ∀ v, fderiv ℝ (coordinateMap (moebius ((B * T)⁻¹ * (A * T)))) (coords basePoint) v =
      v := by
    intro v
    have h1 : fderiv ℝ (coordinateMap (moebius (A * T))) (coords basePoint) =
        fderiv ℝ (coordinateMap (moebius (B * T))) (coords basePoint) := by
      rw [map_mul, map_mul, fderiv_coordinateMap_mul, fderiv_coordinateMap_mul, hT, hD]
    have h3 : moebius (A * T) basePoint = moebius (B * T) basePoint := by
      rw [map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, hT, h]
    rw [map_mul moebius ((B * T)⁻¹) (A * T), fderiv_coordinateMap_mul, h3, h1,
      ← fderiv_coordinateMap_mul, ← map_mul, inv_mul_cancel, map_one, fderiv_coordinateMap_one]
    rfl
  rcases eq_one_or_eq_neg_one_of_fderiv_eq_id _ hz hD' with h1 | h1
  · exact Or.inl (mul_right_cancel (inv_mul_eq_one.1 h1).symm)
  · refine Or.inr (mul_right_cancel (b := T) ?_)
    rw [inv_mul_eq_iff_eq_mul.1 h1, mul_neg, mul_one, neg_mul]

/-- The differential of an isometry has nonzero determinant. -/
theorem det_fderiv_coordinateMap_ne_zero (f : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (z : UpperHalfSpace) : (fderiv ℝ (coordinateMap f) (coords z)).det ≠ 0 := by
  have h := fderiv_coordinateMap_mul f⁻¹ f z
  rw [inv_mul_cancel, fderiv_coordinateMap_one] at h
  have h2 : (fderiv ℝ (coordinateMap (f⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace))
      (coords (f z))).det * (fderiv ℝ (coordinateMap f) (coords z)).det = 1 := by
    have := congrArg ContinuousLinearMap.det h.symm
    simpa [ContinuousLinearMap.det, LinearMap.det_comp] using this
  exact fun h0 => by simp [h0] at h2

/-- The differential of a Möbius transformation has positive determinant. -/
theorem det_fderiv_moebius_pos (A : SL(2, ℂ)) (z : UpperHalfSpace) :
    0 < (fderiv ℝ (coordinateMap (moebius A)) (coords z)).det := by
  obtain ⟨a, ha, ha0, ha1⟩ := exists_path_to_one A
  have hc : Continuous fun s : ℝ =>
      (fderiv ℝ (coordinateMap (moebius (a s))) (coords z)).det :=
    ContinuousLinearMap.continuous_det.comp
      (continuous_fderiv_moebius.comp (f := fun s : ℝ => (a s, z)) (ha.prodMk continuous_const))
  by_contra hn
  have h1 : (fderiv ℝ (coordinateMap (moebius (a 1))) (coords z)).det = 1 := by
    rw [ha1, map_one, fderiv_coordinateMap_one, ContinuousLinearMap.det]
    simp
  have hA := (det_fderiv_coordinateMap_ne_zero (moebius A) z)
  obtain ⟨s, hs⟩ := intermediate_value_univ (0 : ℝ) 1 hc
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by rw [ha0]; exact le_of_not_gt hn, by rw [h1]; norm_num⟩)
  exact det_fderiv_coordinateMap_ne_zero (moebius (a s)) z hs

/-- An isometry is the Möbius transformation of a matrix exactly when its differential has
positive determinant. -/
theorem mem_range_moebius_iff_det_fderiv_pos (f : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (z : UpperHalfSpace) :
    (∃ A : SL(2, ℂ), moebius A = f) ↔ 0 < (fderiv ℝ (coordinateMap f) (coords z)).det := by
  refine ⟨fun ⟨A, hA⟩ => hA ▸ det_fderiv_moebius_pos A z, fun h => ?_⟩
  obtain ⟨A, hA | hA⟩ := exists_moebius_eq_or_eq_mul_reflection f
  · exact ⟨A, hA.symm⟩
  exfalso
  rw [hA, fderiv_coordinateMap_mul, ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h
  have hR : ((fderiv ℝ (coordinateMap reflection) (coords z)) : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ).det = -1 := by
    let L : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).prodMap (ContinuousLinearMap.id ℝ ℝ)
    have h1 : coordinateMap reflection =ᶠ[𝓝 (coords z)] L := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (show (0 : ℝ) < (coords z).2 from z.t_pos)] with y hy
      rw [coordinateMap, dif_pos hy]
      exact Prod.ext (reflection_apply_z _) (reflection_apply_t _)
    rw [h1.fderiv_eq, L.fderiv]
    show (LinearMap.prodMap (Complex.conjAe.toLinearMap) (LinearMap.id (R := ℝ) (M := ℝ))).det = -1
    rw [LinearMap.det_prodMap, LinearMap.det_id, Complex.det_conjAe, mul_one]
  rw [hR] at h
  have := det_fderiv_moebius_pos A (reflection z)
  rw [ContinuousLinearMap.det] at this
  linarith

/-- A Möbius transformation read in coordinates is a local diffeomorphism at the points of
positive height. -/
theorem isLocalDiffeomorphAt_coordinateMap (B : SL(2, ℂ)) {y : ℂ × ℝ} (hy : 0 < y.2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) 1 (coordinateMap (moebius B)) y := by
  have hU : IsOpen {y : ℂ × ℝ | 0 < y.2} := isOpen_lt continuous_const continuous_snd
  have hpos : ∀ (A : SL(2, ℂ)) (y : ℂ × ℝ), 0 < y.2 → 0 < (coordinateMap (moebius A) y).2 :=
    fun A y hy => by
      rw [coordinateMap, dif_pos hy]
      exact (moebius A _).t_pos
  have hinv : ∀ (A : SL(2, ℂ)) (y : ℂ × ℝ), 0 < y.2 →
      coordinateMap (moebius A⁻¹) (coordinateMap (moebius A) y) = y := fun A y hy => by
    have h : coordinateMap (moebius A) y =
        coords (moebius A (UpperHalfSpace.mk y.1 y.2 hy)) := dif_pos hy
    rw [h, coordinateMap_coords, map_inv]
    exact congrArg coords (IsometryEquiv.symm_apply_apply (moebius A) _)
  have hsmooth : ∀ A : SL(2, ℂ),
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) 1 (coordinateMap (moebius A)) {y | 0 < y.2} :=
    fun A y hy => by
      refine (ContMDiffAt.congr_of_eventuallyEq ?_
        (coordinateMap_moebius_eventuallyEq A hy)).contMDiffWithinAt
      exact ((contDiffAt_entryFormula A hy).comp y
        (contDiffAt_const.prodMk contDiffAt_id)).contMDiffAt
  exact ⟨{
    toFun := coordinateMap (moebius B)
    invFun := coordinateMap (moebius B⁻¹)
    source := {y | 0 < y.2}
    target := {y | 0 < y.2}
    map_source' := fun y hy => hpos B y hy
    map_target' := fun y hy => hpos B⁻¹ y hy
    left_inv' := fun y hy => hinv B y hy
    right_inv' := fun y hy => by simpa using hinv B⁻¹ y hy
    open_source := hU
    open_target := hU
    contMDiffOn_toFun := hsmooth B
    contMDiffOn_invFun := hsmooth B⁻¹ }, hy, fun _ _ => rfl⟩

end Hyperbolic
