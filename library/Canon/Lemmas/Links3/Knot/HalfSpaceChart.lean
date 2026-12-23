/-
A chart of the half-space x > 0 in which a half circle is the first coordinate axis.
-/
import Canon.GaussDiagram.Formula.LongKnot
import Canon.Knot.ConnectedSum
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Manifold3.ProjectiveChart
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A chart of the half-space in which a half circle is straight

In polar coordinates of the plane the half-space `x > 0` of `ℝ³` becomes all of `ℝ³`, and the right
half of the unit circle of the plane `z = 0` becomes the first coordinate axis.
-/

open scoped ContDiff Manifold

noncomputable section

namespace Published3.LongKnot

/-- The map `(s, v, z) ↦ (e⁻ᵛ cos (arctan s), e⁻ᵛ sin (arctan s), z)` of `ℝ³` onto the half-space
`x > 0`. -/
def toHalfSpace (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.exp (-p 1) * Real.cos (Real.arctan (p 0)),
    Real.exp (-p 1) * Real.sin (Real.arctan (p 0)), p 2]

/-- The inverse of the map onto the half-space. -/
def ofHalfSpace (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 1 / q 0, -(Real.log (q 0 ^ 2 + q 1 ^ 2) / 2), q 2]

/-- The map onto the half-space is smooth. -/
theorem contDiff_toHalfSpace : ContDiff ℝ ∞ toHalfSpace := by
  have h (i : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := contDiff_piLp_apply 2
  have ha : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => Real.arctan (p 0) := (h 0).arctan
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  exacts [(h 1).neg.exp.mul ha.cos, (h 1).neg.exp.mul ha.sin, h 2]

/-- The inverse is smooth on the half-space. -/
theorem contDiffOn_ofHalfSpace : ContDiffOn ℝ ∞ ofHalfSpace {q | 0 < q 0} := by
  have h (i : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := contDiff_piLp_apply 2
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact (h 1).contDiffOn.div (h 0).contDiffOn fun q hq => ne_of_gt hq
  · refine ((ContDiffOn.log (((h 0).pow 2).add ((h 1).pow 2)).contDiffOn
      fun q (hq : 0 < q 0) => ?_).div_const 2).neg
    positivity
  · exact (h 2).contDiffOn

/-- The two maps are inverse to each other on `ℝ³`. -/
theorem ofHalfSpace_toHalfSpace (p : EuclideanSpace ℝ (Fin 3)) :
    ofHalfSpace (toHalfSpace p) = p := by
  have hc := (Real.cos_arctan_pos (p 0)).ne'
  have h : (Real.exp (-p 1) * Real.cos (Real.arctan (p 0))) ^ 2 +
      (Real.exp (-p 1) * Real.sin (Real.arctan (p 0))) ^ 2 = Real.exp (-p 1) ^ 2 := by
    linear_combination Real.exp (-p 1) ^ 2 * Real.sin_sq_add_cos_sq (Real.arctan (p 0))
  ext i
  fin_cases i
  · simp [ofHalfSpace, toHalfSpace, mul_div_mul_left, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  · simp [ofHalfSpace, toHalfSpace, h]
    ring
  · rfl

/-- The two maps are inverse to each other on the half-space. -/
theorem toHalfSpace_ofHalfSpace {q : EuclideanSpace ℝ (Fin 3)} (h0 : 0 < q 0) :
    toHalfSpace (ofHalfSpace q) = q := by
  have hr : 0 < q 0 ^ 2 + q 1 ^ 2 := by positivity
  have he : Real.exp (Real.log (q 0 ^ 2 + q 1 ^ 2) / 2) = √(q 0 ^ 2 + q 1 ^ 2) := by
    rw [Real.exp_half, Real.exp_log hr]
  have hs : √(1 + (q 1 / q 0) ^ 2) = √(q 0 ^ 2 + q 1 ^ 2) / q 0 := by
    rw [← Real.sqrt_sq h0.le, ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq h0.le]
    congr 1
    field_simp
  have hs0 := (Real.sqrt_pos.2 hr).ne'
  ext i
  fin_cases i
  · simp [ofHalfSpace, toHalfSpace, he, Real.cos_arctan, hs]
    field_simp
  · simp [ofHalfSpace, toHalfSpace, he, Real.sin_arctan, hs]
    field_simp
  · rfl

/-- The image of the map onto the half-space. -/
theorem toHalfSpace_zero_pos (p : EuclideanSpace ℝ (Fin 3)) : 0 < toHalfSpace p 0 :=
  mul_pos (Real.exp_pos _) (Real.cos_arctan_pos _)

/-- The map onto the half-space is an open embedding. -/
theorem isOpenEmbedding_toHalfSpace : Topology.IsOpenEmbedding toHalfSpace :=
  OpenPartialHomeomorph.isOpenEmbedding
    { toFun := toHalfSpace
      invFun := ofHalfSpace
      source := Set.univ
      target := {q | 0 < q 0}
      map_source' := fun p _ => toHalfSpace_zero_pos p
      map_target' := fun _ _ => Set.mem_univ _
      left_inv' := fun p _ => ofHalfSpace_toHalfSpace p
      right_inv' := fun _ hq => toHalfSpace_ofHalfSpace hq
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_const (by fun_prop)
      continuousOn_toFun := contDiff_toHalfSpace.continuous.continuousOn
      continuousOn_invFun := contDiffOn_ofHalfSpace.continuousOn } rfl

/-- The partial derivatives of the map onto the half-space. -/
theorem fderiv_toHalfSpace_single (p : EuclideanSpace ℝ (Fin 3)) :
    (fun j => fderiv ℝ toHalfSpace p (EuclideanSpace.single j (1 : ℝ))) =
      ![!₂[-(Real.exp (-p 1) * (Real.sin (Real.arctan (p 0)) * (1 + p 0 ^ 2)⁻¹)),
          Real.exp (-p 1) * (Real.cos (Real.arctan (p 0)) * (1 + p 0 ^ 2)⁻¹), 0],
        !₂[-(Real.exp (-p 1) * Real.cos (Real.arctan (p 0))),
          -(Real.exp (-p 1) * Real.sin (Real.arctan (p 0))), 0],
        !₂[0, 0, 1]] := by
  have hd := contDiff_toHalfSpace.differentiable (by simp) p
  have hid (r : ℝ) : HasDerivAt (fun t : ℝ => r + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add r
  have hc0 (r : ℝ) : HasDerivAt (fun _ : ℝ => r) 0 0 := hasDerivAt_const 0 r
  have hs : HasDerivAt (fun t => Real.arctan (p 0 + t)) (1 / (1 + p 0 ^ 2)) 0 := by
    simpa using (hid (p 0)).arctan
  have hv : HasDerivAt (fun t => Real.exp (-(p 1 + t))) (-Real.exp (-p 1)) 0 := by
    simpa using (hid (p 1)).neg.exp
  funext j
  fin_cases j
  · ext i
    fin_cases i
    · refine Manifold3.fderiv_single_apply_eq_self hd 0 0 ?_
      simpa [toHalfSpace] using hs.cos.const_mul (Real.exp (-p 1))
    · refine Manifold3.fderiv_single_apply_eq_self hd 0 1 ?_
      simpa [toHalfSpace] using hs.sin.const_mul (Real.exp (-p 1))
    · refine Manifold3.fderiv_single_apply_eq_self hd 0 2 ?_
      simpa [toHalfSpace] using hc0 (p 2)
  · ext i
    fin_cases i
    · refine Manifold3.fderiv_single_apply_eq_self hd 1 0 ?_
      simpa [toHalfSpace] using hv.mul_const (Real.cos (Real.arctan (p 0)))
    · refine Manifold3.fderiv_single_apply_eq_self hd 1 1 ?_
      simpa [toHalfSpace] using hv.mul_const (Real.sin (Real.arctan (p 0)))
    · refine Manifold3.fderiv_single_apply_eq_self hd 1 2 ?_
      simpa [toHalfSpace] using hc0 (p 2)
  · ext i
    fin_cases i
    · refine Manifold3.fderiv_single_apply_eq_self hd 2 0 ?_
      simpa [toHalfSpace] using hc0 (toHalfSpace p 0)
    · refine Manifold3.fderiv_single_apply_eq_self hd 2 1 ?_
      simpa [toHalfSpace] using hc0 (toHalfSpace p 1)
    · refine Manifold3.fderiv_single_apply_eq_self hd 2 2 ?_
      simpa [toHalfSpace] using hid (p 2)

/-- The map onto the half-space preserves the orientation. -/
theorem preserves_toHalfSpace : (Manifold.Orientation.euclidean 3).Preserves
    (Manifold.Orientation.euclidean 3) toHalfSpace := by
  intro p
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, fderiv_toHalfSpace_single,
    Module.Basis.det_apply, Matrix.det_fin_three]
  have h := Real.sin_sq_add_cos_sq (Real.arctan (p 0))
  have h1 : 0 < Real.exp (-p 1) ^ 2 / (1 + p 0 ^ 2) := by positivity
  simp [Module.Basis.toMatrix_apply]
  refine h1.trans_eq ?_
  linear_combination -(Real.exp (-p 1) ^ 2 / (1 + p 0 ^ 2)) * h

variable {k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : Knot.IsLeftCapped (k 0))

include h

/-- A left-capped curve is in the half-space at the parameters `arctan s`. -/
theorem IsLeftCapped.arctan_pos (s : ℝ) : 0 < k 0 (Real.arctan s) 0 := by
  obtain ⟨c, -, -, h2⟩ := h
  exact h2 _ (Real.cos_arctan_pos s)

/-- A left-capped curve at the parameters `arctan s` is smooth in the chart. -/
theorem IsLeftCapped.contDiff : ContDiff ℝ ∞ fun s => ofHalfSpace (k 0 (Real.arctan s)) :=
  contDiffOn_ofHalfSpace.comp_contDiff ((k.contMDiff 0).contDiff.comp Real.contDiff_arctan)
    fun s => IsLeftCapped.arctan_pos h s

/-- A left-capped curve at the parameters `arctan s`, read in the chart of the half-space, as a
long knot. -/
def ofLeftCapped : Knot.LongKnot where
  toFun s := ofHalfSpace (k 0 (Real.arctan s))
  contDiff' := IsLeftCapped.contDiff h
  deriv_ne_zero' s h0 := by
    have hd := ((IsLeftCapped.contDiff h).differentiable (by simp) s).hasDerivAt
    rw [h0] at hd
    have h1 := (contDiff_toHalfSpace.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hd
    rw [map_zero] at h1
    have h2 : (toHalfSpace ∘ fun s => ofHalfSpace (k 0 (Real.arctan s))) =
        fun s => k 0 (Real.arctan s) :=
      funext fun s => toHalfSpace_ofHalfSpace (IsLeftCapped.arctan_pos h s)
    rw [h2] at h1
    have hk := (((k.contMDiff 0).contDiff.differentiable (by simp)) (Real.arctan s)).hasDerivAt
    have h3 := (hk.scomp s (Real.hasDerivAt_arctan s)).unique h1
    have h4 : 1 / (1 + s ^ 2) ≠ 0 := by positivity
    refine k.mfderiv_ne_zero 0 (Real.arctan s) ?_
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext_ring ((smul_eq_zero.1 h3).resolve_left h4)
  injective' s t hst := by
    have h1 := congrArg toHalfSpace hst
    rw [toHalfSpace_ofHalfSpace (IsLeftCapped.arctan_pos h s),
      toHalfSpace_ofHalfSpace (IsLeftCapped.arctan_pos h t)] at h1
    obtain ⟨-, n, hn⟩ := k.injective h1
    have h2 := Real.arctan_lt_pi_div_two s
    have h3 := Real.neg_pi_div_two_lt_arctan s
    have h4 := Real.arctan_lt_pi_div_two t
    have h5 := Real.neg_pi_div_two_lt_arctan t
    have h6 : n = 0 := by
      have h7 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h8 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
      have h9 : n < 1 := by exact_mod_cast h7
      have h10 : -1 < n := by exact_mod_cast h8
      omega
    rw [h6, Int.cast_zero, zero_mul, sub_eq_zero] at hn
    exact Real.arctan_injective hn
  eq_line' := by
    obtain ⟨c, hc, h1, -⟩ := h
    refine ⟨1 / c, fun s hs => ?_⟩
    have h2 : Real.cos (Real.arctan s) < c := by
      rw [Real.cos_arctan, one_div_lt (by positivity) hc]
      refine hs.trans_lt ?_
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)
    rw [h1 _ h2]
    ext i
    fin_cases i
    · simp [ofHalfSpace, Knot.LongKnot.line, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    · simp [ofHalfSpace, Knot.LongKnot.line]
    · rfl

end Published3.LongKnot
