/-
A cover of the projective plane with a gauge which is invariant under a torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.PlaneDistance

/-!
# A gauge which is invariant under a torus

The lines in `ℂ^3` on which none of the first two coordinates vanishes have unitary lifts whose
columns change by phases only if the coordinates do.  Together with the usual lifts they make up a
cover of the projective plane, and its new gauge is adapted to the circles of latitude in the line
through the first two points of the basis.

## Main definition

* `FurtherProofs.InstantonKnot.latitudeCover`: the cover.

## Main results

* `FurtherProofs.InstantonKnot.exists_mk_eq_of_mem`: the coordinates of the points.
* `FurtherProofs.InstantonKnot.latitudeCover_lift_none`: the lifts of the new gauge.
* `FurtherProofs.InstantonKnot.isFubiniStudy_latitudeCover`,
  `FurtherProofs.InstantonKnot.exists_isCosineSq_latitudeCover`: the metric.
-/

open scoped ComplexConjugate InnerProductSpace Manifold ContDiff Topology
open Set Manifold Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The space whose lines are the points of the plane. -/
private abbrev Three : Type := EuclideanSpace ℂ (Fin 3)

/-- The length of the first two coordinates. -/
private def radius (u : Three) : ℝ := √(‖u 0‖ ^ 2 + ‖u 1‖ ^ 2)

/-- The columns of the lift of the line through `u`. -/
private def latitudeFrame (u : Three) : Fin 3 → Three :=
  ![u, Complex.I • !₂[-((‖u 1‖ / radius u : ℝ) : ℂ), ((‖u 0‖ / radius u / ‖u 1‖ : ℝ) : ℂ) * u 1, 0],
    !₂[-(conj (u 2) * u 0 / radius u), -(conj (u 2) * u 1 / radius u), radius u]]

variable {c s ρ : ℝ} {z w : ℂ}

private theorem latitudeFrame_eq (hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) (hρ : 0 < ρ)
    (hz : ‖z‖ = 1) : latitudeFrame !₂[ρ * c, ρ * s * z, w] = ![!₂[(ρ * c : ℂ), ρ * s * z, w],
      Complex.I • !₂[-(s : ℂ), c * z, 0], !₂[-(conj w * c), -(conj w * s * z), (ρ : ℂ)]] := by
  have h0 : ‖(ρ * c : ℂ)‖ = ρ * c := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      Real.norm_of_nonneg hc.le]
  have h1 : ‖(ρ * s * z : ℂ)‖ = ρ * s := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      Real.norm_of_nonneg hs.le, hz, mul_one]
  have h2 : radius !₂[(ρ * c : ℂ), ρ * s * z, w] = ρ := by
    have h : (ρ * c) ^ 2 + (ρ * s) ^ 2 = ρ ^ 2 := by linear_combination ρ ^ 2 * hcs
    show √(‖(ρ * c : ℂ)‖ ^ 2 + ‖(ρ * s * z : ℂ)‖ ^ 2) = ρ
    rw [h0, h1, h, Real.sqrt_sq hρ.le]
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have h3 : ‖(!₂[(ρ * c : ℂ), ρ * s * z, w] : Three) 0‖ = ρ * c := h0
  have h4 : ‖(!₂[(ρ * c : ℂ), ρ * s * z, w] : Three) 1‖ = ρ * s := h1
  rw [latitudeFrame, h2, h3, h4, mul_div_cancel_left₀ c hρ.ne', mul_div_cancel_left₀ s hρ.ne']
  have h5 : (c : ℂ) / (ρ * s) * (ρ * s * z) = c * z := by field_simp
  have h6 : conj w * (ρ * c) / ρ = conj w * c := by field_simp
  have h7 : conj w * (ρ * s * z) / ρ = conj w * s * z := by field_simp
  simp [h5, h6, h7]

/-- They are an orthonormal basis. -/
private theorem orthonormal_columns (hcs : c ^ 2 + s ^ 2 = 1) (hz : ‖z‖ = 1)
    (hw : ρ ^ 2 + ‖w‖ ^ 2 = 1) : Orthonormal ℂ (![!₂[(ρ * c : ℂ), ρ * s * z, w],
      Complex.I • !₂[-(s : ℂ), c * z, 0], !₂[-(conj w * c), -(conj w * s * z), (ρ : ℂ)]] :
        Fin 3 → Three) := by
  have h1 : (c : ℂ) ^ 2 + s ^ 2 = 1 := by exact_mod_cast hcs
  have h2 : conj z * z = 1 := by rw [Complex.conj_mul', hz]; simp
  have h3 : (ρ : ℂ) ^ 2 + conj w * w = 1 := by rw [Complex.conj_mul']; exact_mod_cast hw
  refine orthonormal_iff_ite.2 fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K]
  · linear_combination (ρ : ℂ) ^ 2 * s ^ 2 * h2 + (ρ : ℂ) ^ 2 * h1 + h3
  · linear_combination Complex.I * c * s * ρ * h2
  · linear_combination -(conj w * ρ) * (s ^ 2 * h2 + h1)
  · linear_combination -(Complex.I * c * s * ρ) * h2
  · linear_combination -(c ^ 2 * (conj z * z) + s ^ 2 : ℂ) * Complex.I_sq + c ^ 2 * h2 + h1
  · linear_combination Complex.I * conj w * s * c * h2
  · linear_combination -(w * ρ) * (s ^ 2 * h2 + h1)
  · linear_combination -(Complex.I * w * s * c) * h2
  · linear_combination conj w * w * s ^ 2 * h2 + conj w * w * h1 + h3

private theorem contDiffAt_latitudeFrame {u : Three} (h0 : u 0 ≠ 0) (h1 : u 1 ≠ 0) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun u => latitudeFrame u i) u := by
  have hj (j : Fin 3) : ContDiffAt ℝ ∞ (fun u : Three => u j) u := by fun_prop
  have hc : ContDiffAt ℝ ∞ (fun u : Three => conj (u 2)) u :=
    Complex.conjCLE.contDiff.contDiffAt.comp u (hj 2)
  have hr {f : Three → ℝ} (hf : ContDiffAt ℝ ∞ f u) : ContDiffAt ℝ ∞ (fun u => (f u : ℂ)) u :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp u hf
  have hn0 := (hj 0).norm ℝ h0
  have hn1 := (hj 1).norm ℝ h1
  have h2 : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 ≠ 0 := by
    have := norm_pos_iff.2 h0
    positivity
  have h3 : radius u ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h4 : ContDiffAt ℝ ∞ radius u := ((hn0.pow 2).add (hn1.pow 2)).sqrt h2
  have h5 := (hr h4).inv (Complex.ofReal_ne_zero.2 h3)
  fin_cases i
  · exact contDiffAt_id
  · refine ContDiffAt.const_smul Complex.I (contDiffAt_piLp' 2 fun k => ?_)
    fin_cases k
    · exact (hr (hn1.div h4 h3)).neg
    · exact (hr ((hn0.div h4 h3).div hn1 (norm_ne_zero_iff.2 h1))).mul (hj 1)
    · exact contDiffAt_const
  · refine contDiffAt_piLp' 2 fun k => ?_
    fin_cases k
    · exact ((hc.mul (hj 0)).mul h5).neg
    · exact ((hc.mul (hj 1)).mul h5).neg
    · exact hr h4

/-- **The coordinates of a point** which lies on none of the first two coordinate lines. -/
theorem exists_mk_eq_of_mem {x : ProjectivePlane}
    (hx : x ∈ ProjectivePlane.affine 0 ∩ ProjectivePlane.affine 1) :
    ∃ (c s ρ : ℝ) (z w : ℂ) (h : ![(ρ * c : ℂ), ρ * s * z, w] ≠ 0), 0 < c ∧ 0 < s ∧
      c ^ 2 + s ^ 2 = 1 ∧ 0 < ρ ∧ ‖z‖ = 1 ∧ ρ ^ 2 + ‖w‖ ^ 2 = 1 ∧
        ProjectivePlane.mk ⟨![(ρ * c : ℂ), ρ * s * z, w], h⟩ = x := by
  obtain ⟨v, hv, rfl, h1, r, hr, hi⟩ := exists_norm_eq_one hx.1
  have h2 : 0 < ‖v 1‖ := norm_pos_iff.2 (ProjectivePlane.mk_mem_affine.1 hx.2)
  set ρ := √(r ^ 2 + ‖v 1‖ ^ 2) with hρ
  have h3 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have h4 : ρ ^ 2 = r ^ 2 + ‖v 1‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h5 : r ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 = 1 := by
    have h := congrArg (· ^ 2) h1
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hi, Complex.norm_real] at h
    simpa using h
  have h6 : v = ![(ρ * (r / ρ : ℝ) : ℂ), ρ * (‖v 1‖ / ρ : ℝ) * (v 1 / ‖v 1‖), v 2] := by
    have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h3.ne'
    have h2' : (‖v 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2.ne'
    funext k
    fin_cases k
    · simp [hi]
      field_simp
    · simp
      field_simp
    · rfl
  refine ⟨r / ρ, ‖v 1‖ / ρ, ρ, v 1 / ‖v 1‖, v 2, h6 ▸ hv, by positivity, by positivity, ?_, h3, ?_,
    by rw [h4, h5], ?_⟩
  · rw [div_pow, div_pow, ← add_div, ← h4, div_self (by positivity)]
  · rw [norm_div, Complex.norm_real, norm_norm, div_self h2.ne']
  · congr 2
    exact h6.symm

/-- The unit vector of the line of a point with a positive first coordinate. -/
private abbrev unitPoint (x : ProjectivePlane) : Three :=
  planeCover.lift (0 : Fin 3) x planeBasis.point

open Classical in
/-- The isometry whose columns are an orthonormal basis. -/
private def ofColumns (v : Fin 3 → Three) : Three ≃ₗᵢ[ℂ] Three :=
  if h : Orthonormal ℂ v then (OrthonormalBasis.mk h
    (h.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge).repr.symm else .refl ℂ Three

private theorem ofColumns_apply {v : Fin 3 → Three} (h : Orthonormal ℂ v) (a : Three) :
    ofColumns v a = ∑ i, a i • v i := by
  rw [ofColumns, dif_pos h, ← OrthonormalBasis.sum_repr_symm]
  simp

private theorem unitPoint_mk (hc : 0 < c) (hcs : c ^ 2 + s ^ 2 = 1) (hρ : 0 < ρ) (hz : ‖z‖ = 1)
    (hw : ρ ^ 2 + ‖w‖ ^ 2 = 1) (h : ![(ρ * c : ℂ), ρ * s * z, w] ≠ 0) :
    unitPoint (ProjectivePlane.mk ⟨![(ρ * c : ℂ), ρ * s * z, w], h⟩) =
      !₂[(ρ * c : ℂ), ρ * s * z, w] :=
  lift_planeCover_point h ((orthonormal_columns hcs hz hw).1 0) (mul_pos hρ hc) (by simp)

private theorem orthonormal_latitudeFrame {x : ProjectivePlane}
    (hx : x ∈ ProjectivePlane.affine 0 ∩ ProjectivePlane.affine 1) :
    Orthonormal ℂ (latitudeFrame (unitPoint x)) := by
  obtain ⟨c, s, ρ, z, w, h, hc, hs, hcs, hρ, hz, hw, rfl⟩ := exists_mk_eq_of_mem hx
  rw [unitPoint_mk hc hcs hρ hz hw, latitudeFrame_eq hc hs hcs hρ hz]
  exact orthonormal_columns hcs hz hw

private theorem ofColumns_point {x : ProjectivePlane}
    (hx : x ∈ ProjectivePlane.affine 0 ∩ ProjectivePlane.affine 1) :
    ofColumns (latitudeFrame (unitPoint x)) planeBasis.point = unitPoint x := by
  rw [ofColumns_apply (orthonormal_latitudeFrame hx)]
  simp [planeBasis, latitudeFrame]

private theorem contMDiffAt_ofColumns {x : ProjectivePlane}
    (hx : x ∈ ProjectivePlane.affine 0 ∩ ProjectivePlane.affine 1) (a : Three) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, Three) ∞ (fun y => ofColumns (latitudeFrame (unitPoint y)) a) x := by
  have h0 : unitPoint x 0 ≠ 0 ∧ unitPoint x 1 ≠ 0 := by
    obtain ⟨c, s, ρ, z, w, h, hc, hs, hcs, hρ, hz, hw, rfl⟩ := exists_mk_eq_of_mem hx
    rw [unitPoint_mk hc hcs hρ hz hw]
    simp [hc.ne', hs.ne', hρ.ne', norm_ne_zero_iff.1 (hz.trans_ne one_ne_zero)]
  have h1 : ContMDiffAt (𝓡 4) 𝓘(ℝ, Three) ∞ unitPoint x :=
    ProjectiveCover.contMDiffAt_lift (C := planeCover) (k := (0 : Fin 3)) hx.1 planeBasis.point
  have h2 : ContDiffAt ℝ ∞ (fun u => ∑ i, a i • latitudeFrame u i) (unitPoint x) :=
    ContDiffAt.sum fun i _ => (contDiffAt_latitudeFrame h0.1 h0.2 i).const_smul (a i)
  have h3 := (ProjectivePlane.isOpen_affine 0).inter (ProjectivePlane.isOpen_affine 1)
  exact (h2.comp_contMDiffAt h1).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (h3.mem_nhds hx)
    fun y hy => ofColumns_apply (orthonormal_latitudeFrame hy) a)

/-- The sets of the cover. -/
private def latitudeSource (k : Option (Fin 3)) : Set ProjectivePlane :=
  k.elim (ProjectivePlane.affine 0 ∩ ProjectivePlane.affine 1) ProjectivePlane.affine

private theorem isOpen_latitudeSource (k : Option (Fin 3)) : IsOpen (latitudeSource k) := by
  rcases k with _ | k
  · exact (ProjectivePlane.isOpen_affine 0).inter (ProjectivePlane.isOpen_affine 1)
  · exact ProjectivePlane.isOpen_affine k

/-- The lifts. -/
private def latitudeLift (k : Option (Fin 3)) : ProjectivePlane → Three ≃ₗᵢ[ℂ] Three :=
  k.elim (fun x => ofColumns (latitudeFrame (unitPoint x))) planeCover.lift

/-- The lifts of the points are those of the usual cover. -/
private theorem exists_eventuallyEq {k : Option (Fin 3)} {x : ProjectivePlane}
    (hk : x ∈ latitudeSource k) : ∃ i : Fin 3, x ∈ ProjectivePlane.affine i ∧
      (fun y => latitudeLift k y planeBasis.point) =ᶠ[𝓝 x]
        fun y => planeCover.lift i y planeBasis.point := by
  rcases k with _ | k
  · exact ⟨0, hk.1, Filter.eventuallyEq_of_mem ((isOpen_latitudeSource none).mem_nhds hk)
      fun y hy => ofColumns_point hy⟩
  · exact ⟨k, hk, .rfl⟩

/-- **The projective plane** with one more gauge, which is invariant under a torus. -/
def latitudeCover : ProjectiveCover planeBasis (𝓡 4) ProjectivePlane where
  Index := Option (Fin 3)
  countable_index := inferInstance
  source := latitudeSource
  isOpen_source := isOpen_latitudeSource
  exists_mem_source x := (ProjectivePlane.exists_mem_affine x).elim fun k hk => ⟨some k, hk⟩
  lift := latitudeLift
  contMDiffOn_lift k a := by
    rcases k with _ | k
    · exact fun x hx => (contMDiffAt_ofColumns hx a).contMDiffWithinAt
    · exact planeCover.contMDiffOn_lift k a
  eq_zero {k x} hk v c h := by
    obtain ⟨i, hi, h1⟩ := exists_eventuallyEq hk
    rw [h1.mfderiv_eq] at h
    exact planeCover.eq_zero hi (h.trans (congrArg (c • ·) h1.eq_of_nhds))
  exists_smul {k l x} hk hl := by
    obtain ⟨i, hi, h1⟩ := exists_eventuallyEq hk
    obtain ⟨j, hj, h2⟩ := exists_eventuallyEq hl
    obtain ⟨c, hc⟩ := planeCover.exists_smul hi hj
    exact ⟨c, h1.eq_of_nhds.trans (hc.trans (congrArg (c • ·) h2.eq_of_nhds.symm))⟩
  det_nonneg {k l x} _ _ c _ := det_nonneg_of_complex (conj c •
    ((latitudeLift k x).trans (latitudeLift l x).symm).toLinearEquiv.toLinearMap)

/-- **The lifts of the new gauge.** -/
theorem latitudeCover_lift_none (hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) (hρ : 0 < ρ)
    (hz : ‖z‖ = 1) (hw : ρ ^ 2 + ‖w‖ ^ 2 = 1) (h : ![(ρ * c : ℂ), ρ * s * z, w] ≠ 0)
    (a : EuclideanSpace ℂ (Fin 3)) :
    latitudeCover.lift none (ProjectivePlane.mk ⟨![(ρ * c : ℂ), ρ * s * z, w], h⟩) a =
      a 0 • !₂[(ρ * c : ℂ), ρ * s * z, w] + a 1 • Complex.I • !₂[-(s : ℂ), c * z, 0] +
        a 2 • !₂[-(conj w * c), -(conj w * s * z), (ρ : ℂ)] := by
  refine (ofColumns_apply ?_ a).trans ?_
  · rw [unitPoint_mk hc hcs hρ hz hw, latitudeFrame_eq hc hs hcs hρ hz]
    exact orthonormal_columns hcs hz hw
  · rw [unitPoint_mk hc hcs hρ hz hw, latitudeFrame_eq hc hs hcs hρ hz, Fin.sum_univ_three]
    rfl

theorem latitudeCover_lift_some (i : Fin 3) : latitudeCover.lift (some i) = planeCover.lift i := rfl

/-- Different points have different lines. -/
theorem eq_of_lift_latitudeCover_eq {k l : latitudeCover.Index} {x y : ProjectivePlane}
    (hx : x ∈ latitudeCover.source k) (hy : y ∈ latitudeCover.source l) {a : ℂ}
    (h : latitudeCover.lift k x planeBasis.point = a • latitudeCover.lift l y planeBasis.point) :
    x = y := by
  obtain ⟨i, hi, h1⟩ := exists_eventuallyEq hx
  obtain ⟨j, hj, h2⟩ := exists_eventuallyEq hy
  exact eq_of_lift_planeCover_eq hi hj
    (h1.eq_of_nhds.symm.trans (h.trans (congrArg (a • ·) h2.eq_of_nhds)))

theorem isFubiniStudy_latitudeCover : (latitudeCover.toMetricFrame (by simp)).IsFubiniStudy :=
  fun _ _ hk => latitudeCover.riemann_eq (by simp) (fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [planeBasis, kaehlerMatrix, EuclideanSpace.inner_single_left]) hk

theorem exists_isCosineSq_latitudeCover (p : ProjectivePlane) :
    ∃ r, (latitudeCover.toMetricFrame (by simp)).IsCosineSq p r := by
  obtain ⟨k, hk⟩ := latitudeCover.exists_mem_source p
  exact ⟨_, ProjectiveCover.isCosineSq_cosineSq _
    (fun hx hy _ h => eq_of_lift_latitudeCover_eq hx hy h) hk⟩

end FurtherProofs.InstantonKnot
