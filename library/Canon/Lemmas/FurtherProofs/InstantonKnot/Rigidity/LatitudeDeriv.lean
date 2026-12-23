/-
The frame of the coordinates about the circles of latitude, and the potential of the standard
connection in it.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.FlatTube
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.LatitudeCoord
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Splitting

/-!
# The frame of the coordinates about a circle of latitude

The derivatives of the coordinates about a circle of latitude on the projective plane are found from
the unit vector in the line of a point.  In a basis of the surrounding space which is adapted to the
line they have two parts: one is the frame of the coordinates, the other is the potential of the
standard connection.

## Main results

* `FurtherProofs.InstantonKnot.mfderiv_latitudeMap`: the frame of the coordinates.
* `FurtherProofs.InstantonKnot.potential_latitudeBundle`: the potential in this frame.
-/

open scoped Manifold ContDiff Quaternion InnerProductSpace ComplexConjugate Topology
open Set Manifold Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {t : ℝ} {y : EuclideanSpace ℝ (Fin 3)}

/-- The squared length of the second coordinate of the unit vector. -/
private def second (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ := t - latitudeScale t * y 0

/-- The squared length of the first coordinate of the unit vector. -/
private def first (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - second t y - latitudeScale t * (y 1 ^ 2 + y 2 ^ 2)

/-- The unit vector in the line of a point. -/
private def unitVector (t : ℝ) (v : ℝ × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  !₂[(√(first t v.2) : ℂ), √(second t v.2) * Complex.exp (2 * v.1 * Complex.I),
    √(latitudeScale t) * (v.2 2 + v.2 1 * Complex.I)]

/-- The lengths of the coordinates and the length `ρ` of the first two of them. -/
private structure IsLength (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (g p q ρ : ℝ) : Prop where
  scale_pos : 0 < g
  first_pos : 0 < p
  second_pos : 0 < q
  pos : 0 < ρ
  sqrt_scale : √(latitudeScale t) = g
  sqrt_first : √(first t y) = p
  sqrt_second : √(second t y) = q
  scale_eq : latitudeScale t = g ^ 2
  second_eq : second t y = q ^ 2
  sq_eq : ρ ^ 2 = q ^ 2 + p ^ 2
  sq_eq' : ρ ^ 2 = 1 - latitudeScale t * (y 1 ^ 2 + y 2 ^ 2)

private theorem exists_isLength (ht : t ∈ Ioo 0 1) (hy : ‖y‖ < 1 / 8) :
    ∃ g p q ρ, IsLength t y g p q ρ := by
  have hl : 0 < latitudeScale t := mul_pos (mul_pos four_pos ht.1) (sub_pos.2 ht.2)
  obtain ⟨hq, hp, -⟩ := exists_latitudeMap_eq_mk ht hy 0 (a := second t y) (c := first t y) rfl rfl
    rfl
  have h : √(second t y + first t y) ^ 2 = second t y + first t y := Real.sq_sqrt (by positivity)
  refine ⟨√(latitudeScale t), √(first t y), √(second t y), √(second t y + first t y), by positivity,
    by positivity, by positivity, by positivity, rfl, rfl, rfl, (Real.sq_sqrt hl.le).symm,
    (Real.sq_sqrt hq.le).symm, ?_, ?_⟩
  · rw [h, Real.sq_sqrt hq.le, Real.sq_sqrt hp.le]
  · rw [h, first]
    ring

/-- A vector with three given coordinates. -/
private theorem exists_hasFDerivAt_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : E → ℂ} {f' g' h' : E →L[ℝ] ℂ} {x : E} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) (hh : HasFDerivAt h h' x) :
    ∃ D : E →L[ℝ] EuclideanSpace ℂ (Fin 3),
      HasFDerivAt (fun v => !₂[f v, g v, h v]) D x ∧ ∀ v, D v = !₂[f' v, g' v, h' v] := by
  have h1 : ∀ k, HasFDerivAt (fun v => (![f v, g v, h v] : Fin 3 → ℂ) k) (![f', g', h'] k) x := by
    intro k
    fin_cases k
    exacts [hf, hg, hh]
  refine ⟨_, (PiLp.hasFDerivAt_toLp 2 _).comp x (hasFDerivAt_pi.2 h1), fun v => ?_⟩
  ext k
  fin_cases k <;> rfl

namespace IsLength

variable {g p q ρ s : ℝ} (h : IsLength t y g p q ρ)

include h

/-- The lifts of a point near the circle. -/
private theorem lift_latitudeMap (ht : t ∈ Ioo 0 1) (hy : ‖y‖ < 1 / 8) (s : ℝ)
    (b : EuclideanSpace ℂ (Fin 3)) :
    let z := Complex.exp (2 * s * Complex.I)
    let w : ℂ := g * (y 2 - y 1 * Complex.I)
    latitudeCover.lift none (latitudeMap t (s, y)) b = b 0 • unitVector t (s, y) +
      b 1 • Complex.I • !₂[-((q / ρ : ℝ) : ℂ), (p / ρ : ℝ) * z, 0] +
        b 2 • !₂[-(w * (p / ρ : ℝ)), -(w * (q / ρ : ℝ) * z), (ρ : ℂ)] := by
  intro z w
  have h0 : ρ = √(second t y + first t y) := by
    rw [← Real.sqrt_sq h.pos.le, h.sq_eq', first]
    congr 1
    ring
  have h1 := (exists_latitudeMap_eq_mk ht hy s (a := second t y) (c := first t y) rfl rfl h0).2.2
  rw [h.sqrt_first, h.sqrt_second, h.sqrt_scale] at h1
  obtain ⟨h1, h2⟩ := h1
  have h3 : conj (g * (y 2 + y 1 * Complex.I) : ℂ) = w := by
    simp only [w, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
    ring
  have h4 : ‖(g * (y 2 + y 1 * Complex.I) : ℂ)‖ ^ 2 = g ^ 2 * (y 1 ^ 2 + y 2 ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h5 : ‖z‖ = 1 := by
    have := Complex.norm_exp_ofReal_mul_I (2 * s)
    push_cast at this
    exact this
  have h6 : (p / ρ) ^ 2 + (q / ρ) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, add_comm, ← h.sq_eq, div_self (pow_ne_zero 2 h.pos.ne')]
  have h7 (b : ℝ) : (ρ * (b / ρ : ℝ) : ℂ) = b := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ h.pos.ne']
  have h8 : unitVector t (s, y) = !₂[(ρ * (p / ρ : ℝ) : ℂ), ρ * (q / ρ : ℝ) * z,
      g * (y 2 + y 1 * Complex.I)] := by
    rw [unitVector, h.sqrt_first, h.sqrt_second, h.sqrt_scale, h7, h7]
  rw [h2, h8, ← h3]
  exact latitudeCover_lift_none (div_pos h.first_pos h.pos) (div_pos h.second_pos h.pos) h6 h.pos h5
    (by rw [h4, h.sq_eq', h.scale_eq]; ring) h1 b

/-- The derivative of the unit vector. -/
private theorem hasFDerivAt_unitVector (s : ℝ) :
    ∃ D : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℂ (Fin 3),
      HasFDerivAt (unitVector t) D (s, y) ∧ ∀ v, D v = !₂[((g ^ 2 * (v.2 0 -
        2 * (y 1 * v.2 1 + y 2 * v.2 2)) / (2 * p) : ℝ) : ℂ),
          ((-(g ^ 2 * v.2 0 / (2 * q)) : ℝ) + (2 * q * v.1 : ℝ) * Complex.I) *
            Complex.exp (2 * s * Complex.I), g * (v.2 2 + v.2 1 * Complex.I)] := by
  have h0 (k : Fin 3) : HasFDerivAt (fun v : ℝ × EuclideanSpace ℝ (Fin 3) => v.2 k)
      ((EuclideanSpace.proj k).comp (ContinuousLinearMap.snd ℝ ℝ _)) (s, y) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))).hasFDerivAt
  have h1 := ((h0 0).const_mul (latitudeScale t)).const_sub t
  have h2 := (h1.const_sub 1).fun_sub
    ((((h0 1).pow 2).fun_add ((h0 2).pow 2)).const_mul (latitudeScale t))
  have h3 := Complex.ofRealCLM.hasFDerivAt.comp (s, y)
    (h1.sqrt (Real.sqrt_pos.1 (h.sqrt_second.symm ▸ h.second_pos)).ne')
  have h4 := Complex.ofRealCLM.hasFDerivAt.comp (s, y)
    (h2.sqrt (Real.sqrt_pos.1 (h.sqrt_first.symm ▸ h.first_pos)).ne')
  have h5 := (((Complex.ofRealCLM.hasFDerivAt.comp (s, y)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin 3)))).const_mul
      2).mul_const Complex.I).cexp
  have h6 := ((Complex.ofRealCLM.hasFDerivAt.comp (s, y) (h0 2)).fun_add
    ((Complex.ofRealCLM.hasFDerivAt.comp (s, y) (h0 1)).mul_const Complex.I)).const_mul
      (√(latitudeScale t) : ℂ)
  obtain ⟨D, hD, hD'⟩ := exists_hasFDerivAt_three h4 (h3.fun_mul h5) h6
  refine ⟨D, hD, fun v => (hD' v).trans ?_⟩
  have h7 : √(t - g ^ 2 * y 0) = q := h.scale_eq ▸ h.sqrt_second
  have h8 : √(1 - (t - g ^ 2 * y 0) - g ^ 2 * (y 1 ^ 2 + y 2 ^ 2)) = p := h.scale_eq ▸ h.sqrt_first
  ext k
  fin_cases k <;> simp [h7, h8, h.scale_eq, Real.sqrt_sq h.scale_pos.le] <;> ring

/-- The entries of the matrix of the frame. -/
private theorem latitudeMatrix_eq : latitudeMatrix t y =
    !![2 * p * q / (g * ρ), 0, -(2 * q ^ 2 * y 2 / ρ), 2 * q ^ 2 * y 1 / ρ;
      0, g * ρ / (2 * p * q), 0, 0;
      0, -(g * q * y 1 / (ρ * p)), ρ + g ^ 2 * y 1 ^ 2 / ρ, g ^ 2 * y 1 * y 2 / ρ;
      0, -(g * q * y 2 / (ρ * p)), g ^ 2 * y 1 * y 2 / ρ, ρ + g ^ 2 * y 2 ^ 2 / ρ] := by
  have hp := h.first_pos
  have hq := h.second_pos
  have hg := h.scale_pos
  have hρ := h.pos
  have h1 : √(1 - latitudeScale t * (y 1 ^ 2 + y 2 ^ 2)) = ρ := by
    rw [← h.sq_eq', Real.sqrt_sq hρ.le]
  have h2 : t - latitudeScale t * y 0 = q ^ 2 := h.second_eq
  have h3 : √((1 - 4 * (1 - t) * y 0) * (1 + 4 * t * y 0 - 4 * t * (y 1 ^ 2 + y 2 ^ 2))) =
      2 * p * q / g := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * p * q / g)]
    congr 1
    have h4 := h.sq_eq.symm.trans h.sq_eq'
    rw [← h2] at h4
    rw [div_pow, mul_pow, ← h2, mul_pow, ← h.scale_eq, eq_div_iff (h.scale_eq ▸ (pow_pos hg 2).ne')]
    unfold latitudeScale at h4 ⊢
    linear_combination -4 * (t - 4 * t * (1 - t) * y 0) * h4
  rw [latitudeMatrix, h1, h2, h3, h.scale_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

/-- The derivative of the unit vector in the basis of the lift. -/
private theorem deriv_eq (ht : t ∈ Ioo 0 1) (hy : ‖y‖ < 1 / 8) (i : Fin 4)
    {D : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℂ (Fin 3)}
    (hD : ∀ v, D v = !₂[((g ^ 2 * (v.2 0 - 2 * (y 1 * v.2 1 + y 2 * v.2 2)) / (2 * p) : ℝ) : ℂ),
      ((-(g ^ 2 * v.2 0 / (2 * q)) : ℝ) + (2 * q * v.1 : ℝ) * Complex.I) *
        Complex.exp (2 * s * Complex.I), g * (v.2 2 + v.2 1 * Complex.I)]) :
    let x := latitudeMap t (s, y)
    D (tubeVec i) = g • ∑ j, latitudeMatrix t y i j • latitudeCover.lift none x (planeBasis.vec j) +
      ((![2 * q ^ 2, 0, g ^ 2 * y 2, -(g ^ 2 * y 1)] i : ℝ) * Complex.I) •
        latitudeCover.lift none x planeBasis.point := by
  have h1 := h.sq_eq
  have h2 := h.sq_eq'
  have hp := Complex.ofReal_ne_zero.2 h.first_pos.ne'
  have hq := Complex.ofReal_ne_zero.2 h.second_pos.ne'
  have hg := Complex.ofReal_ne_zero.2 h.scale_pos.ne'
  have hρ := Complex.ofReal_ne_zero.2 h.pos.ne'
  have hI := Complex.I_sq
  have hv : tubeVec = ![(1, 0), (0, EuclideanSpace.single 0 1), (0, EuclideanSpace.single 1 1),
      (0, EuclideanSpace.single 2 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [h.scale_eq] at h2
  simp only [h.lift_latitudeMap ht hy, h.latitudeMatrix_eq, hD, unitVector, h.sqrt_first,
    h.sqrt_second, h.sqrt_scale]
  generalize Complex.exp (2 * s * Complex.I) = z
  clear h ht hy hD
  have h3 : (ρ : ℂ) ^ 2 = q ^ 2 + p ^ 2 := by exact_mod_cast h1
  have h4 : (ρ : ℂ) ^ 2 = 1 - g ^ 2 * (y 1 ^ 2 + y 2 ^ 2) := by exact_mod_cast h2
  clear h1 h2
  ext k
  fin_cases i <;> fin_cases k <;> simp [planeBasis, hv, Fin.sum_univ_four] <;> field_simp <;> grind

end IsLength

/-- The two parts of the derivative of the unit vector. -/
private theorem exists_pointDeriv_eq (ht : t ∈ Ioo 0 1) (hy : ‖y‖ < 1 / 8) (s : ℝ) (i : Fin 4) :
    let x := latitudeMap t (s, y)
    let l := latitudeScale t
    latitudeCover.pointDeriv none x (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 4)
      (latitudeMap t) (s, y) (tubeVec i)) =
        ∑ j, (√l * latitudeMatrix t y i j) • latitudeCover.lift none x (planeBasis.vec j) +
          ((![2 * second t y, 0, l * y 2, -(l * y 1)] i : ℝ) * Complex.I) •
            latitudeCover.lift none x planeBasis.point := by
  intro x l
  obtain ⟨g, p, q, ρ, h⟩ := exists_isLength ht hy
  obtain ⟨D, hD, hD'⟩ := h.hasFDerivAt_unitVector s
  have hU : {v : ℝ × EuclideanSpace ℝ (Fin 3) | ‖v.2‖ < 1 / 8} ∈ 𝓝 (s, y) :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds hy
  have h1 : (fun v => latitudeCover.lift none (latitudeMap t v) planeBasis.point) =ᶠ[𝓝 (s, y)]
      unitVector t := by
    filter_upwards [hU] with v hv
    obtain ⟨g, p, q, ρ, h⟩ := exists_isLength ht hv
    rw [h.lift_latitudeMap ht hv v.1]
    simp [planeBasis]
  have h2 := ((ProjectiveCover.contMDiffAt_lift (latitudeMap_mem_source ht hy s)
    planeBasis.point).mdifferentiableAt (by simp)).hasMFDerivAt.comp (s, y)
      (((contMDiffOn_latitudeMap ht).contMDiffAt hU).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := hasMFDerivAt_unique h2 (hD.hasMFDerivAt.congr_of_eventuallyEq h1)
  refine (DFunLike.congr_fun h3 (tubeVec i)).trans ((h.deriv_eq ht hy i hD').trans ?_)
  rw [← h.second_eq, ← h.scale_eq, ← h.sqrt_scale, Finset.smul_sum]
  simp only [smul_smul]
  rfl

section Cover

variable {C : ProjectiveCover planeBasis (𝓡 4) ProjectivePlane} {k : C.Index} {x : ProjectivePlane}
  {hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4} {v : EuclideanSpace ℝ (Fin 4)}
  {c : Fin 4 → ℝ}

/-- A tangent vector of the plane from the derivative of the unit vector of a lift. -/
private theorem eq_sum_gauge (hk : x ∈ C.source k) {a : ℂ} (h : C.pointDeriv k x v =
    ∑ j, c j • C.lift k x (planeBasis.vec j) + a • C.lift k x planeBasis.point) :
    v = ∑ j, c j • (C.toMetricFrame hE).gauge k j x := by
  have hi := ProjectiveCover.isInvertible_coframe hE hk
  refine hi.injective (funext fun m => ?_)
  have h1 (j : Fin 4) : C.coframe k x ((C.toMetricFrame hE).gauge k j x) = Pi.single j 1 := by
    rw [ProjectiveCover.gauge_toMetricFrame hk]
    exact apply_dualFrame hi j
  have h2 : C.coframe k x (∑ j, c j • (C.toMetricFrame hE).gauge k j x) =
      ∑ j, c j • (Pi.single j 1 : Fin 4 → ℝ) :=
    (map_sum (C.coframe k x) _ _).trans (Finset.sum_congr rfl fun j _ =>
      (map_smul (C.coframe k x) _ _).trans (congrArg (c j • ·) (h1 j)))
  refine (ProjectiveCover.coframe_apply k x v m).trans (Eq.trans ?_ (congrFun h2 m).symm)
  rw [h, inner_add_right, inner_sum, inner_smul_right, (C.lift k x).inner_map_map,
    planeBasis.inner_vec_point, mul_zero, add_zero, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, (C.lift k x).inner_map_map]
  refine (RCLike.re_ofReal_mul _ _).trans ?_
  rw [planeBasis.re_inner_vec, Pi.smul_apply, Pi.single_apply, smul_eq_mul]

/-- The potential of the standard connection from the derivative of the unit vector of a lift. -/
private theorem sum_potential_eq (hk : x ∈ C.source k) {r : ℝ} (h : C.pointDeriv k x v =
    ∑ j, c j • C.lift k x (planeBasis.vec j) + (r * Complex.I) • C.lift k x planeBasis.point) :
    ∑ j, c j • ∑ m, (C.toMetricFrame hE).turn k x j m •
      (C.line hE).toQuaternionBundle.potential k m x = (r / 2) • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) := by
  have h1 (j : Fin 4) : ∑ m, (C.toMetricFrame hE).turn k x j m •
      (C.line hE).toQuaternionBundle.potential k m x =
        (C.rate ((C.toMetricFrame hE).gauge k) k j x / 2) • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) := by
    refine (Finset.sum_congr rfl fun m _ => (congrArg (_ • ·)
      (LineBundle.potential_toQuaternionBundle (C.line hE) k m x)).trans (smul_smul _ _ _)).trans ?_
    rw [ProjectiveCover.rate_gauge, Finset.sum_div, Finset.sum_smul]
    exact Finset.sum_congr rfl fun m _ => congrArg (· • _) (mul_div_assoc _ _ _).symm
  have h2 : ∑ j, c j * C.rate ((C.toMetricFrame hE).gauge k) k j x = r := by
    have h3 : C.pointDeriv k x v =
        ∑ j, c j • C.pointDeriv k x ((C.toMetricFrame hE).gauge k j x) := by
      conv_lhs => rw [eq_sum_gauge (hE := hE) hk h]
      exact (map_sum (C.pointDeriv k x) _ _).trans
        (Finset.sum_congr rfl fun j _ => map_smul (C.pointDeriv k x) _ _)
    have h4 := congrArg (fun w => Complex.im ⟪C.lift k x planeBasis.point, w⟫_ℂ) (h3.symm.trans h)
    simp only [inner_sum, inner_add_right, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
      LinearIsometryEquiv.inner_map_map, planeBasis.inner_point_vec, planeBasis.inner_point_point,
      Complex.im_sum] at h4
    refine (Finset.sum_congr rfl fun j _ => (Complex.im_ofReal_mul _ _).symm).trans (h4.trans ?_)
    simp
  refine (Finset.sum_congr rfl fun j _ => (congrArg (c j • ·) (h1 j)).trans
    (smul_smul _ _ _)).trans (Finset.sum_smul.symm.trans (congrArg (· • _) ?_))
  exact (Finset.sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm).trans
    ((Finset.sum_div _ _ _).symm.trans (congrArg (· / 2) h2))

end Cover

/-- **The frame of the coordinates** in the gauge. -/
theorem mfderiv_latitudeMap (ht : t ∈ Ioo 0 1) (hy : ‖y‖ < 1 / 8) (s : ℝ) (i : Fin 4) :
    mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 4) (latitudeMap t) (s, y) (tubeVec i) =
      √(latitudeScale t) • ∑ j, latitudeMatrix t y i j •
        latitudeFrame.gauge none j (latitudeMap t (s, y)) := by
  have h := eq_sum_gauge (hE := by simp) (latitudeMap_mem_source ht hy s)
    (exists_pointDeriv_eq ht hy s i)
  rw [h, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _

/-- **The potential of the standard connection** in the frame of the coordinates. -/
theorem potential_latitudeBundle (ht : t ∈ Ioo 0 1) (hy : ‖y‖ < 1 / 8) (s : ℝ) (i : Fin 4) :
    let x := latitudeMap t (s, y)
    √(latitudeScale t) • ∑ j, latitudeMatrix t y i j • ∑ m, latitudeFrame.turn none x j m •
      latitudeBundle.potential none m x = ![t - latitudeScale t * y 0, 0, latitudeScale t * y 2 / 2,
        -(latitudeScale t * y 1 / 2)] i • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) := by
  intro x
  have h := sum_potential_eq (hE := by simp) (latitudeMap_mem_source ht hy s)
    (exists_pointDeriv_eq ht hy s i)
  rw [Finset.smul_sum]
  refine (Finset.sum_congr rfl fun j _ => (mul_smul _ _ _).symm).trans (h.trans ?_)
  congr 1
  fin_cases i <;> simp [second]
  ring

end FurtherProofs.InstantonKnot
