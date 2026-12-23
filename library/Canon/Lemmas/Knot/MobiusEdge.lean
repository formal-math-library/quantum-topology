/-
The Möbius band of Euclidean space and its edge: the band is not a Seifert surface of its edge.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.SeifertNullHomologous
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Topology.WindingHom

/-!
# The Möbius band and its edge

The Möbius band of `ℝ³` with core the circle of radius `2` of the plane `x₂ = 0` and width `2`
is the set of the points

`((2 + s cos (θ / 2)) cos θ, (2 + s cos (θ / 2)) sin θ, s sin (θ / 2))`, `|s| ≤ 1`.

Its edge, the points with `s = ±1`, is the closed curve
`t ↦ ((2 + cos t) cos 2t, (2 + cos t) sin 2t, sin t)`, which runs twice around the axis `x₀ =
x₁ = 0` while the band runs around it once.

## Main results

* `Knot.mobiusEdge`: the edge as a knot; `Knot.mobiusBand`: the band.
* `Knot.isConnected_mobiusBand`, `Knot.isCompact_mobiusBand`: the band is connected and
  compact, and it contains its edge (`Knot.mobiusEdgeCurve_mem_mobiusBand`).
* `Knot.not_isSeifertSurface_mobiusBand`: the band is not a Seifert surface of its edge.  A knot
  is trivial in the abelianised fundamental group of the complement of every set that its
  Seifert surface misses; the band misses the axis, and the edge winds twice around the axis.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The edge of the Möbius band: the closed curve
`t ↦ ((2 + cos t) cos 2t, (2 + cos t) sin 2t, sin t)`. -/
def mobiusEdgeCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + Real.cos t) * Real.cos (2 * t), (2 + Real.cos t) * Real.sin (2 * t), Real.sin t]

/-- The edge of the Möbius band is a smooth curve. -/
theorem contDiff_mobiusEdgeCurve : ContDiff ℝ ∞ mobiusEdgeCurve := by
  rw [contDiff_euclidean]
  have c2 : ContDiff ℝ ∞ (fun t : ℝ => Real.cos (2 * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have s2 : ContDiff ℝ ∞ (fun t : ℝ => Real.sin (2 * t)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  intro i
  fin_cases i
  · exact (contDiff_const.add Real.contDiff_cos).mul c2
  · exact (contDiff_const.add Real.contDiff_cos).mul s2
  · exact Real.contDiff_sin

/-- The edge of the Möbius band has period `2π`. -/
theorem periodic_mobiusEdgeCurve : Function.Periodic mobiusEdgeCurve (2 * Real.pi) := by
  intro t
  have h2 : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  simp only [mobiusEdgeCurve, h2, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of the edge of the Möbius band. -/
theorem hasDerivAt_mobiusEdgeCurve (t : ℝ) : HasDerivAt mobiusEdgeCurve
    (!₂[-Real.sin t * Real.cos (2 * t) + (2 + Real.cos t) * (-(2 * Real.sin (2 * t))),
      -Real.sin t * Real.sin (2 * t) + (2 + Real.cos t) * (2 * Real.cos (2 * t)),
      Real.cos t] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact ((Real.hasDerivAt_cos t).const_add 2).mul (hasDerivAt_cos_mul 2 t)
  · exact ((Real.hasDerivAt_cos t).const_add 2).mul (hasDerivAt_sin_mul 2 t)
  · exact Real.hasDerivAt_sin t

/-- The velocity of the edge of the Möbius band vanishes nowhere: its horizontal part has
squared length `sin² t + 4 (2 + cos t)² > 0`. -/
theorem deriv_mobiusEdgeCurve_ne_zero (t : ℝ) : deriv mobiusEdgeCurve t ≠ 0 := by
  rw [(hasDerivAt_mobiusEdgeCurve t).deriv]
  intro h
  have h0 : -Real.sin t * Real.cos (2 * t) + (2 + Real.cos t) * (-(2 * Real.sin (2 * t))) = 0 :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : -Real.sin t * Real.sin (2 * t) + (2 + Real.cos t) * (2 * Real.cos (2 * t)) = 0 :=
    congrFun (congrArg WithLp.ofLp h) 1
  have hcs2 := Real.sin_sq_add_cos_sq (2 * t)
  have key : (-Real.sin t * Real.cos (2 * t) + (2 + Real.cos t) * (-(2 * Real.sin (2 * t)))) ^ 2
      + (-Real.sin t * Real.sin (2 * t) + (2 + Real.cos t) * (2 * Real.cos (2 * t))) ^ 2
      = (Real.sin t ^ 2 + 4 * (2 + Real.cos t) ^ 2)
        * (Real.sin (2 * t) ^ 2 + Real.cos (2 * t) ^ 2) := by ring
  rw [h0, h1, hcs2] at key
  have hpos : 0 < 2 + Real.cos t := by linarith [Real.neg_one_le_cos t]
  nlinarith [sq_nonneg (Real.sin t), sq_pos_of_pos hpos]

/-- The edge of the Möbius band is injective modulo its period: the distance to the axis gives
`cos t` and the height gives `sin t`. -/
theorem mobiusEdgeCurve_injective {s t : ℝ} (h : mobiusEdgeCurve s = mobiusEdgeCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : (2 + Real.cos s) * Real.cos (2 * s) = (2 + Real.cos t) * Real.cos (2 * t) :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (2 + Real.cos s) * Real.sin (2 * s) = (2 + Real.cos t) * Real.sin (2 * t) :=
    congrFun (congrArg WithLp.ofLp h) 1
  have h2 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 2
  have hps : 0 < 2 + Real.cos s := by linarith [Real.neg_one_le_cos s]
  have hpt : 0 < 2 + Real.cos t := by linarith [Real.neg_one_le_cos t]
  have hsq : (2 + Real.cos s) ^ 2 = (2 + Real.cos t) ^ 2 := by
    have e1 : (2 + Real.cos s) ^ 2 = ((2 + Real.cos s) * Real.cos (2 * s)) ^ 2
        + ((2 + Real.cos s) * Real.sin (2 * s)) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (2 * s); nlinarith
    have e2 : (2 + Real.cos t) ^ 2 = ((2 + Real.cos t) * Real.cos (2 * t)) ^ 2
        + ((2 + Real.cos t) * Real.sin (2 * t)) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (2 * t); nlinarith
    rw [e1, e2, h0, h1]
  have hr : 2 + Real.cos s = 2 + Real.cos t := by nlinarith
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) h2

/-- The edge of the Möbius band as a knot of `ℝ³`: the curve
`t ↦ ((2 + cos t) cos 2t, (2 + cos t) sin 2t, sin t)`. -/
def mobiusEdge : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => mobiusEdgeCurve) (fun _ => contDiff_mobiusEdgeCurve)
    (fun _ => periodic_mobiusEdgeCurve) (fun _ => deriv_mobiusEdgeCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, mobiusEdgeCurve_injective h⟩)

/-- The parametrization of the knot `mobiusEdge`. -/
theorem mobiusEdge_apply (t : ℝ) : mobiusEdge 0 t =
    !₂[(2 + Real.cos t) * Real.cos (2 * t), (2 + Real.cos t) * Real.sin (2 * t), Real.sin t] :=
  rfl

/-- The Möbius band of `ℝ³`: the points
`((2 + s cos (θ / 2)) cos θ, (2 + s cos (θ / 2)) sin θ, s sin (θ / 2))` with `|s| ≤ 1`. -/
def mobiusBand : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ θ s : ℝ, |s| ≤ 1 ∧ x = !₂[(2 + s * Real.cos (θ / 2)) * Real.cos θ,
    (2 + s * Real.cos (θ / 2)) * Real.sin θ, s * Real.sin (θ / 2)]}

/-- The edge lies in the band: it is the set of its points with `s = 1`. -/
theorem mobiusEdgeCurve_mem_mobiusBand (t : ℝ) : mobiusEdgeCurve t ∈ mobiusBand := by
  refine ⟨2 * t, 1, by simp, ?_⟩
  have h : 2 * t / 2 = t := by ring
  rw [h, one_mul, one_mul]
  rfl

/-- The points of the band are at distance at least one from the axis `x₀ = x₁ = 0`. -/
theorem one_le_sq_add_sq_of_mem_mobiusBand {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ mobiusBand) :
    1 ≤ x 0 ^ 2 + x 1 ^ 2 := by
  obtain ⟨θ, s, hs, rfl⟩ := hx
  have h1 : ∀ a b c : ℝ, (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
      (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = a ^ 2 + b ^ 2 := fun a b c => rfl
  have h2 : |s * Real.cos (θ / 2)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ hs (abs_nonneg _) (Real.abs_cos_le_one _)
  have h3 := abs_le.1 h2
  have h4 : ((2 + s * Real.cos (θ / 2)) * Real.cos θ) ^ 2 +
      ((2 + s * Real.cos (θ / 2)) * Real.sin θ) ^ 2 = (2 + s * Real.cos (θ / 2)) ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  rw [h1, h4]
  nlinarith [h3.1, h3.2]

/-- The band is the image of the strip `|s| ≤ 1` of the plane of the parameters `(θ, s)`. -/
theorem mobiusBand_eq_image : mobiusBand =
    (fun p : ℝ × ℝ => (!₂[(2 + p.2 * Real.cos (p.1 / 2)) * Real.cos p.1,
      (2 + p.2 * Real.cos (p.1 / 2)) * Real.sin p.1, p.2 * Real.sin (p.1 / 2)] :
        EuclideanSpace ℝ (Fin 3))) '' (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨θ, s, hs, rfl⟩
    exact ⟨(θ, s), ⟨Set.mem_univ _, abs_le.1 hs⟩, rfl⟩
  · rintro ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩
    exact ⟨θ, s, abs_le.2 hs, rfl⟩

/-- The parametrization of the band is continuous. -/
theorem continuous_mobiusParam : Continuous fun p : ℝ × ℝ =>
    (!₂[(2 + p.2 * Real.cos (p.1 / 2)) * Real.cos p.1,
      (2 + p.2 * Real.cos (p.1 / 2)) * Real.sin p.1, p.2 * Real.sin (p.1 / 2)] :
        EuclideanSpace ℝ (Fin 3)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · show Continuous fun p : ℝ × ℝ => (2 + p.2 * Real.cos (p.1 / 2)) * Real.cos p.1
    fun_prop
  · show Continuous fun p : ℝ × ℝ => (2 + p.2 * Real.cos (p.1 / 2)) * Real.sin p.1
    fun_prop
  · show Continuous fun p : ℝ × ℝ => p.2 * Real.sin (p.1 / 2)
    fun_prop

/-- The Möbius band is connected. -/
theorem isConnected_mobiusBand : IsConnected mobiusBand := by
  rw [mobiusBand_eq_image]
  have hc : IsConnected (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) :=
    ⟨⟨(0, 0), Set.mem_univ _, by norm_num⟩, isPreconnected_univ.prod isPreconnected_Icc⟩
  exact hc.image _ continuous_mobiusParam.continuousOn

/-- The Möbius band is compact: it is the image of the rectangle `0 ≤ θ ≤ 4π`, `|s| ≤ 1`. -/
theorem isCompact_mobiusBand : IsCompact mobiusBand := by
  have h : mobiusBand = (fun p : ℝ × ℝ => (!₂[(2 + p.2 * Real.cos (p.1 / 2)) * Real.cos p.1,
      (2 + p.2 * Real.cos (p.1 / 2)) * Real.sin p.1, p.2 * Real.sin (p.1 / 2)] :
        EuclideanSpace ℝ (Fin 3))) '' (Set.Icc 0 (4 * Real.pi) ×ˢ Set.Icc (-1 : ℝ) 1) := by
    ext x
    constructor
    · rintro ⟨θ, s, hs, rfl⟩
      have hpos : (0 : ℝ) < 4 * Real.pi := by positivity
      obtain ⟨θ', hθ', k, hk⟩ : ∃ θ' ∈ Set.Icc 0 (4 * Real.pi), ∃ k : ℤ,
          θ = θ' + k * (4 * Real.pi) := by
        have hmem := toIcoMod_mem_Ico hpos 0 θ
        rw [zero_add] at hmem
        refine ⟨toIcoMod hpos 0 θ, ⟨hmem.1, hmem.2.le⟩, toIcoDiv hpos 0 θ, ?_⟩
        have := toIcoMod_add_toIcoDiv_zsmul hpos 0 θ
        rw [zsmul_eq_mul] at this
        exact this.symm
      subst hk
      refine ⟨(θ', s), ⟨hθ', abs_le.1 hs⟩, ?_⟩
      have e1 : θ' + k * (4 * Real.pi) = θ' + (2 * k : ℤ) * (2 * Real.pi) := by
        push_cast
        ring
      have e2 : (θ' + k * (4 * Real.pi)) / 2 = θ' / 2 + k * (2 * Real.pi) := by ring
      rw [e2, e1, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    · rintro ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩
      exact ⟨θ, s, abs_le.2 hs, rfl⟩
  rw [h]
  exact (isCompact_Icc.prod isCompact_Icc).image continuous_mobiusParam

open FundamentalGroup in
/-- **The Möbius band is not a Seifert surface of its edge.**  A knot is trivial in the
abelianised fundamental group of the complement of every set that one of its Seifert surfaces
misses.  The band misses the axis `x₀ = x₁ = 0`, and along the edge the logarithm of
`x₀ + i x₁` changes by `4πi`: the edge winds twice around the axis. -/
theorem not_isSeifertSurface_mobiusBand : ¬ IsSeifertSurface mobiusEdge mobiusBand := by
  intro hF
  have hdisj : Disjoint mobiusBand {x : EuclideanSpace ℝ (Fin 3) | x 0 = 0 ∧ x 1 = 0} :=
    Set.disjoint_left.2 fun x hx hxA => by
      have h := one_le_sq_add_sq_of_mem_mobiusBand hx
      rw [hxA.1, hxA.2] at h
      norm_num at h
  have hmem : ∀ t, mobiusEdgeCurve t ∈ {x : EuclideanSpace ℝ (Fin 3) | x 0 = 0 ∧ x 1 = 0}ᶜ :=
    fun t hA => Set.disjoint_left.1 hdisj (mobiusEdgeCurve_mem_mobiusBand t) hA
  let ℓ : Path (⟨mobiusEdgeCurve 0, hmem 0⟩ :
      ↥({x : EuclideanSpace ℝ (Fin 3) | x 0 = 0 ∧ x 1 = 0}ᶜ)) ⟨mobiusEdgeCurve 0, hmem 0⟩ :=
    { toFun := fun t => ⟨mobiusEdgeCurve (2 * Real.pi * t), hmem _⟩
      continuous_toFun := Continuous.subtype_mk
        (contDiff_mobiusEdgeCurve.continuous.comp (by fun_prop)) _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by
        have h := periodic_mobiusEdgeCurve 0
        rw [zero_add] at h
        simpa using h) }
  have h1 := hF.abelianization_knot_eq_one hdisj ℓ fun t => rfl
  let f : ↥({x : EuclideanSpace ℝ (Fin 3) | x 0 = 0 ∧ x 1 = 0}ᶜ) → ℂ :=
    fun x => ⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩
  have hf : Continuous f := by
    have h0 : Continuous fun x : ↥({x : EuclideanSpace ℝ (Fin 3) | x 0 = 0 ∧ x 1 = 0}ᶜ) =>
        (x : EuclideanSpace ℝ (Fin 3)) 0 := by fun_prop
    have h1 : Continuous fun x : ↥({x : EuclideanSpace ℝ (Fin 3) | x 0 = 0 ∧ x 1 = 0}ᶜ) =>
        (x : EuclideanSpace ℝ (Fin 3)) 1 := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp (h0.prodMk h1)
  have h0 : ∀ x, f x ≠ 0 := fun x hx =>
    x.2 ⟨congrArg Complex.re hx, congrArg Complex.im hx⟩
  let φ : FundamentalGroup ↥({x : EuclideanSpace ℝ (Fin 3) | x 0 = 0 ∧ x 1 = 0}ᶜ)
      ⟨mobiusEdgeCurve 0, hmem 0⟩ →* Multiplicative ℂ :=
    { toFun := fun g => Complex.windingHom f hf h0 _ (MulOpposite.op g)
      map_one' := map_one _
      map_mul' := fun a b => by rw [MulOpposite.op_mul, map_mul, mul_comm] }
  have h2 : φ (fromPath (Path.Homotopic.Quotient.mk ℓ)) = 1 := by
    have h := congrArg (Abelianization.lift φ) h1
    rwa [Abelianization.lift_apply_of, map_one] at h
  have h3 : φ (fromPath (Path.Homotopic.Quotient.mk ℓ)) =
      Multiplicative.ofAdd (Complex.pathLogChange f ℓ) := rfl
  have hpos : ∀ t : unitInterval, 0 < 2 + Real.cos (2 * Real.pi * t) := fun t => by
    linarith [Real.neg_one_le_cos (2 * Real.pi * t)]
  have key : ∀ r θ : ℝ, (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) =
      ⟨r * Real.cos θ, r * Real.sin θ⟩ := fun r θ => by
    apply Complex.ext <;>
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_im]
  have hL : Continuous fun t : unitInterval =>
      ((Real.log (2 + Real.cos (2 * Real.pi * t)) : ℝ) : ℂ) +
        ((4 * Real.pi * t : ℝ) : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp
      (Continuous.log (by fun_prop) fun t => (hpos t).ne')).add
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)
  have h4 : Complex.pathLogChange f ℓ = 4 * Real.pi * Complex.I := by
    refine (Complex.logChange_eq (γ := fun t => f (ℓ t)) hL fun t => ?_).trans ?_
    · rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hpos t), Complex.exp_mul_I, key]
      have e : 4 * Real.pi * (t : ℝ) = 2 * (2 * Real.pi * t) := by ring
      rw [e]
      rfl
    · have e1 : ((1 : unitInterval) : ℝ) = 1 := rfl
      have e0 : ((0 : unitInterval) : ℝ) = 0 := rfl
      rw [e1, e0, mul_one, mul_zero, Real.cos_two_pi, Real.cos_zero, mul_zero]
      push_cast
      ring
  rw [h3, h4] at h2
  have h5 : (4 * Real.pi * Complex.I : ℂ) = 0 := h2
  have h6 := congrArg Complex.im h5
  simp [Real.pi_ne_zero] at h6

end Knot
