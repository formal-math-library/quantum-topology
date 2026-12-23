/-
The cap: a link cobordism from the empty link to the round unknot.
-/
import Canon.Lemmas.Knot.Cobordism.Examples
import Canon.Lemmas.Knot.PLPath
import Canon.Lemmas.Knot.PlaneDisc

/-!
# The cap

The cap is the surface of revolution `x₂ = 0`, `x₀² + x₁² = ρ t` of `ℝ³ × ℝ`, where the profile
`ρ` is `4 (t - 1 / 2)` for `t ≤ 11 / 20` and `1` for `t ≥ 3 / 5`.  Below the time `1 / 2` it has
no point, at the time `1 / 2` a single point, its apex, and after it a round circle, which is the
unit circle from the time `3 / 5` on.  It is a link cobordism from the empty link to the round
unknot: a disc.

## Main definitions

* `Knot.capProfile`: the profile `ρ`.
* `Knot.capCobordism`: the cap as a link cobordism from `Knot.unlink 0` to `Knot.unknot`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-! ### The profile -/

/-- The profile of the cap: the square of the radius of its level at the time `t`.  It is
`4 (t - 1 / 2)` for `t ≤ 11 / 20` and `1` for `t ≥ 3 / 5`. -/
def capProfile (t : ℝ) : ℝ :=
  4 * (t - 1 / 2) * (1 - Real.smoothTransition (20 * t - 11)) + Real.smoothTransition (20 * t - 11)

theorem contDiff_capProfile : ContDiff ℝ ∞ capProfile := by
  unfold capProfile
  have h : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (20 * t - 11) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  fun_prop

theorem capProfile_of_le {t : ℝ} (ht : t ≤ 11 / 20) : capProfile t = 4 * (t - 1 / 2) := by
  rw [capProfile, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem capProfile_of_ge {t : ℝ} (ht : 3 / 5 ≤ t) : capProfile t = 1 := by
  rw [capProfile, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem capProfile_neg {t : ℝ} (ht : t < 1 / 2) : capProfile t < 0 := by
  rw [capProfile_of_le (by linarith)]
  linarith

theorem capProfile_pos {t : ℝ} (ht : 1 / 2 < t) : 0 < capProfile t := by
  have h0 := Real.smoothTransition.nonneg (20 * t - 11)
  have h1 := Real.smoothTransition.le_one (20 * t - 11)
  unfold capProfile
  rcases le_or_gt (4 * (t - 1 / 2)) 1 with h | h
  · nlinarith
  · nlinarith

theorem capProfile_le_two {t : ℝ} (ht : t ≤ 1) : capProfile t ≤ 2 := by
  have h0 := Real.smoothTransition.nonneg (20 * t - 11)
  have h1 := Real.smoothTransition.le_one (20 * t - 11)
  unfold capProfile
  nlinarith

/-! ### The surface and its orientation -/

/-- The velocity of the plane circle is its quarter turn. -/
theorem deriv_unknotCurve (θ : ℝ) : deriv unknotCurve θ = quarterTurn (unknotCurve θ) := by
  rw [(hasDerivAt_unknotCurve θ).deriv]
  simp [quarterTurn, unknotCurve]

/-- The quarter turn about the vertical axis commutes with the multiplication by a real. -/
theorem quarterTurn_smul (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    quarterTurn (a • x) = a • quarterTurn x := by
  ext i
  fin_cases i <;> simp [quarterTurn]

/-- The cap: the points `(x, t)` with `x₂ = 0` and `x₀² + x₁² = ρ t`. -/
def capCarrier : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {p | p.1 2 = 0 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 = capProfile p.2}

/-- The pair of fields of forms that orients the cap: `(dx₁, dx₀)` up to the time `27 / 50`, and
after it the pair `(x₀ dx₁ - x₁ dx₀, dt)` of a collar. -/
def capCoframe (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
  if p.2 ≤ 27 / 50 then
    ((EuclideanSpace.proj (1 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ),
      (EuclideanSpace.proj (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))
  else collarCoframe (quarterTurn p.1)

theorem isClosed_capCarrier : IsClosed capCarrier := by
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 1 :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst
  have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_fst
  exact (isClosed_eq h2 continuous_const).inter
    (isClosed_eq ((h0.pow 2).add (h1.pow 2)) (contDiff_capProfile.continuous.comp continuous_snd))

/-! ### The parametrization near the apex -/

/-- The parametrization `(u, v) ↦ (u, v, 0, 1 / 2 + (u² + v²) / 4)` of the cap near its apex. -/
def capApexMap (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (q.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      q.2 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ),
    1 / 2 + (q.1 ^ 2 + q.2 ^ 2) / 4)

theorem capApexMap_fst_zero (q : ℝ × ℝ) : (capApexMap q).1 0 = q.1 := by simp [capApexMap]

theorem capApexMap_fst_one (q : ℝ × ℝ) : (capApexMap q).1 1 = q.2 := by simp [capApexMap]

theorem capApexMap_fst_two (q : ℝ × ℝ) : (capApexMap q).1 2 = 0 := by simp [capApexMap]

theorem capApexMap_snd (q : ℝ × ℝ) : (capApexMap q).2 = 1 / 2 + (q.1 ^ 2 + q.2 ^ 2) / 4 := rfl

theorem contDiff_capApexMap : ContDiff ℝ ∞ capApexMap := by
  unfold capApexMap
  fun_prop

theorem fderiv_capApexMap_one_zero (q : ℝ × ℝ) :
    fderiv ℝ capApexMap q (1, 0) = (EuclideanSpace.single (0 : Fin 3) (1 : ℝ), q.1 / 2) := by
  obtain ⟨u, v⟩ := q
  have hφ : HasFDerivAt capApexMap (fderiv ℝ capApexMap (u, v)) (u, v) :=
    (contDiff_capApexMap.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hγ : HasDerivAt (fun s : ℝ => (s, v)) ((1 : ℝ), (0 : ℝ)) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
  have h1 := hφ.comp_hasDerivAt u hγ
  have h2 : HasDerivAt (fun s : ℝ => capApexMap (s, v))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ), u / 2) u := by
    unfold capApexMap
    refine HasDerivAt.prodMk ?_ ?_
    · simpa using
        ((hasDerivAt_id u).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add_const
          (v • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    · have h3 := ((((hasDerivAt_id' u).pow 2).add_const (v ^ 2)).div_const 4).const_add (1 / 2)
      convert h3 using 1
      norm_num
      ring
  exact h1.unique h2

theorem fderiv_capApexMap_zero_one (q : ℝ × ℝ) :
    fderiv ℝ capApexMap q (0, 1) = (EuclideanSpace.single (1 : Fin 3) (1 : ℝ), q.2 / 2) := by
  obtain ⟨u, v⟩ := q
  have hφ : HasFDerivAt capApexMap (fderiv ℝ capApexMap (u, v)) (u, v) :=
    (contDiff_capApexMap.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hγ : HasDerivAt (fun s : ℝ => (u, s)) ((0 : ℝ), (1 : ℝ)) v :=
    (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
  have h1 := hφ.comp_hasDerivAt v hγ
  have h2 : HasDerivAt (fun s : ℝ => capApexMap (u, s))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ), v / 2) v := by
    unfold capApexMap
    refine HasDerivAt.prodMk ?_ ?_
    · simpa using
        ((hasDerivAt_id v).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add
          (u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    · have h3 := ((((hasDerivAt_id' v).pow 2).const_add (u ^ 2)).div_const 4).const_add (1 / 2)
      convert h3 using 1
      norm_num
      ring
  exact h1.unique h2

/-- A point of `ℝ³` with vanishing last coordinate is given by its first two coordinates. -/
theorem eq_of_apply_two_eq_zero {x : EuclideanSpace ℝ (Fin 3)} (h : x 2 = 0) :
    x 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      x 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = x := by
  ext i
  fin_cases i <;> simp [h]

/-- The parametrization of the cap near its apex, with its two parameters exchanged, is a positive
parametrization on the open disc of radius `1 / √5`: its image is the part of the cap before the
time `11 / 20`. -/
theorem isPositiveChart_capApexMap :
    IsPositiveChart capCarrier capCoframe (Prod.swap ⁻¹' {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1 / 5})
      (capApexMap ∘ Prod.swap) := by
  have hopen : IsOpen {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1 / 5} :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  refine isPositiveChart_comp_swap hopen contDiff_capApexMap.contDiffOn ?_ ?_ ?_
  · intro q _ q' _ h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 0) h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 1) h
    simp only [capApexMap_fst_zero, capApexMap_fst_one] at h0 h1
    exact Prod.ext h0 h1
  · intro V' hV' hV'o
    have hc : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1 0, p.1 1) :=
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst).prodMk
        ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst)
    refine ⟨{p | p.2 < 11 / 20} ∩ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1 0, p.1 1)) ⁻¹' V',
      (isOpen_lt continuous_snd continuous_const).inter (hV'o.preimage hc), ?_⟩
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' : q.1 ^ 2 + q.2 ^ 2 < 1 / 5 := hV' hq
      have ht : (capApexMap q).2 < 11 / 20 := by
        rw [capApexMap_snd]
        linarith
      refine ⟨⟨capApexMap_fst_two q, ?_⟩, ht, ?_⟩
      · rw [capApexMap_fst_zero, capApexMap_fst_one, capProfile_of_le ht.le, capApexMap_snd]
        ring
      · show ((capApexMap q).1 0, (capApexMap q).1 1) ∈ V'
        rw [capApexMap_fst_zero, capApexMap_fst_one]
        exact hq
    · rintro ⟨⟨h2, hρ⟩, ht, hp⟩
      have ht' : p.2 < 11 / 20 := ht
      rw [capProfile_of_le ht'.le] at hρ
      refine ⟨(p.1 0, p.1 1), hp, Prod.ext (eq_of_apply_two_eq_zero h2) ?_⟩
      show 1 / 2 + (p.1 0 ^ 2 + p.1 1 ^ 2) / 4 = p.2
      rw [hρ]
      ring
  · intro q hq
    have hq' : q.1 ^ 2 + q.2 ^ 2 < 1 / 5 := hq
    rw [fderiv_capApexMap_one_zero, fderiv_capApexMap_zero_one, capCoframe]
    split_ifs with h
    · simp [wedge]
    · have hpos : 0 < q.1 ^ 2 + q.2 ^ 2 := by
        rw [capApexMap_snd] at h
        linarith
      have h1 : wedge (collarCoframe (quarterTurn (capApexMap q).1))
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ), q.2 / 2)
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ), q.1 / 2) = (q.1 ^ 2 + q.2 ^ 2) / 2 := by
        simp [wedge, collarCoframe, quarterTurn, capApexMap, EuclideanSpace.inner_single_right]
        ring
      rw [h1]
      positivity

/-! ### The parametrization off the apex -/

/-- The parametrization `(t, θ) ↦ (√(ρ t) cos θ, √(ρ t) sin θ, 0, t)` of the cap off its apex. -/
def capSideMap (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (Real.sqrt (capProfile q.1) • unknotCurve q.2, q.1)

theorem capSideMap_snd (q : ℝ × ℝ) : (capSideMap q).2 = q.1 := rfl

theorem capSideMap_fst_zero (q : ℝ × ℝ) :
    (capSideMap q).1 0 = Real.sqrt (capProfile q.1) * Real.cos q.2 := by
  simp [capSideMap, unknotCurve]

theorem capSideMap_fst_one (q : ℝ × ℝ) :
    (capSideMap q).1 1 = Real.sqrt (capProfile q.1) * Real.sin q.2 := by
  simp [capSideMap, unknotCurve]

theorem capSideMap_fst_two (q : ℝ × ℝ) : (capSideMap q).1 2 = 0 := by
  simp [capSideMap, unknotCurve]

theorem capSideMap_mem {q : ℝ × ℝ} (hq : 1 / 2 < q.1) : capSideMap q ∈ capCarrier := by
  refine ⟨capSideMap_fst_two q, ?_⟩
  rw [capSideMap_fst_zero, capSideMap_fst_one, capSideMap_snd]
  have h1 := Real.sq_sqrt (capProfile_pos hq).le
  have h2 := Real.cos_sq_add_sin_sq q.2
  linear_combination Real.sqrt (capProfile q.1) ^ 2 * h2 + h1

theorem contDiffOn_capSideMap : ContDiffOn ℝ ∞ capSideMap {q : ℝ × ℝ | 1 / 2 < q.1} := by
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Real.sqrt (capProfile q.1))
      {q : ℝ × ℝ | 1 / 2 < q.1} :=
    (contDiff_capProfile.comp contDiff_fst).contDiffOn.sqrt fun q hq => (capProfile_pos hq).ne'
  exact (h1.smul (contDiff_unknotCurve.comp contDiff_snd).contDiffOn).prodMk
    contDiff_fst.contDiffOn

theorem differentiableAt_capSideMap {q : ℝ × ℝ} (hq : 1 / 2 < q.1) :
    DifferentiableAt ℝ capSideMap q :=
  (contDiffOn_capSideMap.differentiableOn (by simp) q hq).differentiableAt
    ((isOpen_lt continuous_const continuous_fst).mem_nhds hq)

theorem fderiv_capSideMap_snd {q : ℝ × ℝ} (hq : 1 / 2 < q.1) (v : ℝ × ℝ) :
    (fderiv ℝ capSideMap q v).2 = v.1 := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (capSideMap q).2)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp (fderiv ℝ capSideMap q)) q :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp q
      (differentiableAt_capSideMap hq).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => (capSideMap q).2) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst
  exact DFunLike.congr_fun (h1.unique h2) v

theorem fderiv_capSideMap_zero_one {q : ℝ × ℝ} (hq : 1 / 2 < q.1) :
    fderiv ℝ capSideMap q (0, 1) =
      (Real.sqrt (capProfile q.1) • deriv unknotCurve q.2, 0) := by
  obtain ⟨t, θ⟩ := q
  have hγ : HasDerivAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ)) θ :=
    (hasDerivAt_const θ t).prodMk (hasDerivAt_id θ)
  have h1 := (differentiableAt_capSideMap hq).hasFDerivAt.comp_hasDerivAt θ hγ
  have h3 : HasDerivAt (fun s : ℝ => Real.sqrt (capProfile t) • unknotCurve s)
      (Real.sqrt (capProfile t) • deriv unknotCurve θ) θ :=
    (contDiff_unknotCurve.differentiable (by simp) θ).hasDerivAt.const_smul
      (Real.sqrt (capProfile t))
  have h2 : HasDerivAt (fun s : ℝ => capSideMap (t, s))
      (Real.sqrt (capProfile t) • deriv unknotCurve θ, (0 : ℝ)) θ :=
    h3.prodMk (hasDerivAt_const θ t)
  exact h1.unique h2

/-- The parametrization of the cap off its apex, with its two parameters exchanged, is a positive
parametrization on the product of an open interval of angles of length `π` and the times after
`27 / 50`. -/
theorem isPositiveChart_capSideMap (θ₀ : ℝ) :
    IsPositiveChart capCarrier capCoframe
      (Prod.swap ⁻¹' (Set.Ioi (27 / 50) ×ˢ Set.Ioo (θ₀ - Real.pi / 2) (θ₀ + Real.pi / 2)))
      (capSideMap ∘ Prod.swap) := by
  have hsub : Set.Ioi (27 / 50 : ℝ) ×ˢ Set.Ioo (θ₀ - Real.pi / 2) (θ₀ + Real.pi / 2) ⊆
      {q : ℝ × ℝ | 1 / 2 < q.1} := fun q hq => by
    have : (27 / 50 : ℝ) < q.1 := hq.1
    show 1 / 2 < q.1
    linarith
  refine isPositiveChart_comp_swap (isOpen_Ioi.prod isOpen_Ioo) (contDiffOn_capSideMap.mono hsub)
    ?_ ?_ ?_
  · intro q hq q' hq' h
    have ht : q.1 = q'.1 := congrArg Prod.snd h
    have hr : 0 < Real.sqrt (capProfile q.1) := Real.sqrt_pos.2 (capProfile_pos (hsub hq))
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 0) h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 1) h
    simp only [capSideMap_fst_zero, capSideMap_fst_one, ← ht] at h0 h1
    have hθ : q.2 = q'.2 := by
      refine angle_eq_of_cos_eq_of_sin_eq ?_ (mul_left_cancel₀ hr.ne' h0)
        (mul_left_cancel₀ hr.ne' h1)
      have a1 := hq.2.1
      have a2 := hq.2.2
      have b1 := hq'.2.1
      have b2 := hq'.2.2
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    exact Prod.ext ht hθ
  · intro V' hV' hV'o
    set ψ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ × ℝ := fun p =>
      (p.2, θ₀ + Real.arcsin ((p.1 1 * Real.cos θ₀ - p.1 0 * Real.sin θ₀) /
        Real.sqrt (capProfile p.2))) with hψ
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 0 :=
      (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 1 :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst
    have hU₁ : IsOpen {p : EuclideanSpace ℝ (Fin 3) × ℝ | 27 / 50 < p.2 ∧
        0 < p.1 0 * Real.cos θ₀ + p.1 1 * Real.sin θ₀} :=
      (isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_const ((h0.mul continuous_const).add (h1.mul continuous_const)))
    have hψc : ContinuousOn ψ {p : EuclideanSpace ℝ (Fin 3) × ℝ | 27 / 50 < p.2 ∧
        0 < p.1 0 * Real.cos θ₀ + p.1 1 * Real.sin θ₀} := by
      refine continuous_snd.continuousOn.prodMk (continuousOn_const.add
        (Real.continuous_arcsin.comp_continuousOn (ContinuousOn.div
          ((h1.mul continuous_const).sub (h0.mul continuous_const)).continuousOn
          (Real.continuous_sqrt.comp
            (contDiff_capProfile.continuous.comp continuous_snd)).continuousOn ?_)))
      intro p hp
      have : (27 / 50 : ℝ) < p.2 := hp.1
      exact (Real.sqrt_pos.2 (capProfile_pos (by linarith))).ne'
    refine ⟨_, hψc.isOpen_inter_preimage hU₁ hV'o, ?_⟩
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqV := hV' hq
      have hr : 0 < Real.sqrt (capProfile q.1) := Real.sqrt_pos.2 (capProfile_pos (hsub hqV))
      obtain ⟨k1, k2⟩ := arcsin_cos_sin_sub (θ := q.2) (θ₀ := θ₀)
        (abs_lt.2 ⟨by linarith [hqV.2.1], by linarith [hqV.2.2]⟩)
      refine ⟨capSideMap_mem (hsub hqV), ⟨hqV.1, ?_⟩, ?_⟩
      · rw [capSideMap_fst_zero, capSideMap_fst_one]
        nlinarith
      · show ψ (capSideMap q) ∈ V'
        have : ψ (capSideMap q) = q := by
          rw [hψ]
          simp only [capSideMap_fst_zero, capSideMap_fst_one, capSideMap_snd]
          refine Prod.ext rfl ?_
          have harg : (Real.sqrt (capProfile q.1) * Real.sin q.2 * Real.cos θ₀ -
              Real.sqrt (capProfile q.1) * Real.cos q.2 * Real.sin θ₀) /
                Real.sqrt (capProfile q.1) =
              Real.sin q.2 * Real.cos θ₀ - Real.cos q.2 * Real.sin θ₀ := by
            field_simp
          show θ₀ + Real.arcsin _ = q.2
          rw [harg]
          exact k2
        rw [this]
        exact hq
    · rintro ⟨⟨h2, hρ⟩, ⟨ht, hpos⟩, hp⟩
      have ht' : (27 / 50 : ℝ) < p.2 := ht
      have hρpos : 0 < capProfile p.2 := capProfile_pos (by linarith)
      have hr : 0 < Real.sqrt (capProfile p.2) := Real.sqrt_pos.2 hρpos
      have hr2 := Real.sq_sqrt hρpos.le
      set r := Real.sqrt (capProfile p.2) with hrdef
      have hxy : (p.1 0 / r) ^ 2 + (p.1 1 / r) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, hρ, hr2]
        exact div_self hρpos.ne'
      have hpos' : 0 < p.1 0 / r * Real.cos θ₀ + p.1 1 / r * Real.sin θ₀ := by
        have : p.1 0 / r * Real.cos θ₀ + p.1 1 / r * Real.sin θ₀ =
            (p.1 0 * Real.cos θ₀ + p.1 1 * Real.sin θ₀) / r := by ring
        rw [this]
        exact div_pos hpos hr
      obtain ⟨k1, k2, -⟩ := cos_sin_add_arcsin hxy hpos'
      have harg : p.1 1 / r * Real.cos θ₀ - p.1 0 / r * Real.sin θ₀ =
          (p.1 1 * Real.cos θ₀ - p.1 0 * Real.sin θ₀) / r := by ring
      rw [harg] at k1 k2
      refine ⟨ψ p, hp, ?_⟩
      refine Prod.ext ?_ rfl
      show Real.sqrt (capProfile p.2) • unknotCurve (θ₀ + Real.arcsin
        ((p.1 1 * Real.cos θ₀ - p.1 0 * Real.sin θ₀) / Real.sqrt (capProfile p.2))) = p.1
      ext i
      fin_cases i
      · simp only [unknotCurve, Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
        show r * Real.cos _ = p.1 0
        rw [k1]
        field_simp
      · simp only [unknotCurve, Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
        show r * Real.sin _ = p.1 1
        rw [k2]
        field_simp
      · simp [unknotCurve, h2]
  · intro q hq
    have hq1 : 1 / 2 < q.1 := hsub hq
    have hq2 : ¬ (capSideMap q).2 ≤ 27 / 50 := by
      rw [capSideMap_snd]
      exact not_le.2 hq.1
    have hr : 0 < Real.sqrt (capProfile q.1) := Real.sqrt_pos.2 (capProfile_pos hq1)
    have ha : (fderiv ℝ capSideMap q (1, 0)).2 = 1 := fderiv_capSideMap_snd hq1 _
    rw [capCoframe, if_neg hq2, fderiv_capSideMap_zero_one hq1, collarCoframe_eq]
    have hw : quarterTurn (capSideMap q).1 =
        Real.sqrt (capProfile q.1) • deriv unknotCurve q.2 := by
      rw [deriv_unknotCurve]
      exact quarterTurn_smul _ _
    rw [hw]
    simp only [wedge, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.coe_fst', innerSL_apply_apply, ha, mul_one,
      mul_zero, sub_zero]
    refine real_inner_self_pos.2 (smul_ne_zero hr.ne' (deriv_unknotCurve_ne_zero q.2))

/-! ### The cobordism -/

/-- Every point of the cap lies in a positive parametrization. -/
theorem exists_isPositiveChart_capCarrier {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p ∈ capCarrier) :
    ∃ V φ, IsPositiveChart capCarrier capCoframe V φ ∧ p ∈ φ '' V := by
  obtain ⟨h2, hρ⟩ := hp
  rcases lt_or_ge p.2 (11 / 20) with ht | ht
  · refine ⟨_, _, isPositiveChart_capApexMap, (p.1 1, p.1 0), ?_, ?_⟩
    · show p.1 0 ^ 2 + p.1 1 ^ 2 < 1 / 5
      rw [hρ, capProfile_of_le ht.le]
      linarith
    · refine Prod.ext (eq_of_apply_two_eq_zero h2) ?_
      show 1 / 2 + (p.1 0 ^ 2 + p.1 1 ^ 2) / 4 = p.2
      rw [hρ, capProfile_of_le ht.le]
      ring
  · have hρpos : 0 < capProfile p.2 := capProfile_pos (by linarith)
    have hr : 0 < Real.sqrt (capProfile p.2) := Real.sqrt_pos.2 hρpos
    have hr2 := Real.sq_sqrt hρpos.le
    set r := Real.sqrt (capProfile p.2) with hrdef
    have hxy : (p.1 0 / r) ^ 2 + (p.1 1 / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, hρ, hr2]
      exact div_self hρpos.ne'
    obtain ⟨θ₀, -, hpos⟩ := exists_cos_sin_pos hxy
    obtain ⟨k1, k2, k3⟩ := cos_sin_add_arcsin hxy hpos
    obtain ⟨a, b⟩ := abs_lt.1 k3
    refine ⟨_, _, isPositiveChart_capSideMap θ₀,
      (θ₀ + Real.arcsin (p.1 1 / r * Real.cos θ₀ - p.1 0 / r * Real.sin θ₀), p.2),
      ⟨?_, ?_, ?_⟩, ?_⟩
    · show (27 / 50 : ℝ) < p.2
      linarith
    · show θ₀ - Real.pi / 2 <
        θ₀ + Real.arcsin (p.1 1 / r * Real.cos θ₀ - p.1 0 / r * Real.sin θ₀)
      linarith
    · show θ₀ + Real.arcsin (p.1 1 / r * Real.cos θ₀ - p.1 0 / r * Real.sin θ₀) <
        θ₀ + Real.pi / 2
      linarith
    · refine Prod.ext ?_ rfl
      show Real.sqrt (capProfile p.2) • unknotCurve (θ₀ + Real.arcsin
        (p.1 1 / r * Real.cos θ₀ - p.1 0 / r * Real.sin θ₀)) = p.1
      ext i
      fin_cases i
      · simp only [unknotCurve, Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
        show r * Real.cos _ = p.1 0
        rw [k1]
        field_simp
      · simp only [unknotCurve, Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
        show r * Real.sin _ = p.1 1
        rw [k2]
        field_simp
      · simp [unknotCurve, h2]

/-- The part of the cap between the times `0` and `1` is compact. -/
theorem isCompact_capCarrier_inter :
    IsCompact (capCarrier ∩ {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
    (isClosed_capCarrier.inter ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))) ?_
  rintro p ⟨⟨h2, hρ⟩, h0, h1⟩
  refine ⟨?_, h0, h1⟩
  rw [mem_closedBall_zero_iff]
  have hn : ‖p.1‖ ^ 2 = p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  have hle := capProfile_le_two h1
  rw [h2, hρ] at hn
  by_contra hcon
  nlinarith [norm_nonneg p.1, not_le.1 hcon]

/-- The cap, a link cobordism from the empty link to the round unknot: the surface `x₂ = 0`,
`x₀² + x₁² = ρ t`, a disc whose only point at the time `1 / 2` is its apex and whose level at
the times after `3 / 5` is the unit circle. -/
def capCobordism : LinkCobordism (unlink 0) unknot where
  carrier := capCarrier
  coframe := capCoframe
  exists_chart' := fun _ hp => exists_isPositiveChart_capCarrier hp
  isCompact' := isCompact_capCarrier_inter
  bottom' := ⟨1 / 2, by norm_num, fun t ht =>
    ⟨fun x => ⟨fun hx => by
      have h : x 0 ^ 2 + x 1 ^ 2 = capProfile t := hx.2
      have hneg := capProfile_neg ht
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)],
      fun hx => (notMem_carrier_of_fin_zero _ x hx).elim⟩, fun i => i.elim0⟩⟩
  top' := ⟨2 / 5, by norm_num, fun t ht =>
    ⟨fun x => by
      have h1 : capProfile t = 1 := capProfile_of_ge (by linarith)
      rw [mem_carrier_unknot_iff, and_comm]
      show (x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile t) ↔ _
      rw [h1], fun i s => by
      show capCoframe (unknotCurve s, t) = collarCoframe (deriv unknotCurve s)
      rw [capCoframe, if_neg (not_le.2 (show (27 / 50 : ℝ) < t by linarith)), deriv_unknotCurve]⟩⟩

end Knot
