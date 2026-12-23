/-
The opposite of a twist along a knot and the twist that undoes it.
-/
import Canon.Lemmas.FurtherTheory.ChargeChern.ParallelTwist
import Canon.Lemmas.FurtherTheory.ChargeChern.SolidTorus

/-!
# Twists along a knot and its reverse

Let the field `v` be the field `u` twisted along a knot in the interior of a manifold which may
have boundary tori.  Some field opposite to `v` is a field opposite to `u` twisted along the knot
run backwards, and up to homotopy `u` is `v` twisted along the knot run backwards.

## Main results

* `FurtherTheory.IsEulerChernClass.IsTwist.exists_conj`: the opposite of a twist.
* `FurtherTheory.IsEulerChernClass.IsTwist.exists_back`: the twist that undoes a twist.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter SmoothEulerStructure Manifold3.ZeroSurgery FurtherTheory.ChargeChern

noncomputable section

namespace FurtherTheory.IsEulerChernClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {V : ℝ × ℂ → M}
  {u v : ∀ x : M, TangentSpace I x}

/-- The solid torus of the knot run backwards, thinner by the factor `c`. -/
theorem IsSolidTorus.back (hV : IsSolidTorus I V) {c : ℝ} (hc : 0 < c) :
    IsSolidTorus I fun p => V (-p.1, c • p.2) := by
  let L : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
    (ContinuousLinearEquiv.neg ℝ).prodCongr
      (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne'))
  refine ⟨fun p => (L.toDiffeomorph.isLocalDiffeomorph p).comp I M (hV.1 (L p)), fun p q => ?_⟩
  rw [hV.2]
  refine and_congr (smul_right_injective ℂ hc.ne').eq_iff ⟨?_, ?_⟩ <;> rintro ⟨k, hk⟩ <;>
    exact ⟨-k, by push_cast; linarith⟩

/-- The differential of the solid torus of the knot run backwards. -/
theorem IsSolidTorus.mfderiv_back (hV : IsSolidTorus I V) (c : ℝ) (p a : ℝ × ℂ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) I (fun p : ℝ × ℂ => V (-p.1, c • p.2)) p a : E) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) I V (-p.1, c • p.2) (-a.1, c • a.2) := by
  let L : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (-ContinuousLinearMap.fst ℝ ℝ ℂ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℂ)
  have h : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) I (fun p : ℝ × ℂ => V (-p.1, c • p.2)) p
      ((mfderiv 𝓘(ℝ, ℝ × ℂ) I V (-p.1, c • p.2)).comp L) :=
    ((hV.contMDiff (-p.1, c • p.2)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      L.hasMFDerivAt
  rw [h.mfderiv]
  rfl

/-- The twisted field in the coordinates of the solid torus, written without a quotient. -/
theorem IsTwist.apply_eq (h : IsTwist V u v) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1) :
    v (V p) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (twistCoords p.2) := by
  rw [twistCoords_eq]
  exact (h.2.1 p.1 p.2 hp).2

/-- The coordinates of a twist do not vanish. -/
private theorem twistCoords_ne_zero (q : ℂ) : twistCoords q ≠ 0 := by
  intro h
  rw [twistCoords_eq] at h
  have hc := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  simp only [Prod.fst_zero, Prod.snd_zero, mul_eq_zero, Complex.ofReal_eq_zero,
    div_eq_zero_iff] at hc hs
  rcases hs with (hs | hs) | hs
  · simpa [hc, hs] using Real.sin_sq_add_cos_sq (Real.pi * ‖q‖)
  · simp [hs] at hc
  · simp [hs] at hc

/-! ### The opposite of a twist -/

section Opposite

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [TopologicalSpace.MetrizableSpace M]

/-- The class of any field opposite to `u` is the opposite of the class of `u`. -/
theorem conj_mk_eq [HasTorusBoundary I M] (hu : IsRelativeVectorField I u)
    (h : IsOppositeField I u v) (hv : IsRelativeVectorField I v) :
    (SmoothEulerStructure.mk u hu).conj = SmoothEulerStructure.mk v hv :=
  Quotient.sound ((Classical.choose_spec (exists_isOppositeField hu)).homologous h
    (Homologous.of_isRelativeVectorField hu))

/-- **The opposite of a twist** is the twist, along the knot run backwards, of the opposite. -/
theorem IsTwist.exists_conj [HasTorusBoundary I M] (h : IsTwist V u v)
    (hu : IsRelativeVectorField I u) (hv : IsRelativeVectorField I v) :
    ∃ (u' v' : ∀ x : M, TangentSpace I x) (hu' : IsRelativeVectorField I u')
      (hv' : IsRelativeVectorField I v'),
      (SmoothEulerStructure.mk u hu).conj = SmoothEulerStructure.mk u' hu' ∧
      (SmoothEulerStructure.mk v hv).conj = SmoothEulerStructure.mk v' hv' ∧
      IsTwist (fun p => V (-p.1, (1 : ℝ) • p.2)) u' v' := by
  have hV := h.1
  obtain ⟨u₀, w, G, hw, hG, hne, h01, hb⟩ := exists_isOppositeField hu
  -- the field is turned at the boundary only
  have hK : IsClosed (V '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1)) :=
    ((isCompact_Icc.prod (isCompact_closedBall 0 1)).image hV.continuous).isClosed
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_continuous_zero_one_of_isClosed hK
    (ModelWithCorners.isClosed_boundary (I := I) (M := M) (n := 1) one_ne_zero)
    (disjoint_left.2 fun x hx hxb => by
      obtain ⟨p, -, rfl⟩ := hx
      exact hV.notMem_boundary p hxb)
  have hχV : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → χ (V p) = 0 := fun p hp => hχ0 (hV.mem_image hp)
  have hmul : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, t * χ x ∈ Icc (0 : ℝ) 1 := fun t ht x =>
    ⟨mul_nonneg ht.1 (hχI x).1, mul_le_one₀ ht.2 (hχI x).1 (hχI x).2⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hoffb : ∀ x ∈ I.boundary M, v x = u x := fun x hx =>
    h.2.2 x fun p _ e => hV.notMem_boundary p (e ▸ hx)
  let F : ℝ → ∀ x : M, TangentSpace I x := fun t x => G (t * χ x) x
  have hF : ContinuousOn (fun z : ℝ × M => (⟨z.2, F z.1 z.2⟩ : TangentBundle I M))
      (Icc 0 1 ×ˢ univ) :=
    hG.comp (f := fun z : ℝ × M => (z.1 * χ z.2, z.2)) (by fun_prop)
      fun z hz => ⟨hmul _ hz.1 _, mem_univ _⟩
  have hFV : ∀ t p, ‖p.2‖ ≤ 1 → F t (V p) = -u (V p) := fun t p hp => by
    show G (t * χ (V p)) (V p) = _
    rw [hχV p hp, mul_zero, (h01 _).1]
  have hu₁ : IsOppositeField I u (F 1) := by
    refine ⟨w, F, hw, hF, fun t ht x => hne _ (hmul t ht x) x, fun x => ⟨?_, rfl⟩,
      fun t ht x hx => ?_⟩
    · show G (0 * χ x) x = _
      rw [zero_mul, (h01 x).1]
    · show G (t * χ x) x = _
      rw [hχ1 hx, Pi.one_apply, mul_one, hb t ht x hx]
  have hru := hu₁.isRelativeVectorField hu
  -- the opposite of the twist, as yet turned the other way round in the discs
  let K : ℝ → ∀ x : M, TangentSpace I x := fun t x => F t x + (u x - v x)
  have hKV : ∀ t p, ‖p.2‖ ≤ 1 → K t (V p) = -v (V p) := fun t p hp => by
    show F t (V p) + (u (V p) - v (V p)) = _
    rw [hFV t p hp]
    abel
  have hKoff : ∀ t x, (∀ p, ‖p.2‖ ≤ 1 → V p ≠ x) → K t x = F t x := fun t x hx => by
    show F t x + (u x - v x) = _
    rw [h.2.2 x hx, sub_self, add_zero]
  have hv₁ : IsOppositeField I v (K 1) := by
    refine ⟨w, K, hw, ?_, fun t ht x h0 => ?_, fun x => ⟨?_, rfl⟩, fun t ht x hx => ?_⟩
    · have h2 := Manifold.continuous_tangent_smul_add_smul (p := fun x : M => x)
        hu.1 hv.1 (continuous_const (y := (1 : ℝ))) (continuous_const (y := (-1 : ℝ)))
      have h3 := Manifold.continuousOn_tangent_smul_add_smul (p := fun z : ℝ × M => z.2) hF
        (h2.comp continuous_snd).continuousOn (continuousOn_const (c := (1 : ℝ)))
        (continuousOn_const (c := (1 : ℝ)))
      refine h3.congr fun z _ => congrArg (Bundle.TotalSpace.mk z.2) ?_
      simp [K, sub_eq_add_neg]
    · by_cases hx : ∀ p, ‖p.2‖ ≤ 1 → V p ≠ x
      · exact hne _ (hmul t ht x) x ((hKoff t x hx).symm.trans h0)
      · push Not at hx
        obtain ⟨p, hp, rfl⟩ := hx
        exact hv.2.1 _ (neg_eq_zero.1 ((hKV t p hp).symm.trans h0))
    · show G (0 * χ x) x + (u x - v x) = _
      rw [zero_mul, (h01 x).1]
      abel
    · rw [hKoff t x fun p _ e => hV.notMem_boundary p (e ▸ hx), hoffb x hx]
      show G (t * χ x) x = _
      rw [hχ1 hx, Pi.one_apply, mul_one, hb t ht x hx]
  have hrv := hv₁.isRelativeVectorField hv
  -- the half turn of the discs
  let g : ℝ × ℝ × ℂ → ℝ × ℂ := fun q => (-Real.cos (Real.pi * ‖q.2.2‖),
    -(Complex.exp ((Real.pi * q.1 : ℝ) * Complex.I) *
      (((Real.pi * Real.sinc (Real.pi * ‖q.2.2‖) : ℝ) : ℂ) * q.2.2)))
  have hr : Continuous fun q : ℝ × ℝ × ℂ => ‖q.2.2‖ := by fun_prop
  have hg : Continuous g := by
    refine ((Real.continuous_cos.comp (continuous_const.mul hr)).neg).prodMk
      (Continuous.neg (Continuous.mul (by fun_prop) ((Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul hr)))).mul ?_)))
    fun_prop
  have hstart : ∀ (s : ℝ) (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → g (s, p) = -twistCoords p.2 →
      mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (g (s, p)) = K 1 (V p) := fun s p hp e => by
    rw [e, hKV 1 p hp, h.apply_eq hp]
    exact map_neg (mfderiv 𝓘(ℝ, ℝ × ℂ) I V p) _
  obtain ⟨v', hv', hhom, hin, hoff⟩ := hV.exists_homologous hrv hg (fun _ _ _ => rfl)
    (fun s p hp => hstart s p hp.le (by
      rw [twistCoords_eq, hp]
      simp [g, hp, Real.sinc_of_ne_zero Real.pi_ne_zero]))
    (fun p hp => hstart 0 p hp (by simp [g, twistCoords]))
    fun s _ p _ h0 => twistCoords_ne_zero p.2 (Prod.ext (neg_eq_zero.1 (congrArg Prod.fst h0))
      ((mul_eq_zero.1 (neg_eq_zero.1 (congrArg Prod.snd h0))).resolve_left
        (Complex.exp_ne_zero _)))
  refine ⟨F 1, v', hru, hv', conj_mk_eq hu hu₁ hru,
    (conj_mk_eq hv hv₁ hrv).trans (Quotient.sound hhom), hV.back one_pos,
    fun t z hz => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [hFV 1 (-t, (1 : ℝ) • z) (by simpa using hz),
      (h.2.1 (-t) ((1 : ℝ) • z) (by simpa using hz)).1]
    refine Eq.trans ?_ (hV.mfderiv_back 1 (t, z) (-1, 0)).symm
    refine (map_neg (mfderiv 𝓘(ℝ, ℝ × ℂ) I V (-t, (1 : ℝ) • z)) _).symm.trans ?_
    congr 1
    show (-((-1 : ℝ), (0 : ℂ)) : ℝ × ℂ) = (-(-1), (1 : ℝ) • 0)
    simp
  · refine (hin (-t, (1 : ℝ) • z) (by simpa using hz)).trans
      (Eq.trans ?_ (hV.mfderiv_back 1 (t, z) _).symm)
    congr 1
    have h2 := congrArg Prod.snd (twistCoords_eq z)
    simp only at h2
    refine Prod.ext (by simp [g]) ?_
    rw [← h2]
    simp [g, twistCoords]
  · have hx' : ∀ p, ‖p.2‖ ≤ 1 → V p ≠ x := fun p hp e =>
      hx (-p.1, p.2) hp (by simpa using e)
    rw [hoff x hx', hKoff 1 x hx']

end Opposite

/-! ### The twist that undoes a twist -/

/-- The factor of the radius which is `2` on the inner half of the solid torus. -/
private def innerFactor (r : ℝ) : ℝ := (max r (1 / 2))⁻¹

/-- The factor of the radius which vanishes on the inner half of the solid torus. -/
private def outerFactor (r : ℝ) : ℝ := max 0 (2 * r - 1) * (max r (1 / 2))⁻¹

/-- The axial coordinate of a field twisted twice. -/
private def backAxial (r : ℝ) : ℝ :=
  -Real.cos (Real.pi * (innerFactor r * r)) * Real.cos (Real.pi * (outerFactor r * r))

/-- The radial coordinate of a field twisted twice, divided by the radius. -/
private def backRadial (r : ℝ) : ℝ :=
  Real.pi * (1 / 2 * innerFactor r * Real.sinc (Real.pi * (innerFactor r * r)) +
    outerFactor r * Real.sinc (Real.pi * (outerFactor r * r)))

private theorem continuous_innerFactor : Continuous innerFactor :=
  (continuous_id.max continuous_const).inv₀ fun r =>
    (lt_of_lt_of_le (by norm_num) (le_max_right r _)).ne'

private theorem continuous_outerFactor : Continuous outerFactor :=
  (continuous_const.max (by fun_prop)).mul continuous_innerFactor

private theorem continuous_backAxial : Continuous backAxial :=
  (Real.continuous_cos.comp (continuous_const.mul
    (continuous_innerFactor.mul continuous_id))).neg.mul
    (Real.continuous_cos.comp (continuous_const.mul (continuous_outerFactor.mul continuous_id)))

private theorem continuous_backRadial : Continuous backRadial :=
  continuous_const.mul (((continuous_const.mul continuous_innerFactor).mul
    (Real.continuous_sinc.comp (continuous_const.mul
      (continuous_innerFactor.mul continuous_id)))).add (continuous_outerFactor.mul
    (Real.continuous_sinc.comp (continuous_const.mul (continuous_outerFactor.mul continuous_id)))))

private theorem factors_of_le {r : ℝ} (hr : r ≤ 1 / 2) : innerFactor r = 2 ∧ outerFactor r = 0 := by
  rw [innerFactor, outerFactor, max_eq_right hr, max_eq_left (by linarith)]
  norm_num

private theorem factors_of_ge {r : ℝ} (hr : 1 / 2 ≤ r) :
    innerFactor r * r = 1 ∧ outerFactor r * r = 2 * r - 1 := by
  have h0 : r ≠ 0 := by linarith
  rw [innerFactor, outerFactor, max_eq_left hr, max_eq_right (by linarith)]
  exact ⟨inv_mul_cancel₀ h0, by field_simp⟩

private theorem back_of_le {r : ℝ} (hr : r ≤ 1 / 2) :
    backAxial r = -Real.cos (Real.pi * (2 * r)) ∧
      backRadial r = Real.pi * Real.sinc (Real.pi * (2 * r)) := by
  obtain ⟨h1, h2⟩ := factors_of_le hr
  rw [backAxial, backRadial, h1, h2]
  constructor
  · simp
  · ring

private theorem back_of_ge {r : ℝ} (hr : 1 / 2 ≤ r) :
    backAxial r = Real.cos (Real.pi * (outerFactor r * r)) ∧
      backRadial r = Real.pi * (outerFactor r * Real.sinc (Real.pi * (outerFactor r * r))) := by
  obtain ⟨h1, -⟩ := factors_of_ge hr
  rw [backAxial, backRadial, h1, mul_one]
  simp [Real.sinc_of_ne_zero Real.pi_ne_zero]

private theorem pi_mul_sinc_mul (c : ℝ) :
    Real.pi * Real.sinc (Real.pi * c) * c = Real.sin (Real.pi * c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hc)]
    field_simp

private theorem sinc_nonneg {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : 0 ≤ Real.sinc (Real.pi * c) := by
  rcases h0.eq_or_lt with rfl | hc
  · simp
  · rw [Real.sinc_of_ne_zero (mul_pos Real.pi_pos hc).ne']
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (mul_le_of_le_one_right Real.pi_pos.le h1)) (by positivity)

private theorem backRadial_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 ≤ backRadial r := by
  rcases le_total r (1 / 2) with hr | hr
  · rw [(back_of_le hr).2]
    exact mul_nonneg Real.pi_pos.le (sinc_nonneg (by linarith) (by linarith))
  · obtain ⟨-, h2⟩ := factors_of_ge hr
    have h3 : 0 ≤ outerFactor r := by
      rw [outerFactor]
      positivity
    rw [(back_of_ge hr).2, h2]
    exact mul_nonneg Real.pi_pos.le
      (mul_nonneg h3 (sinc_nonneg (by linarith) (by linarith)))

/-- The two coordinates do not vanish together. -/
private theorem back_ne_zero {r : ℝ} (h : backRadial r * r = 0) : backAxial r ≠ 0 := by
  intro h0
  rcases le_total r (1 / 2) with hr | hr
  · rw [(back_of_le hr).1, neg_eq_zero] at h0
    rw [(back_of_le hr).2] at h
    have h1 := pi_mul_sinc_mul (2 * r)
    have h2 : Real.sin (Real.pi * (2 * r)) = 0 := by
      rw [← h1]
      linear_combination 2 * h
    simpa [h0, h2] using Real.sin_sq_add_cos_sq (Real.pi * (2 * r))
  · rw [(back_of_ge hr).1] at h0
    rw [(back_of_ge hr).2] at h
    have h1 := pi_mul_sinc_mul (outerFactor r * r)
    have h2 : Real.sin (Real.pi * (outerFactor r * r)) = 0 := by
      rw [← h1]
      linear_combination h
    simpa [h0, h2] using Real.sin_sq_add_cos_sq (Real.pi * (outerFactor r * r))

private theorem continuous_twistCoords : Continuous twistCoords :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_norm)).prodMk
    ((Complex.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_sinc.comp (continuous_const.mul continuous_norm)))).mul continuous_id)

private theorem twistCoords_smul {c : ℝ} (hc : 0 ≤ c) (w : ℂ) :
    twistCoords (c • w) = (Real.cos (Real.pi * (c * ‖w‖)),
      ((Real.pi * (c * Real.sinc (Real.pi * (c * ‖w‖))) : ℝ) : ℂ) * w) := by
  rw [twistCoords, norm_smul, Real.norm_of_nonneg hc, Complex.real_smul]
  refine Prod.ext rfl ?_
  dsimp only
  push_cast
  ring

/-- **The coordinates of the twist that undoes a twist.**  In the solid torus the fields with the
coordinates `twistCoords` and `(-1, 0)` move, fixed on the boundary torus, to two fields which agree
off the inner half; there they are the straight field and its twist for the knot run backwards. -/
theorem exists_backCoords :
    ∃ g₁ g₂ : ℝ × ℂ → ℝ × ℂ, Continuous g₁ ∧ Continuous g₂ ∧
      (∀ s w, ‖w‖ = 1 ∨ s = 0 ∧ ‖w‖ ≤ 1 → g₁ (s, w) = twistCoords w ∧ g₂ (s, w) = (-1, 0)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ w, ‖w‖ ≤ 1 → g₁ (s, w) ≠ 0 ∧ g₂ (s, w) ≠ 0) ∧
      (∀ w, ‖w‖ ≤ 1 → g₁ (1, (1 / 2 : ℝ) • w) = (1, 0) ∧
        g₂ (1, (1 / 2 : ℝ) • w) = (-(twistCoords w).1, (1 / 2 : ℝ) • (twistCoords w).2)) ∧
      ∀ w, 1 / 2 ≤ ‖w‖ → g₁ (1, w) = g₂ (1, w) := by
  have hone := factors_of_ge (r := 1) (by norm_num)
  have hone' := back_of_ge (r := 1) (by norm_num)
  have hout : outerFactor 1 = 1 := by linarith [hone.2]
  have hax : backAxial 1 = -1 := by rw [hone'.1, hout]; simp
  have hrad : backRadial 1 = 0 := by
    rw [hone'.2, hout]; simp [Real.sinc_of_ne_zero Real.pi_ne_zero]
  have hnn : ∀ r, 0 ≤ outerFactor r := fun r => by rw [outerFactor]; positivity
  have hr : Continuous fun q : ℝ × ℂ => ‖q.2‖ := by fun_prop
  have hhalf : ∀ w : ℂ, ‖(1 / 2 : ℝ) • w‖ = ‖w‖ / 2 := fun w => by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  refine ⟨fun q => twistCoords ((1 - q.1 + q.1 * outerFactor ‖q.2‖) • q.2),
    fun q => (-(1 - q.1) + q.1 * backAxial ‖q.2‖,
      ((q.1 * backRadial ‖q.2‖ + q.1 * (1 - q.1) * (1 - ‖q.2‖) : ℝ) : ℂ) * q.2),
    continuous_twistCoords.comp (((continuous_const.sub continuous_fst).add
      (continuous_fst.mul (continuous_outerFactor.comp hr))).smul (by fun_prop)),
    Continuous.prodMk ?_ (Continuous.mul (Complex.continuous_ofReal.comp ?_) (by fun_prop)),
    ?_, fun s hs w hw => ⟨twistCoords_ne_zero _, fun h0 => ?_⟩, fun w hw => ⟨?_, ?_⟩,
    fun w hw => ?_⟩
  · exact (by fun_prop : Continuous fun q : ℝ × ℂ => -(1 - q.1)).add
      (continuous_fst.mul (continuous_backAxial.comp hr))
  · exact (continuous_fst.mul (continuous_backRadial.comp hr)).add (by fun_prop)
  · rintro s w (hw | ⟨rfl, hw⟩)
    · simp only [hw, hout, hax, hrad]
      exact ⟨by simp, Prod.ext (by ring) (by simp)⟩
    · simp
  · have h1 : -(1 - s) + s * backAxial ‖w‖ = 0 := congrArg Prod.fst h0
    have h2 : ((s * backRadial ‖w‖ + s * (1 - s) * (1 - ‖w‖) : ℝ) : ℂ) * w = 0 :=
      congrArg Prod.snd h0
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [norm_zero, (back_of_le (by norm_num)).1] at h1
      simp only [mul_zero, Real.cos_zero] at h1
      linarith
    have hr : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have h3 := Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hw0)
    have h4 : 0 ≤ s * backRadial ‖w‖ := mul_nonneg hs.1 (backRadial_nonneg hr.le hw)
    have h5 : 0 ≤ s * (1 - s) * (1 - ‖w‖) :=
      mul_nonneg (mul_nonneg hs.1 (by linarith [hs.2])) (by linarith)
    have h6 : s * backRadial ‖w‖ = 0 := by linarith
    have h7 : s * (1 - s) * (1 - ‖w‖) = 0 := by linarith
    have hs0 : s ≠ 0 := fun e => by
      rw [e] at h1
      norm_num at h1
    have hb0 := (mul_eq_zero.1 h6).resolve_left hs0
    rcases mul_eq_zero.1 h7 with h8 | h8
    · have hs1 : s = 1 := by linarith [(mul_eq_zero.1 h8).resolve_left hs0]
      rw [hs1] at h1
      exact back_ne_zero (r := ‖w‖) (by rw [hb0, zero_mul]) (by linarith)
    · rw [show ‖w‖ = 1 by linarith, hax] at h1
      linarith
  · simp only
    rw [hhalf, (factors_of_le (by linarith)).2]
    exact Prod.ext (by simp [twistCoords]) (by simp [twistCoords])
  · simp only
    rw [hhalf, (back_of_le (by linarith)).1, (back_of_le (by linarith)).2]
    have h2 : 2 * (‖w‖ / 2) = ‖w‖ := by ring
    rw [h2]
    refine Prod.ext (by simp [twistCoords]) ?_
    simp only [twistCoords, Complex.real_smul]
    push_cast
    ring
  · simp only [sub_self, zero_add, one_mul, neg_zero, zero_mul, add_zero, mul_zero]
    rw [twistCoords_smul (hnn _), (back_of_ge hw).1, (back_of_ge hw).2]

/-- **A twist is undone**, up to homotopy, by the twist along the knot run backwards. -/
theorem IsTwist.exists_back [IsManifold I ∞ M] [T2Space M] (h : IsTwist V u v)
    (hu : IsRelativeVectorField I u) (hv : IsRelativeVectorField I v) :
    ∃ u' v' : ∀ x : M, TangentSpace I x, IsRelativeVectorField I u' ∧
      IsRelativeVectorField I v' ∧ Homologous I v u' ∧ Homologous I u v' ∧
      IsTwist (fun p => V (-p.1, (1 / 2 : ℝ) • p.2)) u' v' := by
  have hV := h.1
  have hsu : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → u (V p) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (-1, 0) :=
    fun p hp => (h.2.1 p.1 p.2 hp).1
  obtain ⟨g₁, g₂, hg₁, hg₂, h0, hne, hhalf, hout⟩ := exists_backCoords
  -- the twisted field, made straight in the inner half of the solid torus
  obtain ⟨u', hu', hhom₁, hin₁, hoff₁⟩ := hV.exists_homologous (g := fun q => g₁ (q.1, q.2.2)) hv
    (hg₁.comp (by fun_prop)) (fun _ _ _ => rfl)
    (fun s p hp => by rw [h.apply_eq hp.le, (h0 s p.2 (Or.inl hp)).1])
    (fun p hp => by rw [h.apply_eq hp, (h0 0 p.2 (Or.inr ⟨rfl, hp⟩)).1])
    fun s hs p hp => (hne s hs p.2 hp).1
  -- the field twisted twice
  obtain ⟨v', hv', hhom₂, hin₂, hoff₂⟩ := hV.exists_homologous (g := fun q => g₂ (q.1, q.2.2)) hu
    (hg₂.comp (by fun_prop)) (fun _ _ _ => rfl)
    (fun s p hp => by rw [hsu p hp.le, (h0 s p.2 (Or.inl hp)).2])
    (fun p hp => by rw [hsu p hp, (h0 0 p.2 (Or.inr ⟨rfl, hp⟩)).2])
    fun s hs p hp => (hne s hs p.2 hp).2
  have hle : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖(1 / 2 : ℝ) • w‖ ≤ 1 := fun w hw => by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  refine ⟨u', v', hu', hv', hhom₁, hhom₂, hV.back (by norm_num), fun t w hw => ⟨?_, ?_⟩,
    fun x hx => ?_⟩
  · refine (hin₁ (-t, (1 / 2 : ℝ) • w) (hle w hw)).trans
      (Eq.trans ?_ (hV.mfderiv_back (1 / 2) (t, w) (-1, 0)).symm)
    rw [(hhalf w hw).1]
    simp
  · refine (hin₂ (-t, (1 / 2 : ℝ) • w) (hle w hw)).trans
      (Eq.trans ?_ (hV.mfderiv_back (1 / 2) (t, w) _).symm)
    rw [(hhalf w hw).2, twistCoords_eq]
  · by_cases hxV : ∀ p, ‖p.2‖ ≤ 1 → V p ≠ x
    · rw [hoff₂ x hxV, hoff₁ x hxV, h.2.2 x hxV]
    · push Not at hxV
      obtain ⟨p, hp, rfl⟩ := hxV
      refine (hin₂ p hp).trans (Eq.trans ?_ (hin₁ p hp).symm)
      rw [hout p.2]
      by_contra! hlt
      refine hx (-p.1, (2 : ℝ) • p.2) ?_ ?_
      · rw [norm_smul, Real.norm_two]
        linarith
      · simp

end FurtherTheory.IsEulerChernClass
