/-
The distance of the gauge orbits of translates near the wall.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.OrbitDistance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.NearestTranslate

/-!
# The distance of translates

Near the wall the anti-self-dual connections are translates of small forms in the slice through the
reducible connection.  The vectors of the translates, up to periods, and the forms, up to constant
rotations, depend continuously on the gauge orbits, with one bound for all of them.

## Main results

* `FurtherProofs.InstantonKnot.shiftForm_shiftForm`: translations one after the other.
* `FurtherProofs.InstantonKnot.IsWallBound.exists_shiftForm_sub_le`: the distance of translates.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Metric Real
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open FlatTorus

/-- **Forms near a gauge orbit.**  A gauge transformation carries the sum of a connection and a form
to the sum of the transform and a form of the same size. -/
theorem QuaternionBundle.IsGaugeEquivalent.exists_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] {n : ℕ}
    {T : MetricFrame I M n} {F : QuaternionBundle T} {A B f : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : F.IsGaugeEquivalent A B) (hA : F.IsConnection A) (hf : F.IsConnection f) :
    ∃ f', F.IsConnection f' ∧ (∀ x, ‖f' x‖ = ‖f x‖) ∧
      F.IsGaugeEquivalent (fun x => A x + f x) fun x => B x + f' x := by
  obtain ⟨u, hu, rfl⟩ := h
  have h1 (x) : F.gaugeTransform u (fun x => A x + f x) x - F.gaugeTransform u A x =
      WithLp.toLp 2 fun i => (u x)⁻¹ * f x i * u x := by
    refine PiLp.ext fun i => ?_
    rw [PiLp.sub_apply, QuaternionBundle.gaugeTransform_apply,
      QuaternionBundle.gaugeTransform_apply, PiLp.add_apply]
    noncomm_ring
  refine ⟨fun x => F.gaugeTransform u (fun x => A x + f x) x - F.gaugeTransform u A x,
    ((hA.add hf).gaugeTransform hu).sub (hA.gaugeTransform hu), fun x => ?_, u, hu,
    funext fun x => (add_sub_cancel _ _).symm⟩
  refine (congrArg norm (h1 x)).trans ?_
  simp [PiLp.norm_eq_of_L2, hu.2 x]

section Shifts

variable {X : Type*} {r : ℝ} {σ τ : EuclideanSpace ℝ (Fin 2)}
  {a b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}

/-- Rotations one after the other. -/
theorem phaseForm_phaseForm (c d : Circle) (a : X → FormSpace) :
    phaseForm c (phaseForm d a) = phaseForm (c * d) a :=
  funext fun _ => PiLp.ext fun _ => lineTurn_lineTurn _ _ _

theorem phaseForm_one (a : X → FormSpace) : phaseForm 1 a = a := by
  funext x
  refine PiLp.ext fun i => ?_
  ext <;> simp [phaseForm, lineTurn_apply]

theorem phaseForm_sub (c : Circle) (a b : X → FormSpace) :
    phaseForm c (fun x => a x - b x) = fun x => phaseForm c a x - phaseForm c b x :=
  funext fun _ => PiLp.ext fun _ => map_sub (lineTurn c) _ _

theorem shiftForm_sub (τ : EuclideanSpace ℝ (Fin 2))
    (a b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace) :
    shiftForm τ (fun x => a x - b x) = fun x => shiftForm τ a x - shiftForm τ b x :=
  funext fun _ => PiLp.ext fun _ => map_sub (lineTurn _) _ _

/-- Translations commute with the constant rotations. -/
theorem shiftForm_phaseForm (c : Circle) :
    shiftForm τ (phaseForm c a) = phaseForm c (shiftForm τ a) := by
  funext x
  refine PiLp.ext fun i => ?_
  show lineTurn _ (lineTurn _ _) = lineTurn _ (lineTurn _ _)
  rw [lineTurn_lineTurn, lineTurn_lineTurn, mul_comm]

/-- **Translations one after the other** give a translation and a constant rotation. -/
theorem shiftForm_shiftForm : shiftForm σ (shiftForm τ a) =
    phaseForm (Circle.exp (-(2 * π * (σ 0 * τ 1)))) (shiftForm (σ + τ) a) := by
  funext x
  refine PiLp.ext fun i => ?_
  show lineTurn _ (lineTurn (shiftPhase τ (x.2 + proj σ)) (a (x.1, x.2 + proj σ + proj τ) i)) =
    lineTurn _ (lineTurn _ (a (x.1, x.2 + proj (σ + τ)) i))
  rw [lineTurn_lineTurn, lineTurn_lineTurn, shiftPhase_mul, proj_add, add_assoc x.2]

theorem shiftForm_zero : shiftForm 0 a = a := by
  have h (x) : shiftForm 0 a x = phaseForm 1 a x := by
    refine PiLp.ext fun i => ?_
    show lineTurn (shiftPhase 0 x.2) (a (x.1, x.2 + proj 0) i) = lineTurn 1 (a x i)
    rw [shiftPhase_zero, proj_zero, add_zero]
  rw [← phaseForm_one a]
  exact funext fun x => (congrArg (fun b => shiftForm 0 b x) (phaseForm_one a)).trans (h x)

/-- Translations keep the means. -/
theorem integral_imI_shiftForm (j : Fin 4) : ∫ x, (shiftForm τ a x j).imI ∂(wallMetric r).volume =
    ∫ x, (a x j).imI ∂(wallMetric r).volume :=
  (measurePreserving_wallShift r τ).integral_comp (wallShift τ).measurableEmbedding
    fun x => (a x j).imI

/-- The difference of two forms and that of their translates. -/
private theorem exists_phaseForm_eLpNorm_eq (ρ : EuclideanSpace ℝ (Fin 2)) (c : Circle)
    (ha : (wallLine r).toQuaternionBundle.IsConnection a)
    (hb : (wallLine r).toQuaternionBundle.IsConnection b) : ∃ d : Circle,
      eLpNorm (fun x => shiftForm ((2 : ℝ) • ρ) b x - phaseForm d a x) 2 (wallMetric r).volume =
        eLpNorm (fun x => shiftForm ρ b x - phaseForm c (shiftForm (-ρ) a) x) 2
          (wallMetric r).volume := by
  let d₁ := Circle.exp (-(2 * π * (ρ 0 * ρ 1)))
  let d₂ := Circle.exp (-(2 * π * (ρ 0 * (-ρ) 1)))
  have hD := (isConnection_shiftForm (τ := ρ) hb).sub
    (isConnection_phaseForm c (isConnection_shiftForm (τ := -ρ) ha))
  refine ⟨d₁⁻¹ * (c * d₂), ((eLpNorm_shiftForm r ρ
    hD.1.stronglyMeasurable.aestronglyMeasurable 2).symm.trans
      (eLpNorm_congr_norm_ae (.of_forall fun x => ?_))).symm⟩
  have h1 : shiftForm ρ (shiftForm ρ b - phaseForm c (shiftForm (-ρ) a)) =
      phaseForm d₁ fun x => shiftForm ((2 : ℝ) • ρ) b x - phaseForm (d₁⁻¹ * (c * d₂)) a x := by
    rw [phaseForm_sub]
    refine (shiftForm_sub ρ _ _).trans ?_
    rw [shiftForm_phaseForm, shiftForm_shiftForm, shiftForm_shiftForm, ← two_smul ℝ ρ,
      add_neg_cancel, shiftForm_zero, phaseForm_phaseForm]
    have h2 := phaseForm_phaseForm d₁ (d₁⁻¹ * (c * d₂)) a
    rw [mul_inv_cancel_left] at h2
    rw [← h2]
  exact (congrArg norm (congrFun h1 x)).trans (norm_phaseForm d₁ _ x)

/-- A translate and the harmonic form of the opposite vector. -/
private theorem wallTranslate_neg (r : ℝ) (ρ : EuclideanSpace ℝ (Fin 2))
    (a : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace) :
    wallTranslate r (-ρ) a = fun x => shiftForm (-ρ) a x -
      wallForm (exp r * √π * ρ 1, -(exp r * √π * ρ 0)) x := by
  refine funext fun x => PiLp.ext fun i => ?_
  show shiftForm (-ρ) a x i + _ = shiftForm (-ρ) a x i - _
  rw [sub_eq_add_neg]
  refine congrArg _ ((wallForm_apply _ x i).trans ?_)
  refine Eq.trans ?_ (congrArg Neg.neg (wallForm_apply _ x i)).symm
  rw [← neg_smul]
  refine congrArg (· • _) ?_
  fin_cases i <;> simp

/-- **The distance of two translates**, in a symmetric form. -/
private theorem exists_symmetric (hB : (wallLine r).toQuaternionBundle.IsConnection b)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    (hf : (wallLine r).toQuaternionBundle.IsConnection f)
    (h : (wallLine r).toQuaternionBundle.IsGaugeEquivalent (wallTranslate r τ a)
      fun x => wallTranslate r σ b x + f x) (κ : EuclideanSpace ℝ (Fin 2)) :
    ∃ f', (wallLine r).toQuaternionBundle.IsConnection f' ∧
      (∀ p : ℝ≥0∞, eLpNorm f' p (wallMetric r).volume = eLpNorm f p (wallMetric r).volume) ∧
      (wallLine r).toQuaternionBundle.IsGaugeEquivalent (wallTranslate r (κ + τ) a)
        fun x => wallTranslate r (κ + σ) b x + f' x := by
  have h1 := (isGaugeEquivalent_wallTranslate_add r κ τ a).trans
    (isGaugeEquivalent_wallTranslate (τ := κ) h)
  have h2 : wallTranslate r κ (fun x => wallTranslate r σ b x + f x) =
      fun x => wallTranslate r κ (wallTranslate r σ b) x + shiftForm κ f x := by
    refine funext fun x => PiLp.ext fun i => ?_
    show lineTurn _ (_ + _) + _ = lineTurn _ _ + _ + lineTurn _ _
    rw [map_add, add_right_comm]
    rfl
  have h3 := (isGaugeEquivalent_wallTranslate_add r κ σ b).symm.exists_add
    (isConnection_wallTranslate (isConnection_wallTranslate hB))
    (isConnection_shiftForm (τ := κ) hf)
  obtain ⟨f', hf', hn, h4⟩ := h3
  refine ⟨f', hf', fun p => ?_, (h2 ▸ h1).trans h4⟩
  exact (eLpNorm_congr_norm_ae (.of_forall hn)).trans
    (eLpNorm_shiftForm r κ hf.1.stronglyMeasurable.aestronglyMeasurable p)

/-- **The distance of two translates.**  If a gauge transformation carries a translate of a small
form in the slice near to another translate, then up to periods the vectors are near to each other,
and up to a constant rotation so are the forms. -/
theorem IsWallBound.exists_shiftForm_sub_le {K : ℝ≥0} (h : IsWallBound r K) (hr0 : 0 ≤ r)
    (hr : r ≤ 1) (ha : (wallLine r).toQuaternionBundle.IsConnection a)
    (hb : (wallLine r).toQuaternionBundle.IsConnection b)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    (hf : (wallLine r).toQuaternionBundle.IsConnection f)
    (hac : (wallLine r).toQuaternionBundle.IsCoclosed 0 a)
    (hbc : (wallLine r).toQuaternionBundle.IsCoclosed 0 b)
    (ha0 : ∀ j : Fin 4, 2 ≤ j → ∫ x, (a x j).imI ∂(wallMetric r).volume = 0)
    (hb0 : ∀ j : Fin 4, 2 ≤ j → ∫ x, (b x j).imI ∂(wallMetric r).volume = 0)
    (hab : (wallLine r).toQuaternionBundle.IsGaugeEquivalent (wallTranslate r τ a)
      fun x => wallTranslate r σ b x + f x)
    {ε : ℝ} (hε : 100000 * (K + 2) ^ 2 * ε ≤ 1)
    (h2 : (eLpNorm a 2 (wallMetric r).volume).toReal + (eLpNorm b 2 (wallMetric r).volume).toReal +
      (eLpNorm f 2 (wallMetric r).volume).toReal ≤ ε)
    (h4 : (eLpNorm a 4 (wallMetric r).volume).toReal + (eLpNorm b 4 (wallMetric r).volume).toReal +
      (eLpNorm f 4 (wallMetric r).volume).toReal ≤ ε) :
    ∃ (m : Fin 2 → ℤ) (κ : EuclideanSpace ℝ (Fin 2)) (c : Circle),
      (∀ i, σ i = τ i + 2 * m i + κ i) ∧
      (∀ i, |κ i| ≤ 2 * (eLpNorm f 2 (wallMetric r).volume).toReal) ∧
      (eLpNorm (fun x => shiftForm κ b x - phaseForm c a x) 2 (wallMetric r).volume).toReal ≤
        8 * (eLpNorm f 2 (wallMetric r).volume).toReal := by
  let m (i : Fin 2) : ℤ := round ((σ i - τ i) / 2)
  let ρ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => (σ i - τ i) / 2 - m i
  have hρ (i : Fin 2) : |ρ i| ≤ 1 / 2 := abs_sub_round _
  let τ' : EuclideanSpace ℝ (Fin 2) :=
    τ + m 0 • EuclideanSpace.single 0 2 + m 1 • EuclideanSpace.single 1 2
  have h5 : (wallLine r).toQuaternionBundle.IsGaugeEquivalent (wallTranslate r τ' a)
      fun x => wallTranslate r σ b x + f x :=
    ((isGaugeEquivalent_wallTranslate_add_zsmul r τ 0 (m 0)).trans
      (isGaugeEquivalent_wallTranslate_add_zsmul r _ 1 (m 1))).symm.trans hab
  have h6 := exists_symmetric hb hf h5 (-(2⁻¹ : ℝ) • (τ' + σ))
  obtain ⟨f', hf', hn, h7⟩ := h6
  have hτ' (i : Fin 2) : τ' i = τ i + 2 * m i := by
    fin_cases i <;> simp [τ'] <;> ring
  have h8 : -(2⁻¹ : ℝ) • (τ' + σ) + τ' = -ρ := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, hτ', smul_eq_mul, ρ]
    ring
  have h9 : -(2⁻¹ : ℝ) • (τ' + σ) + σ = ρ := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, hτ', smul_eq_mul, ρ]
    ring
  rw [h8, h9] at h7
  have hs (τ : EuclideanSpace ℝ (Fin 2)) {a : _ → FormSpace}
      (ha : (wallLine r).toQuaternionBundle.IsConnection a) (p : ℝ≥0∞) :
      eLpNorm (shiftForm τ a) p (wallMetric r).volume = eLpNorm a p (wallMetric r).volume :=
    eLpNorm_shiftForm r τ ha.1.stronglyMeasurable.aestronglyMeasurable p
  have h10 := h.exists_eLpNorm_sub_le (isConnection_shiftForm (τ := -ρ) ha)
    (isConnection_shiftForm (τ := ρ) hb) hf' hr hr0 hρ ?_ (isCoclosed_shiftForm r ρ hbc) ?_ ?_ ?_
    hε (by rwa [hs _ ha, hs _ hb, hn]) (by rwa [hs _ ha, hs _ hb, hn])
  · obtain ⟨h11, c, h12⟩ := h10
    have h13 := exists_phaseForm_eLpNorm_eq ρ c ha hb
    obtain ⟨d, hd⟩ := h13
    rw [hn] at h11 h12
    refine ⟨m, (2 : ℝ) • ρ, d, fun i => ?_, fun i => ?_, (congrArg ENNReal.toReal hd).trans_le h12⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, ρ]
      ring
    · rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_two]
      linarith [h11 i]
  · have h11 := isCoclosed_shiftForm r (-ρ) hac
    simpa using h11
  · exact fun j hj => (integral_imI_shiftForm (τ := -ρ) (a := a) j).trans (ha0 j hj)
  · exact fun j hj => (integral_imI_shiftForm (τ := ρ) (a := b) j).trans (hb0 j hj)
  · rw [wallTranslate_neg] at h7
    simpa only [wallTranslate, add_comm (shiftForm ρ b _)] using h7

end Shifts

end FurtherProofs.InstantonKnot
