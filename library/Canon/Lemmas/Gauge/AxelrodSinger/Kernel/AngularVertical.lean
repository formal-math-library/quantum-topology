/-
The angular form with one vertical vector.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.BoundaryValueAngular
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.FrameConnection

/-!
# The angular form on a vertical vector

When one of the vectors is vertical, the transgression cancels the rotation of the framing: the
angular form of an orthonormal framing is the solid angle of the coordinates in any positive
orthonormal frame, the derivative of the direction being corrected by the Christoffel symbols.

## Main result

* `Gauge.AxelrodSinger.IsOrthonormalFraming.angularForm_vertical`.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

section Algebra

/-- The rotation of the framing in the solid angle is the transgression. -/
private theorem solidAngle_cross (G A X Y : E₃) :
    Manifold.solidAngleForm G ![X - WithLp.toLp 2 (A.ofLp ⨯₃ G.ofLp), Y] =
      Manifold.solidAngleForm G ![X, Y] - (4 * Real.pi * ‖G‖ ^ 3)⁻¹ *
        (⟪A, Y⟫ * ‖G‖ ^ 2 - ⟪A, G⟫ * ⟪G, Y⟫) := by
  simp only [Manifold.SolidAngle.apply_eq_det, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    PiLp.inner_apply, Real.inner_apply, Matrix.det_fin_three]
  simp [cross_apply]
  ring

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → E₃}
  {α : P → P →L[ℝ] E₃} {q : P}

/-- The transgression on two vectors of which the connection kills the second. -/
private theorem extDeriv_angularPrimitive_apply (hG : ContDiffAt ℝ ∞ G q)
    (hα : ContDiffAt ℝ ∞ α q) (h0 : G q ≠ 0) {a b : P} (hb : ∀ y, α y b = 0)
    (hline : ∀ s : ℝ, α (q + s • b) a = α q a) :
    _root_.extDeriv (angularPrimitive G α) q ![a, b] =
      ⟪α q a, G q⟫ * ⟪G q, fderiv ℝ G q b⟫ / ‖G q‖ ^ 3 -
        ⟪α q a, fderiv ℝ G q b⟫ / ‖G q‖ := by
  have hd : DifferentiableAt ℝ (angularPrimitive G α) q :=
    (contDiffAt_angularPrimitive hG hα h0).differentiableAt (by simp)
  have r0 : (0 : Fin 2).removeNth ![a, b] = ![b] := funext fun i => by fin_cases i; rfl
  have r1 : (1 : Fin 2).removeNth ![a, b] = ![a] := funext fun i => by fin_cases i; rfl
  rw [_root_.extDeriv_apply hd, Fin.sum_univ_two, r0, r1]
  have e0 : (fun y => angularPrimitive G α y ![b]) = fun _ => (0 : ℝ) := funext fun y => by
    show innerSL ℝ (‖G y‖⁻¹ • G y) (α y b) = 0
    rw [hb, map_zero]
  set γ : ℝ → E₃ := fun s => G (q + s • b) with hγ
  have hγd : HasDerivAt γ (fderiv ℝ G q b) 0 :=
    (hG.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt b
  have hγ0 : γ 0 = G q := by simp [hγ]
  have hn : HasDerivAt (fun s => ‖γ s‖⁻¹)
      (-(⟪G q, fderiv ℝ G q b⟫ / ‖G q‖) / ‖G q‖ ^ 2) 0 := by
    have h := (hγd.norm_sq).sqrt (by rw [hγ0]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 h0))
    simp only [Real.sqrt_sq (norm_nonneg _), hγ0] at h
    have h' := h.fun_inv (by rw [hγ0]; exact norm_ne_zero_iff.2 h0)
    rw [hγ0] at h'
    exact h'.congr_deriv (by rw [mul_div_mul_left _ _ (two_ne_zero' ℝ)])
  have hprod := hn.mul ((hγd.inner ℝ (hasDerivAt_const (0 : ℝ) (α q a))))
  rw [hγ0] at hprod
  have hd' : DifferentiableAt ℝ (fun y => angularPrimitive G α y ![a]) q :=
    (ContinuousAlternatingMap.apply ℝ P ℝ ![a]).differentiableAt.comp q hd
  have heq : (fun s : ℝ => angularPrimitive G α (q + s • b) ![a]) =
      fun s => ‖γ s‖⁻¹ * ⟪γ s, α q a⟫ := funext fun s => by
    show innerSL ℝ (‖γ s‖⁻¹ • γ s) (α (q + s • b) a) = _
    rw [hline, innerSL_apply_apply, real_inner_smul_left]
  have e1 := (hd'.hasFDerivAt.hasLineDerivAt b)
  unfold HasLineDerivAt at e1
  rw [heq] at e1
  rw [e0, fderiv_fun_const, show fderiv ℝ (fun y => angularPrimitive G α y ![a]) q (![a, b] 1) = _
    from e1.unique hprod]
  simp only [Pi.zero_apply, zero_apply, inner_zero_right, zero_add]
  rw [real_inner_comm (α q a) (fderiv ℝ G q b), real_inner_comm (α q a) (G q)]
  have hne : ‖G q‖ ≠ 0 := norm_ne_zero_iff.2 h0
  simp
  field_simp
  ring

end Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {c : M}

/-- The solid angle in the framing is the solid angle in the frame of the chart. -/
theorem IsOrthonormalFraming.solidAngleForm_framingInverse (h : IsOrthonormalFraming g o τ)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ (extChartAt (𝓡 3) c).target)
    (u x y : EuclideanSpace ℝ (Fin 3)) :
    Manifold.solidAngleForm (framingInverse τ c z u)
        ![framingInverse τ c z x, framingInverse τ c z y] =
      Manifold.solidAngleForm ((Manifold.positiveFrameInChart g o c z).inverse u)
        ![(Manifold.positiveFrameInChart g o c z).inverse x,
          (Manifold.positiveFrameInChart g o c z).inverse y] := by
  obtain ⟨hi, hv⟩ := h.inverse_frame_eq (z := z) hz
  show (4 * Real.pi * ‖framingInverse τ c z u‖ ^ 3)⁻¹ * Manifold.spaceVolume
      ![framingInverse τ c z u, framingInverse τ c z x, framingInverse τ c z y] =
    (4 * Real.pi * ‖(Manifold.positiveFrameInChart g o c z).inverse u‖ ^ 3)⁻¹ *
      Manifold.spaceVolume ![(Manifold.positiveFrameInChart g o c z).inverse u,
        (Manifold.positiveFrameInChart g o c z).inverse x,
        (Manifold.positiveFrameInChart g o c z).inverse y]
  rw [hv, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hi]

/-- **The angular form on a vertical vector** is the solid angle in the frame of the chart, the
horizontal part of the other vector entering through the Christoffel symbols. -/
theorem IsOrthonormalFraming.angularForm_vertical (h : IsOrthonormalFraming g o τ)
    {q : PolarSpace} (hq : q.1 ∈ (extChartAt (𝓡 3) c).target) (hu : q.2.2 ≠ 0)
    {Ω Γ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3)}
    (hskew : ∀ v i j, Ω v (EuclideanSpace.single i 1) j = -Ω v (EuclideanSpace.single j 1) i)
    (hsym : ∀ v w, Γ v w = Γ w v)
    (hrel : ∀ v x, fderiv ℝ (Manifold.positiveFrameInChart g o c) q.1 v x +
        Γ v (Manifold.positiveFrameInChart g o c q.1 x) =
      Manifold.positiveFrameInChart g o c q.1 (Ω v x))
    (a b : PolarSpace) (hb : b.1 = 0) :
    angularForm (fun q => Manifold.framedDirection c τ (q.1, q.2.2))
        (polarConnection h.smooth c) q ![a, b] =
      Manifold.solidAngleForm ((Manifold.positiveFrameInChart g o c q.1).inverse q.2.2)
        ![(Manifold.positiveFrameInChart g o c q.1).inverse (a.2.2 + Γ q.2.2 a.1),
          (Manifold.positiveFrameInChart g o c q.1).inverse b.2.2] := by
  set G : PolarSpace → E₃ := fun q => Manifold.framedDirection c τ (q.1, q.2.2) with hGdef
  set α := polarConnection h.smooth c with hαdef
  set J := framingInverse τ c q.1 with hJ
  have hG : ContDiffAt ℝ ∞ G q := contDiffAt_polarDirection h.smooth c hq
  have hα : ContDiffAt ℝ ∞ α q := contDiffAt_polarConnection h.smooth c hq
  have h0 : G q ≠ 0 := polarDirection_ne_zero c hq hu
  have hαb : ∀ y, α y b = 0 := fun y => by
    show frameConnectionVector h.smooth _ (tangentCoordChange (𝓡 3) c _ _ b.1) = 0
    exact (congrArg _ ((congrArg _ hb).trans (map_zero _))).trans (map_zero _)
  have hline : ∀ s : ℝ, α (q + s • b) a = α q a := fun s => by
    have e : (q + s • b).1 = q.1 := by simp [hb]
    exact congrArg (fun z : E₃ => frameConnectionVector h.smooth ((extChartAt (𝓡 3) c).symm z)
      (tangentCoordChange (𝓡 3) c ((extChartAt (𝓡 3) c).symm z) ((extChartAt (𝓡 3) c).symm z)
        a.1)) e
  have hdiff : DifferentiableAt ℝ (framingInverse τ c) q.1 := by
    obtain ⟨hi, -⟩ := inverse_framingInChart (τ := τ) hq
    refine (((hi.contDiffAt_map_inverse (n := ∞)).comp q.1
      (contDiffAt_framingInChart h.smooth hq)).differentiableAt (by simp)).congr_of_eventuallyEq ?_
    exact ((isOpen_extChartAt_target (I := 𝓡 3) c).eventually_mem hq).mono fun y hy =>
      (inverse_framingInChart (τ := τ) hy).2.symm
  have hdG : ∀ v : PolarSpace, fderiv ℝ G q v = J v.2.2 + fderiv ℝ (framingInverse τ c) q.1 v.1
      q.2.2 := by
    intro v
    have h1 : HasFDerivAt (fun q : PolarSpace => q.2.2) ((ContinuousLinearMap.snd ℝ ℝ E₃).comp
        (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃))) q :=
      HasFDerivAt.comp (g := Prod.snd) q hasFDerivAt_snd hasFDerivAt_snd
    have h2 : HasFDerivAt G _ q := (hdiff.hasFDerivAt.comp q hasFDerivAt_fst).clm_apply h1
    rw [h2.fderiv]
    rfl
  have hb' : fderiv ℝ G q b = J b.2.2 := by rw [hdG, hb]; simp
  have ha' : fderiv ℝ G q a = J (a.2.2 + Γ q.2.2 a.1) -
      WithLp.toLp 2 ((α q a).ofLp ⨯₃ (G q).ofLp) := by
    rw [hdG, h.fderiv_framingInverse hq hskew hsym hrel, hsym a.1, map_add, add_sub_assoc]
    rfl
  have e : (⇑(fderiv ℝ G q) ∘ ![a, b]) =
      ![J (a.2.2 + Γ q.2.2 a.1) - WithLp.toLp 2 ((α q a).ofLp ⨯₃ (G q).ofLp), J b.2.2] :=
    funext fun i => by fin_cases i <;> [exact ha'; exact hb']
  rw [angularForm_eq]
  show Manifold.solidAngleForm (G q) (⇑(fderiv ℝ G q) ∘ ![a, b]) +
    Manifold3.KKT.anomalyConstant * _root_.extDeriv (angularPrimitive G α) q ![a, b] = _
  rw [e, solidAngle_cross, extDeriv_angularPrimitive_apply hG hα h0 hαb hline, hb']
  rw [← h.solidAngleForm_framingInverse hq, Manifold3.KKT.anomalyConstant]
  show Manifold.solidAngleForm (G q) ![J _, J _] - _ + _ =
    Manifold.solidAngleForm (G q) ![J _, J _]
  have hne : ‖G q‖ ≠ 0 := norm_ne_zero_iff.2 h0
  rw [real_inner_comm (G q) (α q a)]
  field_simp
  ring

end Gauge.AxelrodSinger

end
