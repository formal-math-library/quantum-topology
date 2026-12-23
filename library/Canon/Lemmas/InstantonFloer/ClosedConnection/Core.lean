/-
Connections in a frame over a three-manifold: the values of smooth forms on the frame, the formal
self-adjointness of the extended Hessian, parallel transport and its gauge covariance.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac.Basic

/-!
# The extended Hessian is symmetric

* `InstantonFloer.Closed.greenField`: the components of the field whose divergence is the difference
  between `⟪L u, u'⟫` and `⟪u, L u'⟫` for the extended Hessian `L`.
* `InstantonFloer.Closed.pairInner`: the pointwise inner product of two pairs for the metric of the
  frame.
* `InstantonFloer.Closed.pairInner_extendedHessian_sub`: Green's formula for the extended Hessian at
  an imaginary connection.
* `InstantonFloer.Closed.contMDiff_inner`: the inner product of two functions of class `C^n` is of
  class `C^n`.
* `InstantonFloer.Closed.continuous_extendedHessian`: the extended Hessian at a connection sends
  smooth pairs to continuous pairs.
* `InstantonFloer.Closed.integral_inner_extendedHessian`: formal self-adjointness.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The fields of an oriented frame are smooth sections of the tangent bundle. -/
theorem contMDiff_frame (a : Fin 3) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, e.toFun a x⟩ : TangentBundle (𝓡 3) M) :=
  contMDiffOn_univ.1 (e.isFrame.contMDiffOn a)

/-- For an imaginary `p` the bracket with `p` is skew for the inner product of the quaternions. -/
theorem inner_lie_left {p : ℍ[ℝ]} (hp : p.re = 0) (u v : ℍ[ℝ]) :
    ⟪⁅p, u⁆, v⟫ = -⟪u, ⁅p, v⁆⟫ := by
  simp [Quaternion.inner_def, Ring.lie_def, hp]
  ring

/-- The components of the field whose divergence is the difference between `⟪L u, u'⟫` and
`⟪u, L u'⟫` for the extended Hessian `L`. -/
def greenField (u u' : Pair M) (i : Fin 3) (x : M) : ℝ :=
  ⟪u.1 x, u'.2 i x⟫ - ⟪u.2 i x, u'.1 x⟫ +
    (⟪u.2 (i + 1) x, u'.2 (i + 2) x⟫ - ⟪u.2 (i + 2) x, u'.2 (i + 1) x⟫)

/-- The pointwise inner product of two pairs for the metric of the frame. -/
def pairInner (u u' : Pair M) (x : M) : ℝ := ⟪u.1 x, u'.1 x⟫ + ∑ a, ⟪u.2 a x, u'.2 a x⟫

/-- Green's formula for the extended Hessian at an imaginary connection. -/
theorem pairInner_extendedHessian_sub (A : Form M) (hA : IsConnection A) (u u' : Pair M)
    (x : M) (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) u.1 x)
    (hb : ∀ a, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (u.2 a) x)
    (hu' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) u'.1 x)
    (hb' : ∀ a, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (u'.2 a) x) :
    pairInner (extendedHessian e A u) u' x - pairInner u (extendedHessian e A u') x =
      ∑ i : Fin 3, (Manifold.frameDeriv e.toFun i (greenField u u' i) x +
        Manifold.frameDivergence e.isFrame i x * greenField u u' i x) := by
  have hd : ∀ (i : Fin 3) {F G : M → ℍ[ℝ]}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) F x →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) G x →
      Manifold.frameDeriv e.toFun i (fun y => ⟪F y, G y⟫) x =
        ⟪e.deriv i F x, G x⟫ + ⟪F x, e.deriv i G x⟫ :=
    fun i F G hF hG => Manifold.frameDeriv_fun_bilin e.toFun i (innerSL ℝ) hF hG
  have hm : ∀ {F G : M → ℍ[ℝ]}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) F x →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) G x →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ⟪F y, G y⟫) x := fun {F G} hF hG =>
    ((innerSL ℝ (E := ℍ[ℝ])).isBoundedBilinearMap.differentiableAt (F x, G x)).mdifferentiableAt.comp
      x (hF.prodMk_space hG)
  have hg : ∀ i, Manifold.frameDeriv e.toFun i (greenField u u' i) x =
      ⟪e.deriv i u.1 x, u'.2 i x⟫ + ⟪u.1 x, e.deriv i (u'.2 i) x⟫ -
        (⟪e.deriv i (u.2 i) x, u'.1 x⟫ + ⟪u.2 i x, e.deriv i u'.1 x⟫) +
      (⟪e.deriv i (u.2 (i + 1)) x, u'.2 (i + 2) x⟫ +
          ⟪u.2 (i + 1) x, e.deriv i (u'.2 (i + 2)) x⟫ -
        (⟪e.deriv i (u.2 (i + 2)) x, u'.2 (i + 1) x⟫ +
          ⟪u.2 (i + 2) x, e.deriv i (u'.2 (i + 1)) x⟫)) := fun i => by
    have h1 := ((hm hu (hb' i)).hasMFDerivAt.sub (hm (hb i) hu').hasMFDerivAt).add
      ((hm (hb (i + 1)) (hb' (i + 2))).hasMFDerivAt.sub (hm (hb (i + 2)) (hb' (i + 1))).hasMFDerivAt)
    rw [← hd i hu (hb' i), ← hd i (hb i) hu', ← hd i (hb (i + 1)) (hb' (i + 2)),
      ← hd i (hb (i + 2)) (hb' (i + 1))]
    exact congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ => L (e.toFun i x)) h1.mfderiv
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  have hsk : ∀ a (p q : ℍ[ℝ]), ⟪⁅A a x, p⁆, q⟫ = -⟪p, ⁅A a x, q⁆⟫ := fun a p q =>
    inner_lie_left ((hA a).2 x) p q
  have hs : ∀ i k, Manifold.structureFunction e.isFrame i i k x = 0 := fun i k => by
    have := Manifold.structureFunction_swap e.isFrame i i k x
    linarith
  have a10 := fun k => Manifold.structureFunction_swap e.isFrame 1 0 k x
  have a20 := fun k => Manifold.structureFunction_swap e.isFrame 2 0 k x
  have a21 := fun k => Manifold.structureFunction_swap e.isFrame 2 1 k x
  simp only [hg]
  simp only [greenField, pairInner, extendedHessian, covAdjoint, covDeriv, starCovCurl,
    Manifold.frameDivergence, Fin.sum_univ_three, e01, e02, e11, e12, e21, e22, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right, hsk, hs, a10, a20, a21]
  ring

omit [IsManifold (𝓡 3) ∞ M] in
/-- The inner product of two functions of class `C^n` is of class `C^n`. -/
theorem contMDiff_inner {F G : M → ℍ[ℝ]} {n : WithTop ℕ∞}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) n F) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) n G) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) n fun x => ⟪F x, G x⟫ :=
  Manifold.contMDiff_bilin (innerSL ℝ) hF hG

/-- The extended Hessian at a connection sends smooth pairs to continuous pairs. -/
theorem continuous_extendedHessian (A : Form M) (hA : IsConnection A) (u : Pair M)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u.1)
    (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u.2 a)) :
    Continuous (extendedHessian e A u).1 ∧ ∀ a, Continuous ((extendedHessian e A u).2 a) := by
  have hdc : ∀ (a : Fin 3) {F : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ F →
      Continuous (e.deriv a F) := fun a F hF =>
    (Manifold.contMDiff_frameDeriv (contMDiff_frame e a) hF).continuous
  have hsc : ∀ i j k, Continuous (Manifold.structureFunction e.isFrame i j k) := fun i j k =>
    (Manifold.contMDiff_structureFunction e.isFrame i j k).continuous
  have hdiv : ∀ i, Continuous (Manifold.frameDivergence e.isFrame i) := fun i =>
    continuous_finsetSum _ fun j _ => hsc j i j
  have hAc : ∀ a, Continuous (A a) := fun a => (hA a).1.continuous
  have hbc : ∀ a, Continuous (u.2 a) := fun a => (hb a).continuous
  have hlie : ∀ {F G : M → ℍ[ℝ]}, Continuous F → Continuous G →
      Continuous fun x => ⁅F x, G x⁆ := fun hF hG => by
    simp only [Ring.lie_def]
    exact (hF.mul hG).sub (hG.mul hF)
  refine ⟨?_, fun a => ?_⟩
  · exact (continuous_finsetSum _ fun a _ =>
      ((hdc a (hb a)).add ((hdiv a).smul (hbc a))).add (hlie (hAc a) (hbc a))).neg
  · exact ((hdc a hu).add (hlie (hAc a) hu.continuous)).add
      (((((hdc (a + 1) (hb (a + 2))).sub (hdc (a + 2) (hb (a + 1)))).sub
        (continuous_finsetSum _ fun k _ => (hsc (a + 1) (a + 2) k).smul (hbc k))).add
          (hlie (hAc (a + 1)) (hbc (a + 2)))).sub (hlie (hAc (a + 2)) (hbc (a + 1))))

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Formal self-adjointness.**  On a closed manifold the extended Hessian at a connection is
symmetric on smooth pairs, for the inner product of the quaternions and the volume of the
frame. -/
theorem integral_inner_extendedHessian (A : Form M) (hA : IsConnection A) (u u' : Pair M)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u.1)
    (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u.2 a))
    (hu' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u'.1)
    (hb' : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u'.2 a)) :
    ∫ x, pairInner (extendedHessian e A u) u' x ∂Manifold.frameVolume e.toFun =
      ∫ x, pairInner u (extendedHessian e A u') x ∂Manifold.frameVolume e.toFun := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hint : ∀ {h : M → ℝ}, Continuous h →
      Integrable h (Manifold.frameVolume e.toFun) := fun hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 := continuous_extendedHessian e A hA u hu hb
  have h2 := continuous_extendedHessian e A hA u' hu' hb'
  have hc1 : Continuous (pairInner (extendedHessian e A u) u') :=
    (h1.1.inner hu'.continuous).add
      (continuous_finsetSum _ fun a _ => (h1.2 a).inner (hb' a).continuous)
  have hc2 : Continuous (pairInner u (extendedHessian e A u')) :=
    (hu.continuous.inner h2.1).add
      (continuous_finsetSum _ fun a _ => (hb a).continuous.inner (h2.2 a))
  rw [← sub_eq_zero, ← integral_sub (hint hc1) (hint hc2)]
  have hW : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) 1 (greenField u u' i) := fun i =>
    ((((contMDiff_inner hu (hb' i)).sub (contMDiff_inner (hb i) hu')).add
      ((contMDiff_inner (hb (i + 1)) (hb' (i + 2))).sub
        (contMDiff_inner (hb (i + 2)) (hb' (i + 1))))).of_le (by simp))
  simp_rw [pairInner_extendedHessian_sub e A hA u u' _ (hu.mdifferentiableAt (by simp))
    (fun a => (hb a).mdifferentiableAt (by simp)) (hu'.mdifferentiableAt (by simp))
    (fun a => (hb' a).mdifferentiableAt (by simp)), ← smul_eq_mul]
  rw [integral_finsetSum _ fun i _ =>
    Manifold.integrable_frameDeriv_add_frameDivergence_smul e.isFrame i (hW i)
      (HasCompactSupport.of_compactSpace _)]
  exact Finset.sum_eq_zero fun i _ =>
    Manifold.integral_frameDeriv_add_frameDivergence_smul e.isFrame i (hW i)
      (HasCompactSupport.of_compactSpace _)

end InstantonFloer.Closed
