/-
The bundle of a model connection over the 3-sphere with cone angle `π` along a link.
-/
import Canon.Lemmas.GaugeAnalysis.InstantonChain.Sections
import Canon.Lemmas.InstantonFloer.SobolevSections.PathOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Flip
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.SingularFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.ExtendedBundle
import Canon.Lemmas.FurtherProofs.SingularForms.Presents

/-!
# The bundle of singular connections

The adjoint bundle of a model connection on the complement of a link with an arc extends over the
double cover of the 3-sphere which is branched along the link, and the exchange of the sheets acts
on it.  So it is a bundle over the 3-sphere with cone angle `π` along the link.

## Main results

* `SingularInstanton.IsOrbifoldMetric.exists_isSphere`: the bundle.
* `FurtherProofs.Orbifold.IsSphere.presents`: it is the bundle of the link with the arc.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix MatrixOrder
open Set Filter SingularInstanton GaugeAnalysis.HopfFlat
open FurtherProofs.InstantonKnot (IsAdjointFrameNear IsFrameClass)

noncomputable section

namespace FurtherProofs.Orbifold

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A : Form}

namespace DoubleCover

variable {ζ : ℍ[ℝ] → ℂ} {hζ : IsDefiningFunction Γ ζ}

private theorem isOpen_complement :
    IsOpen {y : DoubleCover hζ.simpleFunction | y.point ∈ Γ.complement} := by
  have h : {y : DoubleCover hζ.simpleFunction | y.point ∈ Γ.complement} =
      point ⁻¹' Γ.singularSetᶜ := by
    ext y
    simp [ArcLink.complement, y.norm_point]
  exact h ▸ Γ.isClosed_singularSet.isOpen_compl.preimage contMDiff_point.continuous

private theorem isOpen_cone_complement
    (Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsOpen {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ Γ.complement} := by
  rw [Γ.complement_eq_inter, inter_comm]
  exact isOpen_cone Γ.isClosed_singularSet.isOpen_compl

private theorem root_ne_zero {y : DoubleCover hζ.simpleFunction} (hy : y.point ∈ Γ.complement) :
    y.root ≠ 0 := fun h => hy.2 (Or.inl ((hζ.2.1 _ y.norm_point).1
  (y.root_sq.symm.trans (by rw [h, zero_pow two_ne_zero]))))

variable (g : ConeMetric hζ.simpleFunction)

/-- The orthonormal frames of the double cover. -/
private abbrev cover : InstantonKnot.FrameCover (𝓡 3) (DoubleCover hζ.simpleFunction) 3 :=
  (frames hζ.simpleFunction).toFrameCover g.metric

/-- The one-form on the double cover. -/
private def pullBack {ζ : SimpleFunction} (A : Form) (y : DoubleCover ζ) :
    TangentSpace (𝓡 3) y →L[ℝ] ℍ[ℝ] :=
  (radialForm A y.point).comp (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) point y)

/-- Parallel frames near the link and the arc, which the exchange of the sheets carries to each
other. -/
private theorem isFrameInvariant (hA : IsSingularModel Γ A) :
    IsFrameInvariant (X := ConeSphere hζ.simpleFunction) (C := cover g)
      (leftInvariant hζ.simpleFunction) {x | x.1 ∈ Γ.complement} (pullBack A)
        (IsAdjointFrameNear (radialForm A) point {y | y.point ∈ Γ.complement}) := by
  have hp := contMDiff_point (ζ := hζ.simpleFunction)
  have h1 : IsFrameClass (I := 𝓡 3) (pullBack A) {y | y.point ∈ Γ.complement}
      (IsAdjointFrameNear (radialForm A) (point (ζ := hζ.simpleFunction))
        {y | y.point ∈ Γ.complement}) := by
    refine ⟨fun h => h.isSmoothFrame hp, fun h => h.eventually_nhds, fun hy =>
      exists_isAdjointFrameNear hA (cover g).toMetricFrame hy, fun {r s y} _ hr hs => ?_⟩
    obtain ⟨c, hc⟩ := hr.exists_eventually_eq_mul hs hp.continuous
      fun U hU => exists_isPreconnected_inter (cover g).toMetricFrame y hU
    exact InstantonKnot.hasSmoothChange_of_eventually_eq_mul hc
  have h2 (k : (cover g).Index) (i : Fin 3) : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun y => pullBack A y ((cover g).frame k i y))
        ((cover g).source k ∩ {y | y.point ∈ Γ.complement}) := fun y hy => by
    have h3 := InstantonKnot.contMDiffAt_frameDeriv (i := i)
      (((cover g).isLocalFrameOn k).contMDiffAt ((cover g).isOpen_source k) hy.1 i)
        (hp.contMDiffAt (x := y))
    have h4 : ContDiffAt ℝ ∞ (radialForm A) y.point :=
      contDiffAt_radialForm hA.1 (isOpen_cone_complement Γ) (fun z hz => ⟨fun h => by
        simpa [h] using hz.1, hz⟩)
          (by simpa [y.norm_point] using show y.point ∈ Γ.complement from hy.2)
    exact ((h4.contMDiffAt.comp y hp.contMDiffAt).clm_apply h3).contMDiffWithinAt
  refine ⟨isOpen_complement, dense_complement hζ (cover g).toMetricFrame, h2,
    fun y hy => root_ne_zero hy, fun u i y _ hy => g.mfderiv_smul_frame u (root_ne_zero hy) i,
    fun (u : ℤˣ) (y : DoubleCover hζ.simpleFunction) v _ _ => ?_, h1,
    fun (u : ℤˣ) r (y : DoubleCover hζ.simpleFunction) _ hr => ?_⟩
  · exact congrArg (radialForm A y.point) (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℍ[ℝ] => L v)
      (mfderiv_comp y (hp.mdifferentiable (by simp) (u • y))
        ((contMDiff_smul u).mdifferentiable (by simp) y)).symm)
  · filter_upwards [(continuous_smul u).continuousAt.eventually hr] with z hz h3
    exact (hz h3).comp (continuous_smul u).continuousAt

theorem mfderiv_point_tangent {ζ : SimpleFunction} {y : DoubleCover ζ} {c : Fin 3 → ℝ}
    {z : ℂ} (h : IsTangent y c z) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) point y (tangent y c z) = ∑ a, c a • (y.point * imUnit a) := by
  have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) point y =
      (ContinuousLinearMap.fst ℝ ℍ[ℝ] ℂ).comp (ambient y) :=
    (((ContinuousLinearMap.fst ℝ ℍ[ℝ] ℂ).hasMFDerivAt (x := y.pair)).comp y
      (contMDiff_pair.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [h1]
  exact congrArg Prod.fst (ambient_tangent h)

private theorem mfderiv_point_frame {y : DoubleCover hζ.simpleFunction} (hy : y.root ≠ 0)
    (i : Fin 3) : mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) point y
      ((cover g).frame (leftInvariant hζ.simpleFunction) i y) =
        ∑ a, g.frameMatrix y.point i a • (y.point * imUnit a) := by
  refine (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) point y) (g.frame_leftInvariant hy i)).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => (map_smul _ _ _).trans (congrArg (_ • ·) ?_)
  have h1 : ∑ b, framePart y true a b • (y.point * imUnit b) = y.point * imUnit a := by
    simp [framePart, Pi.single_apply]
  exact (mfderiv_point_tangent (isTangent_parts (k := true) hy a)).trans h1

/-- The matrices which make the left-invariant frame orthonormal are smooth. -/
private theorem smoothOn_frameMatrix (hG : IsOrbifoldMetric Γ g.gram) (i a : Fin 3) :
    SmoothOn (fun x => g.frameMatrix x i a) Γ.complement := by
  have h1 := (smoothOn_sqrt_det (GaugeAnalysis.InstantonChain.smoothOn_of_isOrbifoldMetric hG)
    fun x hx => (GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric hG hx).det_pos).2.2
  exact (InstantonKnot.contMDiffOn_sqrt (fun i a => (h1 i a).contMDiffOn) (fun x hx =>
    (GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric hG hx).inv) i a).contDiffOn

theorem exists_isSphere (hG : IsOrbifoldMetric Γ g.gram) (hA : IsSingularModel Γ A) :
    ∃ (T : MetricFrame (𝓡 3) (ConeSphere hζ.simpleFunction) 3) (F : QuaternionBundle T),
      IsSphere Γ.complement g.gram A g.frameMatrix F fun x => x.1 := by
  obtain ⟨T, F, l, hl, h⟩ := (isFrameInvariant g hA).exists_quaternionBundle
  have hpos {x : ℍ[ℝ]} (hx : x ∈ Γ.complement) : (g.gram x)⁻¹.PosDef :=
    (GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric hG hx).inv
  refine ⟨T, F, ⟨contMDiff_point, norm_point, isOpen_cone_complement Γ, smoothOn_frameMatrix g hG,
    fun {x} hx => ?_, fun {x} hx => (InstantonKnot.posDef_sqrt (hpos hx)).det_pos,
    fun {y} i hy => ?_, fun {y} hy => ⟨l, hl ▸ hy, fun z hz => ?_⟩⟩, Subtype.val_injective,
    fun x hx => ?_, isThin hζ T.cover, hA.1, fun a x hx => hA.2.1 a x hx⟩
  · have h1 : (g.frameMatrix x)ᵀ = g.frameMatrix x := by
      simpa [ConeMetric.frameMatrix] using (InstantonKnot.posDef_sqrt (hpos hx)).isHermitian.eq
    have h2 : g.frameMatrix x * (g.frameMatrix x * g.gram x) = 1 := by
      rw [← Matrix.mul_assoc, ConeMetric.frameMatrix,
        CFC.sqrt_mul_sqrt_self _ (hpos hx).posSemidef.nonneg, Matrix.nonsing_inv_mul]
      exact (GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric hG hx).det_pos.ne'.isUnit
    rw [h1, mul_eq_one_comm.1 h2]
  · exact (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) point y) ((h y hy).2.2 i).1).trans
      (mfderiv_point_frame g (root_ne_zero hy) i)
  · have hz' : z.point ∈ Γ.complement := hl.subset hz
    refine ⟨hz', (h z hz').1, (h z hz').2.1, fun i => ?_⟩
    have h1 : pullBack A z ((cover g).frame (leftInvariant hζ.simpleFunction) i z) =
        ∑ a, g.frameMatrix z.point i a • A a z.point := by
      refine (congrArg (radialForm A z.point) (mfderiv_point_frame g (root_ne_zero hz') i)).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => (map_smul _ _ _).trans
        (congrArg (_ • ·) (radialForm_frame A a z.norm_point))
    have h2 : (pullBack A z ((cover g).frame (leftInvariant hζ.simpleFunction) i z)).re = 0 :=
      re_radialForm hA.2.1 (by simpa [z.norm_point] using hz') _
    refine Eq.trans (sub_eq_zero.1 (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie
      (by rw [Quaternion.re_sub, h2, sub_zero]; rfl) fun q => ?_)) h1
    have h3 := (F.onCover.form_apply l i z q).symm.trans (((h z hz').2.2 i).2 q)
    rw [Ring.lie_def, Ring.lie_def] at h3
    rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, h3]
    exact sub_self _
  · exact ⟨⟨x, mem_sphere_zero_iff_norm.2 hx.1⟩, rfl⟩

end DoubleCover

/-- **The bundle of a model connection**: the 3-sphere with an orbifold metric is an orbifold with a
bundle on which the model connection is a smooth connection. -/
theorem _root_.SingularInstanton.IsOrbifoldMetric.exists_isSphere {G : Gram}
    (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A) :
    ∃ (ζ : SimpleFunction) (T : MetricFrame (𝓡 3) (ConeSphere ζ) 3) (F : QuaternionBundle T)
      (R : Gram), IsDefiningFunction Γ ζ.toFun ∧ IsSphere Γ.complement G A R F fun x => x.1 := by
  obtain ⟨ζ, hζ, g, rfl⟩ := hG.exists_coneMetric
  obtain ⟨T, F, h⟩ := DoubleCover.exists_isSphere g hG hA
  exact ⟨hζ.simpleFunction, T, F, g.frameMatrix, hζ, h⟩

variable {ζ : SimpleFunction} (hζ : IsDefiningFunction Γ ζ.toFun)
include hζ

/-- The points off the link are regular. -/
theorem mem_regular_coneSphere {y : OrbifoldSpace.Cover (𝓡 3) (ConeSphere ζ)}
    (hy : (OrbifoldSpace.proj y).1 ∈ Γ.complement) : y ∈ OrbifoldSpace.regular := fun u hu =>
  (Int.units_eq_one_or u).resolve_right fun h => DoubleCover.root_ne_zero (hζ := hζ) (y := y) hy
    (DoubleCover.neg_one_smul_eq_iff.1 (h ▸ hu))

/-- The bundle of a model connection is that of the link with the arc. -/
theorem IsSphere.presents {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T}
    {G R : Gram} (hA : IsSingularModel Γ A) (h : IsSphere Γ.complement G A R F fun x => x.1) :
    F.Presents Γ :=
  ⟨ζ, .refl _, G, A, R, hζ, rfl, rfl, fun _ => ⟨.refl _, contMDiffOn_id, contMDiffOn_id,
    mem_univ _, rfl, fun _ => mem_univ _, fun _ => rfl, fun _ => Iff.rfl⟩, hA, h⟩

end FurtherProofs.Orbifold
