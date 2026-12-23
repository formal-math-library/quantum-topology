/-
The curvature of the round metric of the Hopf link.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.RoundTerm
import Canon.Lemmas.GaugeAnalysis.HopfHessian.Metric
import Canon.Lemmas.FurtherNotions.HopfInstanton.RoundMetric
import Canon.Lemmas.FurtherProofs.SingularForms.SphereSections

/-!
# The curvature of the round metric of the Hopf link

The three-sphere with the round metric of the Hopf link is an orbifold of constant curvature one.
So the curvature term in the formula of Weitzenböck on the cylinder over it is positive.

## Main result

* `FurtherNotions.HopfInstanton.hasPositiveTerm_of_isSphere`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set Manifold Filter SingularInstanton FurtherProofs.Orbifold OrbifoldSpace
open FurtherProofs.InstantonKnot (IsReading contMDiffAt_frameDeriv)

noncomputable section

namespace FurtherNotions.HopfInstanton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {A₀ : Form} {R : Gram} {r : X → ℍ[ℝ]}

omit [I.Boundaryless] in
/-- Off the link the manifold over the orbifold maps to the unit sphere of `ℂ²`, and the frames go
to orthonormal ones. -/
theorem exists_isSphereMap (h : IsSphere greatHopf.complement roundGram A₀ R F r)
    {k : T.cover.Index} {y : Cover I X} (hy : y ∈ T.cover.source k)
    (hV : r (proj y) ∈ greatHopf.complement) :
    ∃ (U : Set (Cover I X)) (f : Cover I X → WithLp 2 (ℂ × ℂ)),
      y ∈ U ∧ GaugeAnalysis.EmptyWebValue.IsSphereMap T.cover k f U := by
  have hr := h.isReading
  have h0 := GaugeAnalysis.HopfHessian.hopfFn_ne_zero hV
  obtain ⟨U, f, hU, hxU, hf, hn, hi⟩ := exists_roundMap (x₀ := r (proj y))
    (fun e => h0 (by simp [hopfFn, e])) (fun e => h0 (by simp [hopfFn, e]))
  have hopen : IsOpen ((r ∘ proj) ⁻¹' greatHopf.complement : Set (Cover I X)) := by
    rw [← isClosed_compl_iff]
    exact h.isThin.isClosed
  refine ⟨T.cover.source k ∩ ((r ∘ proj) ⁻¹' greatHopf.complement ∩ (r ∘ proj) ⁻¹' U), f ∘ r ∘ proj,
    ⟨hy, hV, hxU⟩, ⟨?_, inter_subset_left, ?_, fun {z} hz => hn _ hz.2.2, fun {z} i j hz => ?_⟩⟩
  · exact (T.cover.isOpen_source k).inter (hopen.inter (hU.preimage hr.contMDiff.continuous))
  · exact hf.contMDiffOn.comp hr.contMDiff.contMDiffOn fun z hz => hz.2.2
  · refine GaugeAnalysis.EmptyWebValue.inner_frameDeriv_gauge (fun i j => ?_) k i j
    have hd : DifferentiableAt ℝ f (r (proj z)) :=
      (hf.contDiffAt (hU.mem_nhds hz.2.2)).differentiableAt (by simp)
    have h1 (i : Fin 3) : frameDeriv T.cover.frame i (f ∘ r ∘ proj) z =
        ∑ a, R (r (proj z)) i a • fderiv ℝ f (r (proj z)) (r (proj z) * imUnit a) := by
      have h2 := (hd.hasFDerivAt.hasMFDerivAt.comp z
        (hr.contMDiff.mdifferentiable (by simp) z).hasMFDerivAt).mfderiv
      refine (congrArg (fun L : TangentSpace I z →L[ℝ] WithLp 2 (ℂ × ℂ) =>
        L (T.cover.frame i z)) h2).trans ?_
      refine (congrArg (fderiv ℝ f (r (proj z))) (hr.mfderiv_frame i hz.2.1)).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
    rw [h1, h1, ← Matrix.one_apply, ← hr.mul_mul_transpose hz.2.1]
    have h2 : ∀ a b, ⟪fderiv ℝ f (r (proj z)) (r (proj z) * imUnit a),
        fderiv ℝ f (r (proj z)) (r (proj z) * imUnit b)⟫ = roundGram (r (proj z)) a b :=
      hi _ hz.2.2 (hr.norm_eq_one z)
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, h2,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Function.comp_apply]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **The curvature term of the cylinder over the Hopf link** with the round metric is positive. -/
theorem hasPositiveTerm_of_isSphere (h : IsSphere greatHopf.complement roundGram A₀ R F r) :
    T.cylinder.cover.HasPositiveTerm 4 := by
  refine GaugeAnalysis.EmptyWebValue.hasPositiveTerm_of_riemann (T := T.cover) fun k y hy i j m l => ?_
  have h1 : ∀ᶠ z in 𝓝[{y | r (proj y) ∈ greatHopf.complement}] y, T.cover.riemann k i j z m l =
      (if m = i then 1 else 0) * (if j = l then 1 else 0) -
        (if m = j then 1 else 0) * (if i = l then 1 else 0) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((T.cover.isOpen_source k).mem_nhds hy)] with z hz hz'
    obtain ⟨U, f, hU, hf⟩ := exists_isSphereMap h hz' hz
    exact GaugeAnalysis.EmptyWebValue.riemann_of_sphere
      ((WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq.trans (by simp)) hf hU i j m l
  have h2 : ContinuousAt (fun z => T.cover.riemann k i j z m l) y := by
    have hL (i j m : Fin 3) := T.cover.contMDiffAt_leviCivita hy i j m
    have hg (i : Fin 3) := ((T.cover.isLocalFrameOn_gauge k).contMDiffAt (T.cover.isOpen_source k)
      hy) i
    have hD (i j m l : Fin 3) : ContinuousAt
        (frameDeriv (T.cover.gauge k) i (T.cover.leviCivita k j m l)) y :=
      (contMDiffAt_frameDeriv (hg i) (hL j m l)).continuousAt
    have hb (i j m : Fin 3) := (T.cover.contMDiffAt_bracket hy i j m).continuousAt
    have hc (i j m : Fin 3) := (hL i j m).continuousAt
    simp only [FurtherProofs.InstantonKnot.MetricFrame.riemann]
    fun_prop
  have : (𝓝[{y | r (proj y) ∈ greatHopf.complement}] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (h.dense y)
  exact tendsto_nhds_unique (h2.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr'
    (h1.mono fun _ h => h.symm))

end FurtherNotions.HopfInstanton
