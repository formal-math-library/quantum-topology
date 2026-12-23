/-
Paths along the gradient of the perturbed functional that agree once are equal.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.CurlOperator

/-!
# Unique continuation along the gradient

The difference of two paths along the gradient solves, up to terms of order zero, an equation with
the covariant curl of a fixed connection.

## Main definition

* `FurtherProofs.InstantonKnot.IsGradientPath g π L B`: the smooth path `B` of connections runs
  along the downward gradient of the perturbed functional.

## Main result

* `FurtherProofs.InstantonKnot.IsGradientPath.eq_of_eq`: two such paths that agree at one time are
  equal.
-/

open Set InstantonWeb GaugeAnalysis
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {g : BifoldMetric A}

/-- One-forms that agree on the charts are equal. -/
theorem OneFormSpace.ext_chart {a b : OneFormSpace g P}
    (h : ∀ i, ∀ x ∈ A.domain i, ∀ μ, a.form i x μ = b.form i x μ) : a = b :=
  OneFormSpace.ext (funext fun i => funext fun x => by
    by_cases hx : x ∈ A.domain i
    · exact funext (h i x hx)
    · rw [a.isOneForm.2.1 i x hx, b.isOneForm.2.1 i x hx])

/-- The derivative of a smooth family along a coordinate is continuous. -/
theorem continuousOn_pderiv {f : ℝ × Coord 3 → End3} {D : Set (Coord 3)} (hD : IsOpen D)
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ D)) (ν : Fin 3) :
    ContinuousOn (fun q : ℝ × Coord 3 => pderiv ν (fun y => f (q.1, y)) q.2) (univ ×ˢ D) := by
  have ho := (isOpen_univ (X := ℝ)).prod hD
  refine ((hf.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply
    (continuousOn_const (c := ((0, EuclideanSpace.single ν 1) : ℝ × Coord 3)))).congr fun q hq => ?_
  have h := HasFDerivAt.comp (f := fun y => (q.1, y)) q.2
    ((hf.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))
  exact congrArg (fun L : Coord 3 →L[ℝ] End3 => L (EuclideanSpace.single ν 1)) h.fderiv

/-- The curvatures of two connections differ by the curl at the connection halfway between them. -/
theorem starTwo_curvature_sub {B B' : FrameOneForm A} (hB : P.IsConnection B)
    (hB' : P.IsConnection B') {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) (μ : Fin 3) :
    starTwo g (curvature B) i x μ - starTwo g (curvature B') i x μ =
      starTwo g (covCurl (B' + (1 / 2 : ℝ) • (B - B')) (B - B')) i x μ := by
  have hone := isOneForm_sub hB hB'
  have hm := isConnection_line hB' hone (1 / 2)
  set b := B - B'
  set m := B' + (1 / 2 : ℝ) • b with hmdef
  have e1 : B = m + (1 / 2 : ℝ) • b := by
    rw [hmdef, add_assoc, ← add_smul]
    norm_num [b]
  have e2 : B' = m + (-(1 / 2) : ℝ) • b := by
    rw [hmdef, add_assoc, ← add_smul]
    norm_num
  have hd : ∀ {c : FrameOneForm A}, (∀ μ, ContDiffOn ℝ ∞ (fun x => c i x μ) (A.domain i)) → ∀ μ,
      DifferentiableAt ℝ (fun y => c i y μ) x := fun hc μ =>
    ((hc μ).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp)
  have key : ∀ μ ν, curvature B i x μ ν - curvature B' i x μ ν = covCurl m b i x μ ν :=
    fun μ ν => by
      rw [e1, e2, curvature_line (hd (hm.1 i)) (hd (hone.1 i)),
        curvature_line (hd (hm.1 i)) (hd (hone.1 i)), neg_sq]
      module
  simp only [starTwo, ← smul_sub, ← Finset.sum_sub_distrib, key]

variable {U w : Set M}

/-- A smooth path of connections along the downward gradient of the perturbed functional. -/
structure IsGradientPath (g : BifoldMetric A) (π : Perturbation A U w)
    (L : SpinLift P (U \ (∅ ∪ w))) (B : ℝ → FrameOneForm A) : Prop where
  /-- Its values are connections. -/
  isConnection : ∀ t, P.IsConnection (B t)
  /-- It is smooth. -/
  contDiffOn : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i)
  /-- Its velocity is opposite to the gradient. -/
  deriv_add : ∀ t i μ, ∀ x ∈ A.domain i,
    deriv (fun s => B s i x μ) t + vectorField g π L (B t) i x μ = 0

variable [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]

section

variable [MeasurableSpace M] [BorelSpace M]

/-- The curl of a smooth path of one-forms is continuous in the norm. -/
theorem continuous_curlOperator (hA : A.IsOriented) {C : FrameOneForm A} (hC : P.IsConnection C)
    {u : ℝ → OneFormSpace g P} (hu : ∀ i μ, ContDiffOn ℝ ∞
      (fun p : ℝ × Coord 3 => (u p.1).form i p.2 μ) (univ ×ˢ A.domain i)) :
    Continuous fun t => curlOperator g hA hC (u t) := by
  refine continuous_formSpace fun i μ => ?_
  have h1 : ∀ f : Coord 3 → ℝ, ContinuousOn f (A.domain i) →
      ContinuousOn (fun q : ℝ × Coord 3 => f q.2) (univ ×ˢ A.domain i) := fun f hf =>
    hf.comp continuousOn_snd fun q hq => hq.2
  have h2 : ∀ ν, ContinuousOn (fun q : ℝ × Coord 3 => C i q.2 ν) (univ ×ˢ A.domain i) := fun ν =>
    (hC.1 i ν).continuousOn.comp continuousOn_snd fun q hq => hq.2
  refine ContinuousOn.congr (f := fun q : ℝ × Coord 3 => starTwo g (covCurl C (u q.1).form) i q.2 μ)
    ?_ fun q hq => curlOperator_form hA hC (u q.1) hq.2 μ
  refine (h1 _ ((contDiffOn_sqrt_det g i).continuousOn.inv₀ fun y hy =>
    (sqrt_det_pos g hy).ne')).smul (continuousOn_finsetSum _ fun d _ =>
      (h1 _ (g.contDiffOn_gram i μ d).continuousOn).smul ?_)
  exact (((continuousOn_pderiv (A.isOpen_domain i) (hu i _) _).sub
    (continuousOn_pderiv (A.isOpen_domain i) (hu i _) _)).add
      (((h2 _).mul (hu i _).continuousOn).sub ((hu i _).continuousOn.mul (h2 _)))).sub
        (((h2 _).mul (hu i _).continuousOn).sub ((hu i _).continuousOn.mul (h2 _)))

end

/-- **Unique continuation in time.**  Two paths along the gradient that agree at one time agree at
all times, earlier and later. -/
theorem IsGradientPath.eq_of_eq (hA : A.IsOriented) {π : Perturbation A U w}
    {L : SpinLift P (U \ (∅ ∪ w))} {B B' : ℝ → FrameOneForm A} (h : IsGradientPath g π L B)
    (h' : IsGradientPath g π L B') {t₀ : ℝ} (h0 : B t₀ = B' t₀) : B = B' := by
  borelize M
  have hone := fun t => isOneForm_sub (h.isConnection t) (h'.isConnection t)
  set u : ℝ → OneFormSpace g P := fun t => OneFormSpace.mk g (B t - B' t) (hone t) with hu
  have hus : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).form i p.2 μ)
      (univ ×ˢ A.domain i) := fun i μ => (h.contDiffOn i μ).sub (h'.contDiffOn i μ)
  obtain ⟨u', -, hu', hx'⟩ := exists_hasDerivAt_formSpace hus 1
  -- the connections halfway between the two paths
  set m : ℝ → FrameOneForm A := fun t => B' t + (1 / 2 : ℝ) • (B t - B' t) with hm
  have hmc : ∀ t, P.IsConnection (m t) := fun t => isConnection_line (h'.isConnection t) (hone t) _
  have hmt : ∀ i μ, ContinuousOn (fun q : ℝ × Coord 3 => m q.1 i q.2 μ) (univ ×ˢ A.domain i) :=
    fun i μ => (h'.contDiffOn i μ).continuousOn.add
      (continuousOn_const (c := (1 / 2 : ℝ)).smul (hus i μ).continuousOn)
  set T := fun t => curlOperator g hA (hmc t)
  have heq : ∀ t, u' t = -T t (u t) -
      (gradientForm g π L (h.isConnection t) - gradientForm g π L (h'.isConnection t)) := fun t =>
    OneFormSpace.ext_chart fun i x hx μ => by
      have hd : ∀ {c : ℝ → FrameOneForm A}, IsGradientPath g π L c →
          HasDerivAt (fun s => c s i x μ) (-vectorField g π L (c t) i x μ) t := fun hc =>
        (hasDerivAt_path (hc.contDiffOn i μ) hx).differentiableAt.hasDerivAt.congr_deriv
          (eq_neg_of_add_eq_zero_left (hc.deriv_add t i μ x hx))
      have hx' := hx' 0 i x hx μ t
      simp only [zero_add, smul_eq_mul, mul_one] at hx'
      rw [hx'.unique ((hd h).fun_sub (hd h'))]
      show _ = -(T t (u t)).form i x μ - (π.gradient g L (B t) i x μ - π.gradient g L (B' t) i x μ)
      rw [curlOperator_form hA (hmc t) (u t) hx, show (u t).form = B t - B' t from rfl,
        ← starTwo_curvature_sub (h.isConnection t) (h'.isConnection t) hx]
      simp only [vectorField, Pi.add_apply]
      abel
  obtain ⟨s, hs⟩ := exists_finite_patches A
  obtain ⟨K, hK, hcurl⟩ := exists_isFrameBound_curlOperator_sub g P hA s
  obtain ⟨K', hK', hgrad⟩ := exists_norm_gradientForm_sub_le (g := g) hs π L
  have key : ∀ t, u t = 0 := by
    refine eq_zero_of_norm_add_le' (u' := u') (w := fun t => T 0 (u t)) (t₀ := t₀)
      (fun t => by simpa using hu' 0 t) (continuous_curlOperator hA (hmc 0) hus)
      (fun s t => (isSymmetric_curlOperator hA (hmc 0) _ _).symm) (fun t => ?_)
      (OneFormSpace.ext (by simp [hu, h0]))
    obtain ⟨N, hN, hb⟩ := exists_isFrameBound s (isOneForm_sub (hmc t) (hmc 0))
    refine ⟨K * (1 + N) + K', ?_⟩
    filter_upwards [eventually_isFrameBound_sub (s := s) hmt t one_pos] with r hr
    have h1 : IsFrameBound s (m 0 - m r) (1 + N) := fun a ha x hx μ => by
      have := norm_add_le_of_le (hr a ha x hx μ) (hb a ha x hx μ)
      rw [← norm_neg]
      refine le_of_eq_of_le (congrArg norm ?_) this
      simp only [Pi.sub_apply]
      abel
    have h2 := norm_apply_le_of_isFrameBound hs
      ((isSymmetric_curlOperator hA (hmc 0)).sub (isSymmetric_curlOperator hA (hmc r)))
      (K := K * (1 + N)) (by positivity)
      (fun b N' hN' hb => hcurl _ _ (hmc 0) (hmc r) _ (by positivity) h1 b N' hN' hb) (u r)
    have h3 := hgrad _ _ (h'.isConnection r) (h.isConnection r)
    rw [heq r]
    refine le_of_eq_of_le (congrArg norm ?_) ((norm_sub_le_of_le h2 h3).trans_eq (by ring))
    simp only [LinearMap.sub_apply, T]
    abel
  funext t
  exact sub_eq_zero.1 (congrArg OneFormSpace.form (key t))

end FurtherProofs.InstantonKnot
