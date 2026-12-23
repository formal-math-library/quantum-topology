/-
Families of trajectories from parametrisations of the solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LocalConjugate
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Invariance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.DualCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ExistsVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.OpenRegularity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SmoothChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrajectoryEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrajectoryFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.VariationDecay
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.GapTransform

/-!
# Families of trajectories from parametrisations of the solutions

A smooth parametrisation of the solutions near a trajectory, up to gauge equivalence, gives a smooth
family of trajectories.  The variations of this family are the transforms of the tangent vectors of
the parametrisation.

## Main definition

* `FurtherProofs.InstantonKnot.Problem.tangentVector γ s v`: the derivative of a parametrisation,
  up to covariant derivatives.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.deformation_add_deriv_eq_zero`: tangent vectors solve
  the linearised equation.
* `FurtherProofs.InstantonKnot.SliceTerm.IsTrajectory.exists_isTrajectoryChart`: the family.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Manifold Filter Module MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {k : ℕ}

/-- **The tangent vector** at `γ s` in the direction `v` of the parameters: the derivative of the
parametrisation up to covariant derivatives. -/
def Problem.tangentVector {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem F.theory Λ Φ}
    {K : Set (Λ × (M → FormSpace))} (γ : EuclideanSpace ℝ (Fin k) → P.SolutionSpace K)
    (s v : EuclideanSpace ℝ (Fin k)) : Λ × F.imaginaryForms.smoothSections :=
  ∑ i, transition γ s v i • P.frameAt ((γ s).parameter, (γ s).field) k i

namespace Perturbation

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {P : Perturbation F}
  {A : M → FormSpace}

/-- **Tangent vectors** solve the linearised equation at each point. -/
theorem deformation_add_deriv_eq_zero
    {L : Unit × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : P.problem.IsLinearization ((), A) L) (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C) {y : Unit × F.imaginaryForms.smoothSections}
    (hy : y ∈ P.problem.tangentSpace ((), A)) (x : M) :
    F.deformation A (Problem.direction y).2 x + P.deriv A (Problem.direction y).2 x = 0 := by
  have h1 := (mem_tangentSpace_iff hL hA hb hC).1 hy
  have hJ := MetricBundle.isJet_smoothJet y.2
  have ha : F.IsConnection (Problem.direction y).2 := isConnection_toForm hJ.isSmooth
  refine MetricBundle.eqOn_of_ae_eq isOpen_univ
    (fun x _ => (P.isSmooth_deformation_add_deriv hA ha).isSmoothAt x)
    (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x) ?_ (mem_univ x)
  filter_upwards [P.toForm_sliceDeriv hA hb hC hJ,
    Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h2 h3 _
  rw [h1, h3] at h2
  exact h2.symm.trans (map_zero _)

variable {K : Set (Unit × (M → FormSpace))}
  {γ : EuclideanSpace ℝ (Fin k) → P.problem.SolutionSpace K} {s : EuclideanSpace ℝ (Fin k)}
  (h : P.IsRegularPoint k (γ s).field) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
include h hC

private theorem tangentVector_mem (v : EuclideanSpace ℝ (Fin k)) :
    Problem.tangentVector γ s v ∈ P.problem.tangentSpace ((), (γ s).field) :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((h.isFrameAt (γ s).isSolution.isField
    hC).span_eq.le (Submodule.subset_span (mem_range_self i)))

/-- **Transforms of the tangent vectors** are linearly independent. -/
private theorem linearIndependent_conjForm {u : M → ℍ[ℝ]} (hu : ∀ x, u x ≠ 0)
    (hL : Function.Injective (Problem.transition γ s)) : LinearIndependent ℝ fun j =>
      conjForm u (Problem.direction (Problem.tangentVector γ s (EuclideanSpace.single j 1))).2 := by
  let c : (M → FormSpace) →ₗ[ℝ] M → FormSpace :=
    { toFun := conjForm u
      map_add' a b := funext fun x => PiLp.ext fun i => by simp [conjForm, mul_add, add_mul]
      map_smul' := conjForm_smul u }
  let b : (Fin k → ℝ) →ₗ[ℝ] Unit × F.imaginaryForms.smoothSections :=
    Fintype.linearCombination ℝ (P.problem.frameAt ((), (γ s).field) k)
  let G : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] M → FormSpace := c ∘ₗ .snd ℝ Unit _ ∘ₗ
    Problem.direction ∘ₗ b ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toLinearMap ∘ₗ
      (Problem.transition γ s).toLinearMap
  have hG : G.ker = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv => by
    set y := b (Problem.transition γ s v).ofLp
    have h1 : y.2 = 0 := Subtype.ext (funext fun x => toForm.injective (PiLp.ext fun i => by
      have h2 : (u x)⁻¹ * toForm (y.2.1 x) i * u x = 0 :=
        congrArg (fun a : FormSpace => a i) (congrFun hv x)
      simpa [hu x] using h2))
    have h2 : ∑ l, Problem.transition γ s v l • P.frameValue k (γ s).field l = 0 := by
      have h3 := congrArg (F.imaginaryForms.jetValue ∘ F.imaginaryForms.smoothJet) h1
      simpa [y, b, Fintype.linearCombination_apply, Prod.snd_sum, frameValue] using h3
    exact hL ((PiLp.ext fun l => Fintype.linearIndependent_iff.1
      (h.orthonormal (γ s).isSolution.isField hC).linearIndependent _ h2 l).trans (map_zero _).symm)
  have h1 := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.linearIndependent.map' G hG
  simpa [G, c, b, Function.comp_def, Fintype.linearCombination_apply,
    Problem.tangentVector] using h1

end Perturbation

end Tangent

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : MetricFrame I M n} {F : QuaternionBundle T} {u : P → M → ℍ[ℝ]}
  {A : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {s : P}

/-- The derivatives of unit quaternions. -/
private theorem re_inv_mul_fderiv {f : P → ℍ[ℝ]} (hf : DifferentiableAt ℝ f s)
    (h : ∀ᶠ q in 𝓝 s, ‖f q‖ = 1) (v : P) : ((f s)⁻¹ * fderiv ℝ f s v).re = 0 := by
  have h1 := DFunLike.congr_fun (hf.hasFDerivAt.norm_sq.unique ((hasFDerivAt_const (1 : ℝ)
    s).congr_of_eventuallyEq (h.mono fun q hq => by simp [hq]))) v
  simp only [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, h.self_of_nhds]
  simp [Quaternion.inner_def, Quaternion.re_mul] at h1 ⊢
  linarith

/-- **Gauge transformations of families** carry derivatives to derivatives, up to covariant
derivatives. -/
private theorem exists_gaugePart (hU : IsOpen U) (hu : F.IsSmoothFamily U u)
    (hu' : ∀ s ∈ U, u s ∈ F.gaugeGroup) (hA : F.forms.IsSmoothFamily U A) (hs : s ∈ U) {v : P}
    {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {ξ : M → ℍ[ℝ]} (hξ : F.IsSmooth ξ)
    (hξ0 : ∀ x, (ξ x).re = 0) (h : variation A s v = b + F.covForm (A s) ξ) :
    ∃ η, F.IsSmooth η ∧ (∀ x, (η x).re = 0) ∧ ∀ x, conjForm (u s) b x =
      F.covForm (F.gaugeTransform (u s) (A s)) η x +
        fderiv ℝ (fun s => F.gaugeTransform (u s) (A s) x) s v := by
  have hus := hu' s hs
  have h0 := ne_zero_of_mem_gaugeGroup hus
  let ζ (x : M) : ℍ[ℝ] := (u s x)⁻¹ * ξ x * u s x
  let θ (x : M) : ℍ[ℝ] := (u s x)⁻¹ * fderiv ℝ (fun s => u s x) s v
  have h1 : F.IsSmooth ζ := isSmooth_mul (isSmooth_mul (inv_mem_gaugeGroup hus).1 hξ) hus.1
  have h2 : F.IsSmooth θ := isSmooth_mul (inv_mem_gaugeGroup hus).1 ((hu.fderiv hU v).isSmooth hs)
  have h3 : F.IsSmooth (ζ + θ) := h1.add h2
  refine ⟨(-1 : ℝ) • (ζ + θ), h3.const_smul (-1), fun x => ?_, fun x => PiLp.ext fun i => ?_⟩
  · have h4 : (θ x).re = 0 := re_inv_mul_fderiv (((hu.contDiffOn x).contDiffAt
      (hU.mem_nhds hs)).differentiableAt (by simp)) (eventually_of_mem (hU.mem_nhds hs)
        fun q hq => (hu' q hq).2 x) v
    have h5 : (ζ x).re = (u s x * ((u s x)⁻¹ * ξ x)).re := by
      simp only [ζ, Quaternion.re_mul]
      ring
    rw [mul_inv_cancel_left₀ (h0 x), hξ0] at h5
    simp [h4, h5]
  · have h4 : fderiv ℝ (fun s => A s x) s v = b x + F.covForm (A s) ξ x := congrFun h x
    have h5 : F.covForm (F.gaugeTransform (u s) (A s)) ζ x i = _ :=
      covForm_gaugeTransform (hus.1.isSmoothAt x) (h0 x) (hξ.isDiffAt x) i
    rw [fderiv_gaugeTransform hU hu hu' hA hs, h4, covForm_smul _ h3, covForm_add _ h1 h2]
    simp only [Pi.smul_apply, Pi.add_apply, PiLp.add_apply, PiLp.smul_apply, h5, conjForm, mul_add,
      add_mul]
    module

end Family

namespace SliceTerm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Gauge transformations between bounded connections have bounded derivatives. -/
private theorem mem_boundedGaugeGroup {A : ℝ × N → FormSpace} {u : F.cylinder.gaugeGroup}
    (hA : ∃ K, ∀ p, ‖A p‖ ≤ K) (hB : ∃ K, ∀ p, ‖F.cylinder.gaugeTransform u.1 A p‖ ≤ K) :
    u ∈ F.cylinder.boundedGaugeGroup := by
  obtain ⟨K, hK⟩ := hA
  obtain ⟨K', hK'⟩ := hB
  refine ⟨(K + K').toNNReal, fun p i => le_trans ?_ (Real.le_coe_toNNReal _)⟩
  have h1 := congrArg (u.1 p * ·) (gaugeTransform_apply (F := F.cylinder) u.1 A p i)
  simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup u.2 p), one_mul] at h1
  rw [← sub_eq_iff_eq_add'.2 h1, add_comm K]
  refine norm_sub_le_of_le ?_ ?_
  · rw [norm_mul, u.2.2, one_mul]
    exact (PiLp.norm_apply_le _ i).trans (hK' p)
  · rw [norm_mul, u.2.2, mul_one]
    exact (PiLp.norm_apply_le _ i).trans (hK p)

variable [I.Boundaryless] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [SecondCountableTopology N] {S : SliceTerm F}

/-- **Transforms of tangent vectors** decay. -/
private theorem isVariation_conjForm {A : ℝ × N → FormSpace} {u : ℝ × N → ℍ[ℝ]} {k : ℕ}
    (h : S.line.IsRegularPoint k A) (hA : F.cylinder.theory.IsField A)
    (hu : u ∈ F.cylinder.gaugeGroup) (hB : S.HasNondegenerateEnds (F.cylinder.gaugeTransform u A))
    {C : ℝ≥0} (hC : F.cylinder.imaginaryForms.IsEmbedded C)
    {y : Unit × F.cylinder.imaginaryForms.smoothSections}
    (hy : y ∈ S.line.problem.tangentSpace ((), A)) :
    S.IsVariation (F.cylinder.gaugeTransform u A) (conjForm u (Problem.direction y).2) := by
  obtain ⟨L, hL, -⟩ := h
  have hJ := MetricBundle.isJet_smoothJet y.2
  have hv : F.cylinder.IsConnection (Problem.direction y).2 := isConnection_toForm hJ.isSmooth
  refine hB.isVariation (hv.conjForm hu) (fun p => PiLp.ext fun i => ?_) ?_
  · rw [deformation_gaugeTransform (hu.1.isSmoothAt p) (ne_zero_of_mem_gaugeGroup hu p)
      (hv.1.isDiffAt p), line_deriv_gaugeTransform hA.1 hv hu]
    have h1 := congrArg (fun b : FormSpace => (u p)⁻¹ * b i * u p)
      (Perturbation.deformation_add_deriv_eq_zero hL hA.1 hA.2 hC hy p)
    simpa [conjForm, mul_add, add_mul] using h1
  · have h1 : MemLp (Problem.direction y).2 2 T.cylinder.volume :=
      (toForm (n := 4)).toContinuousLinearMap.comp_memLp' ((Lp.memLp
        (F.cylinder.imaginaryForms.jetValue (F.cylinder.imaginaryForms.smoothJet y.2))).ae_eq
          hJ.fst_ae_eq)
    exact h1.congr_norm (hv.conjForm hu).1.stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun p => (norm_conjForm (hu.2 p)).symm)

/-- **A smooth parametrisation of the solutions near a trajectory** gives a family of trajectories,
whose variations are the transforms of the tangent vectors. -/
theorem IsTrajectory.exists_isTrajectoryChart {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hE : finrank ℝ E = 3) (hS : S.IsRegular)
    (ha : S.IsTrajectory X Y a) {k : ℕ} {κ : ℝ≥0} {r : ℝ}
    {w : EuclideanSpace ℝ (Fin k) → ℝ × N → FormSpace} (hw : S.IsSolutionChart (pathForm a) κ r w)
    {K : Set (Unit × (ℝ × N → FormSpace))} [S.line.problem.IsInvariant K]
    {γ : EuclideanSpace ℝ (Fin k) → S.line.problem.SolutionSpace K}
    (hγ : Problem.IsSmoothChart (Metric.ball 0 r) γ)
    (h : ∀ s ∈ Metric.ball 0 r, (γ s).field = pathForm a + w s)
    (hreg : ∀ s ∈ Metric.ball 0 r, S.line.IsRegularPoint k (γ s).field) :
    ∃ φ : EuclideanSpace ℝ (Fin k) → ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ],
      S.IsTrajectoryChart X Y (Metric.ball 0 r) φ ∧ ∀ s ∈ Metric.ball 0 r, (w s = 0 → φ s = a) ∧
        ∃ u : F.cylinder.boundedGaugeGroup,
          F.cylinder.gaugeTransform u.1.1 (γ s).field = pathForm (φ s) ∧
          (LinearIndependent ℝ fun j => conjForm u.1.1 (Problem.direction
            (Problem.tangentVector γ s (EuclideanSpace.single j 1))).2) ∧ ∀ v,
            S.IsVariation (pathForm (φ s))
              (conjForm u.1.1 (Problem.direction (Problem.tangentVector γ s v)).2) ∧
            ∃ ξ, F.cylinder.IsSmooth ξ ∧ (∀ p, (ξ p).re = 0) ∧ ∀ p,
              conjForm u.1.1 (Problem.direction (Problem.tangentVector γ s v)).2 p =
                F.cylinder.covForm (pathForm (φ s)) ξ p +
                  headForm 3 ℍ[ℝ] (fderiv ℝ (fun s => φ s p.1 p.2) s v) := by
  have hU : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) r) := Metric.isOpen_ball
  obtain ⟨D, hD⟩ := T.exists_isSobolevPiece_cylinder
  have hC := F.cylinder.imaginaryForms.isEmbedded hD
  obtain ⟨u, φ, hu, hφ, h1⟩ := ha.exists_family hE hw
  have hug (s) (hs : s ∈ Metric.ball 0 r) : u s ∈ F.cylinder.gaugeGroup := (h1 s hs).1
  have hg {s} (hs : s ∈ Metric.ball 0 r) :
      F.cylinder.gaugeTransform (u s) (γ s).field = pathForm (φ s) := by
    rw [h s hs]
    exact (h1 s hs).2.2.1
  have hn {s} (hs : s ∈ Metric.ball 0 r) : S.HasNondegenerateEnds (pathForm (φ s)) :=
    let ⟨_, _, ht⟩ := (h1 s hs).2.2.2
    ht.hasNondegenerateEnds hE hS
  have hA (s : EuclideanSpace ℝ (Fin k)) := (γ s).isSolution.isField
  have hv {s} (hs : s ∈ Metric.ball 0 r) (v : EuclideanSpace ℝ (Fin k)) :
      S.IsVariation (pathForm (φ s))
        (conjForm (u s) (Problem.direction (Problem.tangentVector γ s v)).2) ∧
      ∃ ξ, F.cylinder.IsSmooth ξ ∧ (∀ p, (ξ p).re = 0) ∧ ∀ p,
        conjForm (u s) (Problem.direction (Problem.tangentVector γ s v)).2 p =
          F.cylinder.covForm (pathForm (φ s)) ξ p +
            headForm 3 ℍ[ℝ] (fderiv ℝ (fun s => φ s p.1 p.2) s v) := by
    have hB := hn hs
    rw [← hg hs] at hB ⊢
    refine ⟨isVariation_conjForm (hreg s hs) (hA s) (hug s hs) hB hC
      (Perturbation.tangentVector_mem (hreg s hs) hC v), ?_⟩
    obtain ⟨ξ, hξ, hξ0, h2⟩ := hγ.exists_gaugePart s hs v
    have h3 : ∑ i, Problem.transition γ s v i • Problem.direction
        (S.line.problem.frameAt ((γ s).parameter, (γ s).field) k i) =
          Problem.direction (Problem.tangentVector γ s v) := by
      simp [Problem.tangentVector]
    rw [h3] at h2
    obtain ⟨η, hη, hη0, h4⟩ := exists_gaugePart hU hu hug hγ.isSmoothFamily hs hξ hξ0
      (congrArg Prod.snd h2)
    refine ⟨η, hη, hη0, fun p => (h4 p).trans (congrArg _ ?_)⟩
    have h5 := (((hφ.contDiffOn p).contDiffAt (hU.mem_nhds hs)).differentiableAt
      (by simp)).hasFDerivAt
    rw [(((headForm 3 ℍ[ℝ]).toContinuousLinearMap.hasFDerivAt.comp s h5).congr_of_eventuallyEq
      (eventually_of_mem (hU.mem_nhds hs) fun q hq => congrFun (hg hq) p)).fderiv]
    rfl
  have hl {s} (hs : s ∈ Metric.ball 0 r) : LinearIndependent ℝ fun j => conjForm (u s)
      (Problem.direction (Problem.tangentVector γ s (EuclideanSpace.single j 1))).2 := by
    obtain ⟨L, hL⟩ := hγ.velocity s hs
    refine Perturbation.linearIndependent_conjForm (hreg s hs) hC
      (ne_zero_of_mem_gaugeGroup (hug s hs)) ?_
    rw [Problem.transition, hL.fderiv]
    exact L.injective
  refine ⟨φ, ⟨hU, fun s hs t ht hst => ?_, hφ, fun hs => (h1 _ hs).2.2.2, fun {s} hs => ?_,
    fun hs => ⟨_, hl hs, fun j => hv hs (EuclideanSpace.single j 1)⟩, ⟨pathForm a, w, u,
      hw.isDecayingFamily, hu, fun s hs => ⟨hug s hs, (h1 s hs).2.2.1⟩⟩⟩, fun s hs =>
        ⟨fun hw0 => ?_, ⟨⟨u s, hug s hs⟩, ?_⟩, hg hs, hl hs, hv hs⟩⟩
  · refine hγ.injective s hs t ht (Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨rfl, ?_⟩)
    have h2 : F.cylinder.IsGaugeEquivalent (γ t).field (pathForm (φ t)) := ⟨u t, hug t ht, hg ht⟩
    rw [← hst] at h2
    exact .trans ⟨u s, hug s hs, hg hs⟩ h2.symm
  · rw [← hg hs]
    exact IsRegularAt.gaugeTransform (fun hA hb C hC => (hreg s hs).isFredholm_sliceDeriv hA hb hC)
      (hA s).1 (hA s).2 (hug s hs)
  · obtain ⟨hu0, hu1, h2, -⟩ := h1 s hs
    have h3 (p : ℝ × N) : F.cylinder.deriv 0 (u s) p = 0 := by
      have h4 : F.cylinder.gaugeTransform (u s) (pathForm a + w s) p 0 = 0 :=
        congrArg (fun b : FormSpace => b 0) (congrFun h2 p)
      rw [hw0, add_zero, gaugeTransform_apply, show pathForm a p 0 = 0 from rfl, mul_zero, zero_mul,
        zero_add] at h4
      exact (mul_eq_zero_iff_left (inv_ne_zero (ne_zero_of_mem_gaugeGroup hu0 p))).1 h4
    have h4 : u s = 1 := by
      funext p
      have h5 (t : ℝ) : HasDerivAt (fun t => u s (t, p.2)) 0 t := by
        rw [← h3 (t, p.2)]
        exact MetricBundle.hasDerivAt_cylinder (hu0.1.isDiffAt (t, p.2))
      exact tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (is_const_of_deriv_eq_zero
        (fun t => (h5 t).differentiableAt) (fun t => (h5 t).deriv) t p.1).symm) (hu1 p.2)
    rw [hw0, add_zero, h4, gaugeTransform_one] at h2
    exact (congrArg timeSlice h2).symm
  · obtain ⟨C, hC⟩ := (hn hs).orderSize_le 0
    refine mem_boundedGaugeGroup (hA s).2 ⟨C, fun p => ?_⟩
    rw [hg hs]
    exact enorm_le_coe.1 ((MetricBundle.orderSize_zero ..).symm.trans_le (hC p))

end SliceTerm

end FurtherProofs.InstantonKnot
