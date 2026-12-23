/-
The solutions of a family of equations near a given one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.TermBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.NearbySolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.MovingMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.CompactChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyVelocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.OrbitChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SmallFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.ClosedCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.AdjointBound

/-!
# The solutions near a solution

On a closed four-manifold let `z` be a solution of the equations of a family of metrics, with a gap.
The solutions near `z` are gauge equivalent to sums of `z` with small forms in the slice.  If the
small solutions in the slice are parametrised by a ball, then a smooth family of solutions
parametrises the orbits near `z`.

## Main results

* `FurtherProofs.InstantonKnot.Family.eventually_exists_isSmallSolution`: the solutions near `z`.
* `FurtherProofs.InstantonKnot.Family.linearization_fderiv_eq_zero`: tangents of parametrisations.
* `FurtherProofs.InstantonKnot.Family.exists_family_of_isZeroChart`: a family which parametrises
  the orbits near `z`.
-/

open scoped Manifold ContDiff NNReal ENNReal Topology
open Set Manifold MeasureTheory Topology Filter Metric
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

/-- Two small factors. -/
private theorem hasFDerivAt_sub_apply {Λ V X Y : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Λ → X →L[ℝ] Y} {l : Λ}
    (hD : DifferentiableAt ℝ D l) (S : Y →L[ℝ] Y) {j : V → Λ × X} (h0 : j 0 = 0)
    (hj : DifferentiableAt ℝ j 0) :
    HasFDerivAt (fun s => S ((D l - D (l + (j s).1)) (j s).2)) (0 : V →L[ℝ] Y) 0 := by
  have h1 : DifferentiableAt ℝ (fun s => D (l + (j s).1)) 0 :=
    DifferentiableAt.comp (g := D) 0 (by simpa [h0] using hD) (hj.fst.const_add l)
  refine (S.hasFDerivAt.comp 0 ((h1.const_sub (D l)).hasFDerivAt.clm_apply
    hj.hasFDerivAt.snd)).congr_fderiv ?_
  ext v
  simp [h0]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} {K : Set (Λ × (M → FormSpace))}

/-- At a solution the equations for the parameters near its own are small. -/
private theorem eventually_eLpNorm_equation_le {l₀ : Λ} {A : M → FormSpace}
    (hz : (P.problem fun _ _ => ()).IsSolution (l₀, A)) {r : ℝ≥0} (hr : 0 < r) : ∀ᶠ l in 𝓝 l₀,
      eLpNorm ((P.problem fun _ _ => ()).equation (l, A)) 2 T.volume ≤ r := by
  obtain ⟨C, hC⟩ := F.imaginaryForms.exists_isEmbedded
  obtain ⟨Ψ, hΨ, hΨ'⟩ := P.exists_isSliceMap (F.theory.isCondition_of_subsingleton fun _ _ => ())
    hz.isField (by rw [hz.equation_eq_zero]; exact MemLp.zero) hC
  obtain ⟨Q, hQ, -⟩ := P.exists_perturbation_bound
  have h1 : Tendsto (fun l => ‖(Ψ (l - l₀, 0)).1‖ₑ) (𝓝 l₀) (𝓝 0) := by
    have h2 : Continuous fun l => ‖(Ψ (l - l₀, 0)).1‖ₑ :=
      (continuous_fst.comp (hΨ.continuous.comp (by fun_prop))).enorm
    refine h2.tendsto' _ _ ?_
    rw [sub_self]
    exact (congrArg (fun y => ‖y.1‖ₑ) (hΨ'.apply_zero hz)).trans enorm_zero
  filter_upwards [h1.eventually_le_const (show (0 : ℝ≥0∞) < r by exact_mod_cast hr)] with l hl
  have h3 := hΨ'.eLpNorm_equation_le hQ hz.isField.1 (l - l₀) (J := 0) (w := 0) .zero
  have h4 : (A + fun x => toForm ((0 : M → ImaginaryForm 4) x)) = A :=
    (congrArg (A + ·) (funext fun x => map_zero toForm)).trans (add_zero A)
  rw [add_sub_cancel, h4] at h3
  exact h3.trans hl

/-- **Solutions near a solution** with a gap are small solutions, up to gauge equivalence. -/
theorem eventually_exists_isSmallSolution (z : (P.problem fun _ _ => ()).SolutionSpace K) {C : ℝ≥0}
    (hC : F.HasGap z.field C) {U : Set (Λ × F.imaginaryForms.jets)} (hU : U ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 z, ∃ x ∈ U, ∃ w, P.IsSmallSolution (z.parameter, z.field) x w ∧
      y.parameter = z.parameter + x.1 ∧
        F.IsGaugeEquivalent y.field (z.field + fun p => toForm (w p)) := by
  have hz := z.isSolution
  have hA := hz.isField
  obtain ⟨Q, hQ, hD, -⟩ := P.exists_perturbation_bound
  obtain ⟨D, hD⟩ := hD z.parameter
  obtain ⟨S, hS⟩ := F.imaginaryForms.exists_isEmbedded
  obtain ⟨R, hR⟩ := F.imaginaryForms.exists_isCurvatureBound
  have h1 (l : Λ) (x : M) (hx : x ∉ P.core) := P.metric_eq_one l hx
  obtain ⟨C', hC'⟩ := QuaternionBundle.exists_isSliceBound P.isCompact_core (h1 z.parameter) hA hR
    hS hC (L := (Q z.parameter).bound) fun x => by
      have h2 : F.theory.equation (P.metric z.parameter) z.field x =
          -(Q z.parameter).toFun z.field x := by
        rw [hQ]
        exact eq_neg_of_add_eq_zero_left (congrFun hz.equation_eq_zero x)
      rw [h2, norm_neg]
      exact NNReal.coe_le_coe.2 (enorm_le_coe.1 ((Q z.parameter).enorm_le x hA.1))
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r, hr, h2⟩ := Problem.exists_eventually_isGaugeEquivalent (P := P.problem fun _ _ => ())
    P.isSmoothFamily_metric P.isCompact_core h1 T.isSlowCutoff_one hA.1 z.parameter hC' hQ hD
    ⟨contMDiff_const (c := (0 : ℝ)),
      fun R => (isClosed_le continuous_const continuous_const).isCompact, 0, fun x i => by
        rw [frameDeriv, mfderiv_const]
        exact abs_zero.le⟩
    (η := ⟨ρ / 2, (half_pos hρ).le⟩) (half_pos hρ)
  have hpar := Problem.SolutionSpace.continuous_parameter.tendsto z
  filter_upwards [hpar.eventually h2, hpar.eventually (eventually_eLpNorm_equation_le hz hr),
    hpar.eventually (Metric.ball_mem_nhds z.parameter hρ),
    Metric.closedEBall_mem_nhds z (show (0 : ℝ≥0∞) < r by exact_mod_cast hr)] with y h3 h4 h5 h6
  rw [Metric.mem_closedEBall, Problem.SolutionSpace.edist_eq, max_le_iff, max_le_iff] at h6
  have hy := y.isSolution.equation_eq_zero
  obtain ⟨J, w, hJ, hw, he, hf⟩ := h3 h4 y.field y.isSolution.isField.1
    (by rw [hy, eLpNorm_zero]; exact zero_le) h6.2.1 h6.2.2
  have h7 : z.parameter + (y.parameter - z.parameter) = y.parameter := add_sub_cancel _ _
  have hB := hA.1.add (QuaternionBundle.isConnection_toForm hw.isSmooth)
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hB.1.continuous_norm.continuousOn
  refine ⟨(y.parameter - z.parameter, J), hρU ?_, w, ⟨hw, ⟨⟨hB, b, fun x => ?_⟩, ?_, rfl⟩, ?_⟩,
    h7.symm, he⟩
  · rw [mem_ball_zero_iff, Prod.norm_mk, max_lt_iff]
    exact ⟨mem_ball_iff_norm.1 h5, (show ‖J‖ ≤ ρ / 2 from hJ).trans_lt (half_lt_self hρ)⟩
  · simpa using hb x (mem_univ x)
  · rw [h7]
    exact Problem.equation_eq_zero hQ y.isSolution.isField.1 he hy
  · rwa [h7]

variable {z : (P.problem fun _ _ => ()).SolutionSpace univ} {k : ℕ} {r : ℝ}
  {j : EuclideanSpace ℝ (Fin k) → Λ × F.imaginaryForms.jets}

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ Λ] in
/-- The solutions of a parametrisation of small ones. -/
private theorem exists_apply_eq (hr : 0 < r)
    (hj : IsZeroChart (fun x => ∃ w, P.IsSmallSolution (z.parameter, z.field) x w) univ r j) :
    ∃ (γ : EuclideanSpace ℝ (Fin k) → (P.problem fun _ _ => ()).SolutionSpace univ)
      (w : EuclideanSpace ℝ (Fin k) → M → ImaginaryForm 4), γ 0 = z ∧ ∀ s ∈ ball 0 r,
        P.IsSmallSolution (z.parameter, z.field) (j s) (w s) ∧
          (γ s).parameter = z.parameter + (j s).1 ∧
            (γ s).field = z.field + fun x => toForm (w s x) := by
  classical
  choose! w hw using fun s (hs : s ∈ ball 0 r) => hj.apply hs
  let γ (s : EuclideanSpace ℝ (Fin k)) : (P.problem fun _ _ => ()).SolutionSpace univ :=
    if hs : s ∈ ball 0 r then ⟨_, (hw s hs).isSolution, mem_univ _⟩ else z
  have hγ (s) (hs : s ∈ ball 0 r) : γ s = ⟨_, (hw s hs).isSolution, mem_univ _⟩ := dif_pos hs
  refine ⟨γ, w, ?_, fun s hs => ⟨hw s hs, by rw [hγ s hs]; rfl, by rw [hγ s hs]; rfl⟩⟩
  have h0 := mem_ball_self (x := (0 : EuclideanSpace ℝ (Fin k))) hr
  have h1 := (hw 0 h0).isJet
  rw [hj.apply_zero] at h1
  have h2 : w 0 = 0 := h1.section_eq .zero
  rw [hγ 0 h0]
  refine Subtype.ext (Prod.ext ?_ (funext fun x => ?_))
  · simp [hj.apply_zero, Problem.SolutionSpace.parameter]
  · simp [h2, Problem.SolutionSpace.field]

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ Λ] [I.Boundaryless] in
/-- At small solutions only the change of the gauge fixing remains of the equation. -/
private theorem exists_apply_eq_sub {z : Λ × (M → FormSpace)}
    {Ψ : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hΨ : (P.problem fun _ _ => ()).IsSliceMap z Ψ)
    {D : Λ → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hD : ∀ l (J : F.imaginaryForms.jets) w, F.imaginaryForms.IsJet J.1 w → ∀ᵐ x ∂T.volume,
      toForm (D l J x) = (F.stretch (P.metric l)).deformation ((P.metric l).components z.2)
        ((P.metric l).components fun y => toForm (w y)) x) :
    ∃ S : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume,
      ∀ x w, P.IsSmallSolution z x w → (Ψ x).1 = S ((D z.1 - D (z.1 + x.1)) x.2) := by
  let S : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 :=
    imaginaryPart ∘L scalarPart ∘L toForm.toContinuousLinearMap
  refine ⟨S.compLpL 2 T.volume, fun ⟨l, J⟩ w hw => Lp.ext ?_⟩
  filter_upwards [(hΨ.apply_eq l hw.isJet).1, hD z.1 _ w hw.isJet, hD (z.1 + l) _ w hw.isJet,
    S.coeFn_compLpL ((D z.1 - D (z.1 + l)) J), Lp.coeFn_sub (D z.1 J) (D (z.1 + l) J)]
    with x a1 a2 a3 a4 a5
  have b1 : toForm ((Ψ (l, J)).1 x) = scalarPart (toForm (D z.1 J x)) := by
    rw [a2, ← QuaternionBundle.fixing_eq]
    exact a1.trans ((congrArg (· + _) (congrFun hw.isSolution.equation_eq_zero x)).trans
      (zero_add _))
  have b2 : scalarPart (toForm (D (z.1 + l) J x)) = 0 := by
    rw [a3, ← QuaternionBundle.fixing_eq]
    exact congrFun hw.fixing_eq_zero x
  rw [← imaginaryPart_toForm ((Ψ (l, J)).1 x), b1]
  refine Eq.trans (congrArg imaginaryPart ?_) a4.symm
  show _ = scalarPart (toForm ((D z.1 J - D (z.1 + l) J : Lp (ImaginaryForm 4) 2 T.volume) x))
  rw [a5, Pi.sub_apply, map_sub, map_sub, b2, sub_zero]

/-- **The tangents** of a parametrisation of small solutions solve the linearised problem. -/
theorem linearization_fderiv_eq_zero (hr : 0 < r)
    (hj : IsZeroChart (fun x => ∃ w, P.IsSmallSolution (z.parameter, z.field) x w) univ r j)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization (z.parameter, z.field) L)
    (v : EuclideanSpace ℝ (Fin k)) : L (fderiv ℝ j 0 v) = 0 := by
  have hz := z.isSolution
  have hA := hz.isField
  obtain ⟨C, hC⟩ := F.imaginaryForms.exists_isEmbedded
  obtain ⟨Ψ, hΨ, hΨ'⟩ := P.exists_isSliceMap (F.theory.isCondition_of_subsingleton fun _ _ => ())
    hA (by rw [hz.equation_eq_zero]; exact MemLp.zero) hC
  have h1 := hΨ.differentiable two_ne_zero 0
  rw [hL.eq (P.isLinearization hA hΨ' h1)]
  obtain ⟨-, D, hD, -, hD'⟩ := QuaternionBundle.exists_contDiff_deformation P.isSmoothFamily_metric
    P.isCompact_core (fun l _ hx => P.metric_eq_one l hx) (A := fun _ => z.field)
      hA.1.1.isSmoothFamily (fun _ => hA.1) hA.1 hA.2 fun _ _ _ => rfl
  obtain ⟨S, hS⟩ := exists_apply_eq_sub hΨ' hD'
  have h2 : DifferentiableAt ℝ j 0 :=
    (hj.contDiffOn.contDiffAt (ball_mem_nhds 0 hr)).differentiableAt (by simp)
  have h3 : HasFDerivAt (fun s => Ψ (j s)) (fderiv ℝ Ψ 0 ∘L fderiv ℝ j 0) 0 :=
    HasFDerivAt.comp (g := Ψ) 0 (by rw [hj.apply_zero]; exact h1.hasFDerivAt) h2.hasFDerivAt
  have h4 := (hasFDerivAt_sub_apply (hD.differentiable (by simp) z.parameter) S hj.apply_zero
    h2).congr_of_eventuallyEq (eventually_of_mem (ball_mem_nhds 0 hr) fun s hs =>
      let ⟨w, hw⟩ := hj.apply hs; hS (j s) w hw)
  exact Prod.ext (DFunLike.congr_fun (h3.fst.unique h4) v) rfl

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ Λ] in
/-- The derivative of a family of sums with one solution. -/
private theorem velocity_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {γ : X → (P.problem fun _ _ => ()).SolutionSpace K} {j : X → Λ × F.imaginaryForms.jets} {s : X}
    (hj : DifferentiableAt ℝ j s) {z : Λ × (M → FormSpace)}
    (h : ∀ᶠ u in 𝓝 s, F.theory.IsTranslate z (j u) ((γ u).parameter, (γ u).field)) (v : X) :
    Problem.SolutionSpace.velocity γ s v =
      ((fderiv ℝ j s v).1, F.imaginaryForms.jetValue (fderiv ℝ j s v).2) := by
  have h1 : HasFDerivAt (fun u => ((γ u).parameter, F.theory.difference (γ s).field (γ u).field))
      ((ContinuousLinearMap.fst ℝ _ _ ∘L fderiv ℝ j s).prod
        (F.imaginaryForms.jetValue ∘L .snd ℝ _ _ ∘L fderiv ℝ j s)) s := by
    refine ((hj.hasFDerivAt.fst.const_add z.1).prodMk (F.imaginaryForms.jetValue.hasFDerivAt.comp s
      (hj.hasFDerivAt.snd.sub_const (j s).2))).congr_of_eventuallyEq ?_
    filter_upwards [h] with u hu
    exact Prod.ext hu.fst_eq (Theory.IsTranslate.difference_eq h.self_of_nhds hu)
  rw [Problem.SolutionSpace.velocity, h1.fderiv]
  rfl

/-- **The solutions near a solution** with a gap, if the small solutions are parametrised. -/
theorem exists_family_of_isZeroChart [(P.problem fun _ _ => ()).IsInvariant univ] {C : ℝ≥0}
    (hC : F.HasGap z.field C) (hr : 0 < r)
    (hj : IsZeroChart (fun x => ∃ w, P.IsSmallSolution (z.parameter, z.field) x w) univ r j) :
    ∃ ρ > 0, ∃ γ : EuclideanSpace ℝ (Fin k) → (P.problem fun _ _ => ()).SolutionSpace univ,
      γ 0 = z ∧ F.forms.IsSmoothFamily (ball 0 ρ) (fun s => (γ s).field) ∧
        ContDiffOn ℝ ∞ (fun s => (γ s).parameter) (ball 0 ρ) ∧
          IsOpenEmbedding ((ball 0 ρ).domRestrict fun s =>
            (OrbitSpace.mk (γ s) : OrbitSpace F.boundedGaugeGroup _)) ∧
          ∀ v, Problem.SolutionSpace.velocity γ 0 v =
            ((fderiv ℝ j 0 v).1, F.imaginaryForms.jetValue (fderiv ℝ j 0 v).2) := by
  have hA := z.isSolution.isField
  obtain ⟨γ, w, h0, hγ⟩ := exists_apply_eq hr hj
  have hw := isSmoothFamily_of_isSmallSolution hA isOpen_ball hj.contDiffOn fun s hs => (hγ s hs).1
  have hf : F.forms.IsSmoothFamily (ball 0 r) fun s => (γ s).field := by
    refine (hA.1.1.isSmoothFamily.add (QuaternionBundle.isParallel_toForm.isSmoothFamily
      hw)).congr fun s hs x => ?_
    exact congrFun (hγ s hs).2.2 x
  have hp : ContDiffOn ℝ ∞ (fun s => (γ s).parameter) (ball 0 r) :=
    (contDiffOn_const.add (contDiff_fst.comp_contDiffOn hj.contDiffOn)).congr fun s hs =>
      (hγ s hs).2.1
  have hcont := (Problem.SolutionSpace.locallyLipschitzOn isOpen_ball hf hp).continuousOn
  -- the orbits on a small ball are different
  have h1 (l : Λ) (x : M) (hx : x ∉ P.core) := P.metric_eq_one l hx
  obtain ⟨B, hB⟩ := T.exists_isSobolevPiece_of_isCompact isCompact_univ
  obtain ⟨R, hR, h2⟩ := Problem.exists_eventually_eq (P := P.problem fun _ _ => ())
    P.isSmoothFamily_metric P.isCompact_core h1 T.isSlowCutoff_one hA.1 z.parameter
      (F.imaginaryForms.isEmbedded hB) fun φ hφ => hC.eLpNorm_four_le hB hA.1.2 hφ
  have h3 : ContinuousAt j 0 := hj.contDiffOn.continuousOn.continuousAt (ball_mem_nhds 0 hr)
  have h4 : Tendsto (fun s => z.parameter + (j s).1) (𝓝 0) (𝓝 z.parameter) := by
    simpa [hj.apply_zero] using h3.fst.tendsto.const_add z.parameter
  have h5 : ∀ᶠ s in 𝓝 0, ‖(j s).2‖ < R := by
    refine h3.snd.norm.eventually_lt_const ?_
    simpa [hj.apply_zero] using hR
  obtain ⟨δ, hδ, hδ'⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (ball_mem_nhds 0 hr) (inter_mem (h4.eventually h2) h5))
  have hinj : ∀ s ∈ closedBall 0 δ, ∀ t ∈ closedBall 0 δ,
      (∃ g : F.boundedGaugeGroup, g • γ s = γ t) → s = t := fun s hs t ht h => by
    obtain ⟨h6, h7⟩ := Problem.SolutionSpace.exists_smul_eq_iff.1 h
    obtain ⟨hs, hs', hs''⟩ := hδ' hs
    obtain ⟨ht, -, ht''⟩ := hδ' ht
    obtain ⟨a1, a2, a3⟩ := hγ s hs
    obtain ⟨b1, b2, b3⟩ := hγ t ht
    rw [a2, b2] at h6
    rw [a3, b3] at h7
    exact hj.injOn hs ht (Prod.ext (add_left_cancel h6) (hs' _ _ _ _ a1.isJet b1.isJet hs''.le
      ht''.le a1.fixing_eq_zero (h6 ▸ b1.fixing_eq_zero) h7))
  -- they are all orbits near the given one
  have hnear : ∀ᶠ y in 𝓝 z, ∃ u ∈ closedBall 0 δ, ∃ g : F.boundedGaugeGroup, g • γ u = y := by
    filter_upwards [eventually_exists_isSmallSolution z hC
      (hj.eventually_mem_image (closedBall_mem_nhds 0 hδ))] with y ⟨x, hx, v, hv, hy, hy'⟩
    obtain ⟨u, hu, rfl⟩ := hx ⟨v, hv⟩
    obtain ⟨a1, a2, a3⟩ := hγ u (hδ' hu).1
    obtain rfl := a1.isJet.section_eq hv.isJet
    refine ⟨u, hu, Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨a2.trans hy.symm, ?_⟩⟩
    rw [a3]
    exact F.theory.equivalence.symm hy'
  have h6 : ∀ᶠ s in 𝓝 0, s ∈ closedBall 0 δ ∧ ∀ᶠ y in 𝓝 (γ s),
      ∃ u ∈ closedBall 0 δ, ∃ g : F.boundedGaugeGroup, g • γ u = y :=
    (Filter.Eventually.and (closedBall_mem_nhds 0 hδ) ((hcont.continuousAt
      (ball_mem_nhds 0 hr)).eventually (by rw [h0]; exact eventually_eventually_nhds.2 hnear)))
  obtain ⟨ρ, hρ, hρ'⟩ := nhds_basis_ball.mem_iff.1 h6
  have h7 : ball 0 ρ ⊆ ball (0 : EuclideanSpace ℝ (Fin k)) r := fun s hs => (hδ' (hρ' hs).1).1
  refine ⟨ρ, hρ, γ, h0, hf.mono h7, hp.mono h7, isOpenEmbedding_mk isOpen_ball (hcont.mono h7)
    (fun s hs t ht => hinj s (hρ' hs).1 t (hρ' ht).1) fun s hs N hN => eventually_exists_smul_eq
      (isCompact_closedBall 0 δ) (hcont.mono fun s hs => (hδ' hs).1) hinj (hρ' hs).1 (hρ' hs).2 hN,
    velocity_eq ((hj.contDiffOn.contDiffAt (ball_mem_nhds 0 hr)).differentiableAt (by simp))
      (eventually_of_mem (ball_mem_nhds 0 hr) fun u hu =>
        ⟨w u, (hγ u hu).1.isJet, Prod.ext (hγ u hu).2.1 (hγ u hu).2.2⟩)⟩

end FurtherProofs.InstantonKnot.Family
