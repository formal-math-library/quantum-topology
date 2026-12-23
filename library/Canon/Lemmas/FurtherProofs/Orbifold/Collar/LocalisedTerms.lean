/-
Cylinder functions can be localised along paths of connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Collar.DenseTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Collar.Localisation
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.DetectingSequence
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LocalTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.ReturnTimes

/-!
# Localised cylinder functions

The combinations of cylinder functions can be localised at almost all times of a path of
connections: countably many cylinder functions detect all one-forms, and at almost all times the
values of the functions of their holonomies are rarely taken again.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.areLocalisable`: cylinder functions.
* `FurtherProofs.Orbifold.SliceTerm.AreDense.areLocalisable`: dense sequences.
-/

open scoped Manifold NNReal Quaternion RealInnerProductSpace
open Set Filter MeasureTheory TopologicalSpace
open FarTopology.InstantonClosed (discVariation)
open InstantonFloer.Closed (CylinderData OrientedFrame Form)
open FurtherProofs.InstantonKnot (Plane pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart SliceTerm

/-- The mean of the square of the gradient of a combination along a path. -/
private theorem SliceTerm.integral_norm_sq_combination_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
    [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
    {T : MetricFrame I N 3} {F : QuaternionBundle T} {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnectionPath a) {K : Set ℝ} (hK : IsCompact K) {n : ℕ} (S : Fin n → SliceTerm F)
    (r : Fin n → ℝ) {δ : ℝ}
    (hS : ∀ i, ∫ t in K, ∫ x, ‖(S i).toFun (a t) x‖ ^ 2 ∂T.volume ≤ δ) :
    ∫ t in K, ∫ x, ‖(combination S r).toFun (a t) x‖ ^ 2 ∂T.volume ≤ (∑ i, r i ^ 2) * (n * δ) := by
  have hc (Q : SliceTerm F) : Continuous fun p : ℝ × N => ‖Q.toFun (a p.1) p.2‖ ^ 2 :=
    (Q.isConnectionPath ha).isSmooth.continuous_norm.pow 2
  have hi (Q : SliceTerm F) (t : ℝ) : Integrable (fun x => ‖Q.toFun (a t) x‖ ^ 2) T.volume :=
    ((hc Q).comp (Continuous.prodMk_right t)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hI (Q : SliceTerm F) :
      IntegrableOn (fun t => ∫ x, ‖Q.toFun (a t) x‖ ^ 2 ∂T.volume) K := by
    refine (Continuous.continuousOn ?_).integrableOn_compact hK
    simpa using continuous_parametric_integral_of_continuous (μ := T.volume)
      (f := fun t x => ‖Q.toFun (a t) x‖ ^ 2) (hc Q) isCompact_univ
  calc _ ≤ ∫ t in K, (∑ i, r i ^ 2) * ∑ i, ∫ x, ‖(S i).toFun (a t) x‖ ^ 2 ∂T.volume := by
        refine integral_mono (hI _) ((integrable_finsetSum _ fun i _ => hI (S i)).const_mul _)
          fun t => ?_
        dsimp only
        rw [← integral_finsetSum _ fun i _ => hi (S i) t, ← integral_const_mul]
        refine integral_mono (hi _ t) ((integrable_finsetSum _ fun i _ => hi (S i) t).const_mul _)
          fun x => ?_
        dsimp only
        rw [combination_toFun, Finset.sum_apply]
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le _ fun i _ =>
          norm_smul_le (r i) _) 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
        simp
    _ ≤ _ := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hI (S i)]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)
        simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hS i

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {A₀ : Form U}

/-- **Combinations of cylinder functions** can be localised. -/
theorem QuaternionBundle.IsPart.areLocalisable (h : F.IsPart e A₀) :
    AreLocalisable {S : SliceTerm F | ∃ (n : ℕ) (c : Fin n → ℝ) (D : Fin n → CylinderData U),
      ∀ b, F.IsConnection b → S.function b = ∑ j, c j * (D j).eval e (A₀ + onPart U b)} := by
  intro a ha K hK
  obtain ⟨D, hD⟩ := h.exists_seq_detecting
  have hφ (n : ℕ) := h.hasDerivAt_loopValue (D n) ha
  have hA := ha.isConnection
  filter_upwards [ae_all_iff.2 fun n => ae_exists_integral_volume_le (μ := volume) (hφ n).1
    Metric.isClosed_closedBall.measurableSet (measure_closedBall_lt_top (x := 0) (r := 1)).ne hK]
    with s hs h0 hv m b hb hbi δ hδ
  have hbc (c : Fin m → ℝ) : F.IsConnection (∑ i, c i • b i) :=
    Finset.sum_induction _ F.IsConnection (fun _ _ => QuaternionBundle.IsConnection.add)
      isConnection_zero fun i _ => (hb i).const_smul (c i)
  -- the linear forms which are products with localised terms
  set G : Set (Module.Dual ℝ (Fin m → ℝ)) := {f | ∀ δ > 0, ∃ S : SliceTerm F,
    (∃ (n : ℕ) (c : Fin n → ℝ) (D : Fin n → CylinderData U), ∀ b, F.IsConnection b →
      S.function b = ∑ j, c j * (D j).eval e (A₀ + onPart U b)) ∧
    (∀ c, ∫ x, ⟪S.toFun (a s) x, (∑ i, c i • b i) x⟫ ∂T.volume = f c) ∧
      ∫ t in K, ∫ x, ‖S.toFun (a t) x‖ ^ 2 ∂T.volume ≤ δ}
  have hG' : Submodule.span ℝ G = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero fun c hc => ?_
    obtain ⟨n, hn, hn'⟩ := hD (a s) (pathVelocity a s) (∑ i, c i • b i) (hA s)
      (ha.velocity.isConnection s) (hbc c)
      (fun f hf hf' h1 => h0 f ⟨hf, .of_compactSpace _, hf'⟩ h1) hv
        fun ξ hξ hξ' => hc (hbi c ξ hξ hξ')
    obtain ⟨C, hC⟩ := h.exists_localised (D n)
    obtain ⟨S₁, -, hS₁, -⟩ := hC (a s) (hA s) 1 one_pos
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℝ (Fin m → ℝ), ∀ S : SliceTerm F,
        (∀ v, F.IsConnection v → ∫ x, ⟪S.toFun (a s) x, v x⟫ ∂T.volume =
          ∫ y, discVariation e (A₀ + onPart U (a s)) (onPart U v) (D n) y * (D n).μ y) →
        ∀ c, ∫ x, ⟪S.toFun (a s) x, (∑ i, c i • b i) x⟫ ∂T.volume = f c := by
      refine ⟨∑ i, (∫ x, ⟪S₁.toFun (a s) x, b i x⟫ ∂T.volume) • LinearMap.proj i, fun S hS c => ?_⟩
      simp only [Finset.sum_apply, Pi.smul_apply, inner_sum, real_inner_smul_right,
        LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      rw [integral_finsetSum _ fun i _ => (S.integrable_inner (hA s) (hb i)).const_mul (c i)]
      exact Finset.sum_congr rfl fun i _ => by
        rw [integral_const_mul, hS _ (hb i), hS₁ _ (hb i), mul_comm]
    refine ⟨f, fun ε hε => ?_, fun h1 => hn' (by rw [← hS₁ _ (hbc c), hf S₁ hS₁, h1])⟩
    obtain ⟨ρ, hρ, hρ'⟩ := hs n (fun y hy => by
      rw [((hφ n).2 s y).deriv]
      exact hn y (mem_closedBall_zero_iff.1 hy)) (ε / (|C| + 1)) (by positivity)
    obtain ⟨S, hS, hS', hS''⟩ := hC (a s) (hA s) ρ hρ
    refine ⟨S, hS, hf S hS', ?_⟩
    set V : ℝ → Set Plane := fun t => {y ∈ Metric.closedBall (0 : Plane) 1 |
      |loopValue e A₀ (D n) (a t) y - loopValue e A₀ (D n) (a s) y| ≤ ρ}
    have hV : IsClosed {p : ℝ × Plane | p.2 ∈ V p.1} :=
      (Metric.isClosed_closedBall.preimage continuous_snd).inter (isClosed_le
        ((hφ n).1.sub ((hφ n).1.comp (continuous_const.prodMk continuous_snd))).abs
          continuous_const)
    have hVi : IntegrableOn (fun t => volume.real (V t)) K :=
      Measure.integrableOn_of_bounded (M := volume.real (Metric.closedBall (0 : Plane) 1))
        hK.measure_lt_top.ne
        (measurable_measure_prodMk_left hV.measurableSet).ennreal_toReal.aestronglyMeasurable
        (.of_forall fun t => by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact measureReal_mono (sep_subset _ _) measure_closedBall_lt_top.ne)
    calc _ ≤ ∫ t in K, |C| * volume.real (V t) := integral_mono_of_nonneg
          (.of_forall fun t => integral_nonneg fun x => sq_nonneg _) (hVi.const_mul _)
          (.of_forall fun t => (hS'' _ (hA t)).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C) measureReal_nonneg))
      _ ≤ |C| * (ε / (|C| + 1)) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hρ' (abs_nonneg C)
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
  -- each coordinate is a combination of such forms
  have h1 (k : Fin m) : ∃ S : SliceTerm F,
      (∃ (n : ℕ) (c : Fin n → ℝ) (D : Fin n → CylinderData U), ∀ b, F.IsConnection b →
        S.function b = ∑ j, c j * (D j).eval e (A₀ + onPart U b)) ∧
      (∀ c : Fin m → ℝ, ∫ x, ⟪S.toFun (a s) x, (∑ i, c i • b i) x⟫ ∂T.volume = c k) ∧
        ∫ t in K, ∫ x, ‖S.toFun (a t) x‖ ^ 2 ∂T.volume ≤ δ := by
    obtain ⟨n, r, g, hg⟩ := Submodule.mem_span_set'.1
      (hG' ▸ Submodule.mem_top : LinearMap.proj k ∈ Submodule.span ℝ G)
    have hr : 0 ≤ ∑ i, r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    choose S hS hS' hS'' using fun i => (g i).2 (δ / ((∑ i, r i ^ 2) * n + 1)) (by positivity)
    refine ⟨combination S r, ?_, fun c => ?_, ?_⟩
    · choose l c' D' hS using hS
      refine ⟨_, fun j => r (finSigmaFinEquiv.symm j).1 * c' _ (finSigmaFinEquiv.symm j).2,
        fun j => D' _ (finSigmaFinEquiv.symm j).2, fun b hb => ?_⟩
      rw [combination_function, Equiv.sum_comp finSigmaFinEquiv.symm fun p =>
        r p.1 * c' p.1 p.2 * (D' p.1 p.2).eval e (A₀ + onPart U b), Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [hS i b hb, Finset.mul_sum, mul_assoc]
    · have h1 (v) (hv : F.IsConnection v) : ∫ x, ⟪(combination S r).toFun (a s) x, v x⟫ ∂T.volume =
          ∑ i, r i * ∫ x, ⟪(S i).toFun (a s) x, v x⟫ ∂T.volume := by
        simp only [combination_toFun, Finset.sum_apply, Pi.smul_apply, sum_inner,
          real_inner_smul_left]
        rw [integral_finsetSum _ fun i _ => ((S i).integrable_inner (hA s) hv).const_mul (r i)]
        simp only [integral_const_mul]
      rw [h1 _ (hbc c)]
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, hS']
        using congrArg (fun f => f c) hg
    · refine (integral_norm_sq_combination_le ha hK S r hS'').trans ?_
      rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
  choose S hS hS' hS'' using h1
  refine ⟨S, hS, fun j k => ?_, hS''⟩
  have h2 : ∑ i, (Pi.single j 1 : Fin m → ℝ) i • b i = b j := by simp [Pi.single_apply, ite_smul]
  rw [← h2, hS', Pi.single_apply]
  simp only [eq_comm]

/-- **Combinations of a dense sequence** can be localised. -/
theorem SliceTerm.AreDense.areLocalisable {R : ℕ → SliceTerm F} (h : AreDense e A₀ R)
    (hU : F.IsPart e A₀) :
    AreLocalisable {S : SliceTerm F | ∃ c : ℕ →₀ ℝ, ∀ A, F.IsConnection A →
      S.toFun A = Finsupp.linearCombination ℝ (fun i => (R i).toFun A) c} := by
  refine hU.areLocalisable.of_tendsto (fun S c hS => ?_) ?_
  · choose d hd using hS
    refine ⟨∑ k, c k • d k, fun A hA => ?_⟩
    rw [combination_toFun, map_sum]
    simp only [map_smul, hd _ A hA]
  · rintro S ⟨n, c, D, hS⟩
    choose P _ hP using fun j => hU.exists_sliceTerm (D j)
    choose u m hu using fun j => h (D j) (P j) (hP j)
    refine ⟨fun n => combination (fun j => R (u j n)) c, ∑ j, ‖c j‖₊ * m j, fun n =>
      ⟨∑ j, Finsupp.single (u j n) (c j), fun A hA => ?_⟩, fun A x hA => ⟨fun n => ?_, ?_⟩⟩
    · simp [combination_toFun]
    · rw [combination_toFun, Finset.sum_apply]
      push_cast
      exact norm_sum_le_of_le _ fun j _ => (norm_smul_le (c j) ((R (u j n)).toFun A x)).trans
        (mul_le_mul_of_nonneg_left ((hu j A x hA).1 n) (norm_nonneg _))
    · have h1 := congrFun (toFun_eq_add_sum (P := S) (S := 0) (c := c) (R := P) (fun b hb => by
        rw [hS b hb, show (0 : SliceTerm F).function b = 0 from rfl, zero_add]
        simp only [hP _ b hb]) hA) x
      rw [h1.trans (zero_add _)]
      simp only [combination_toFun, Finset.sum_apply]
      exact tendsto_finsetSum _ fun j _ => (hu j A x hA).2.const_smul (c j)

end FurtherProofs.Orbifold
