/-
The derivative of a holonomy perturbation as an operator over the cylinder.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.ChartNorms
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.OrderZero
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SliceHessian
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FlowLine
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Hessian
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TestJets
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Derivative

/-!
# The derivative of a holonomy perturbation has order zero

The derivative of the gradient of a holonomy perturbation is not local, but it does not lose
derivatives.  So along a smooth path of connections it is an operator of order zero on the sections
over the cylinder.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.exists_lintegral_deriv_le`: the covariant derivatives over
  bounded times.
* `FurtherProofs.Orbifold.Official.isOrderZero_gradientDeriv`: the operator has order zero.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set MeasureTheory InstantonWeb InstantonFloer.Admissible
open GaugeAnalysis (isOneForm_add isOneForm_smul pairForms)
open FurtherProofs.InstantonKnot (consForm headForm imaginary norm_headForm pairsIn pathForm
  valuesIn)
open FurtherProofs.InstantonKnot.Official (testSubmodule)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T}

/-- **The derivative of a slice term along a path of connections** keeps the smooth sections over
the cylinder, and over bounded times it is bounded in the norms of all covariant derivatives. -/
theorem SliceTerm.exists_lintegral_deriv_le (S : SliceTerm F)
    {B : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : F.IsConnectionPath B) (R : ℝ) (m : ℕ) :
    ∃ D : ℝ≥0, ∀ u v : ℝ × N → pairsIn imaginary (valuesIn 3 imaginary),
      F.imaginaryPairs.cylinder.IsSmooth u →
        (∀ q, (v q).1 = WithLp.toLp 2 (0, S.deriv (B q.1) (fun y => (u (q.1, y)).1.snd) q.2)) →
          F.imaginaryPairs.cylinder.IsSmooth v ∧ ∫⁻ q in Icc (-R) R ×ˢ univ,
              F.imaginaryPairs.cylinder.orderSize m v q ^ 2 ∂T.cylinder.volume ≤
            D * ∫⁻ q, F.imaginaryPairs.cylinder.orderSize m u q ^ 2 ∂T.cylinder.volume := by
  have := OrbifoldSpace.secondCountableTopology_quotient I N
  have hi := F.isInvariant_imaginary.prod F.isInvariant_imaginary.forms
  obtain ⟨D, hD⟩ := S.line.exists_eLpNorm_orderSize_deriv_le hB.isConnection_pathForm
    ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ) m
  refine ⟨D ^ 2, fun u v hu hv => ?_⟩
  have hs := IsParallel.cylinder (isParallel_sndL.comp (MetricBundle.isParallel_subtype hi))
  have ha : F.IsConnectionPath fun t y => (u (t, y)).1.snd :=
    ⟨hs.isSmooth hu, fun t x i => (u (t, x)).2.2 i⟩
  have hp := IsParallel.cylinder (MetricBundle.isParallel_projection hi)
  have hc := F.toMetricBundle.isParallel_consForm.symm
  set a := S.line.deriv (pathForm B) (pathForm fun t y => (u (t, y)).1.snd)
  have h1 : a = fun q : ℝ × N =>
      headForm 3 ℍ[ℝ] (S.deriv (B q.1) (fun y => (u (q.1, y)).1.snd) q.2) := funext S.line_deriv
  have hd : F.cylinder.forms.IsSmooth a := by
    rw [h1]
    exact F.toMetricBundle.isParallel_headForm.isSmooth (S.isConnectionPath_deriv hB ha).isSmooth
  have h2 : v = fun q => (pairsIn imaginary (valuesIn 3 imaginary)).orthogonalProjectionOnto
      ((consForm 3 ℍ[ℝ]).symm (a q)) := funext fun q => by
    rw [h1]
    exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (v q)).symm.trans
      (congrArg _ (hv q))
  have h3 (q) : F.imaginaryPairs.cylinder.orderSize m v q ≤ F.cylinder.forms.orderSize m a q := by
    rw [h2]
    exact (hp.orderSize_le (Submodule.norm_orthogonalProjectionOnto_apply_le _) m
      (hc.isSmooth hd) q).trans
        (hc.orderSize_le (fun b => ((consForm 3 ℍ[ℝ]).symm.norm_map b).le) m hd q)
  have h4 (q) : F.cylinder.forms.orderSize m (pathForm fun t y => (u (t, y)).1.snd) q ≤
      F.imaginaryPairs.cylinder.orderSize m u q :=
    (F.toMetricBundle.isParallel_headForm.orderSize_le (fun b => (norm_headForm b).le) m
      (hs.isSmooth hu) q).trans (hs.orderSize_le (fun b => WithLp.norm_snd_le _ b.1) m hu q)
  have h5 := hD _ ha.isConnection_pathForm
  have h6 : F.cylinder.values = F.cylinder.forms := F.toMetricBundle.cylinder_values
  rw [h6] at h5
  refine ⟨h2 ▸ hp.isSmooth (hc.isSmooth hd), ?_⟩
  have h7 (μ : Measure (ℝ × N)) (f : ℝ × N → ℝ≥0∞) : ∫⁻ q, f q ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) two_ne_zero).symm
  rw [h7, h7, ENNReal.coe_pow, ← mul_pow]
  exact pow_le_pow_left' ((eLpNorm_mono_enorm h3).trans (h5.trans
    (mul_le_mul' le_rfl (eLpNorm_mono_enorm h4)))) 2

end Slice

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] {S U w : Set M}
  {A : BifoldAtlas 3 I M S} {P : BifoldBundle A}

section Norms

variable [MeasurableSpace M] [BorelSpace M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A} (hB : P.IsConnection B)
  {K : Finset A.Index × (A.Index → Set (Coord 3))} (hK : K ∈ compactCovers A) (k : ℕ)

include hK

/-- The norms of a cover are bounded by those over the cylinder. -/
private theorem exists_totalNormSq_le_lintegral : ∃ c : ℝ≥0, ∀ φ : testSubmodule P,
    totalNormSq K 0 k φ.1 ≤ c * ∫⁻ q,
      (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.orderSize k
        (fun q => toPair g hA (φ.1 q.1) q.2) q ^ 2 ∂(metricFrame g ho hA).cylinder.volume := by
  have h (i) (hi : i ∈ K.1) :=
    exists_normSq_le g ho hA hB (P := P) k (hK.1 i hi).1 (hK.1 i hi).2
  choose! c hc using h
  refine ⟨∑ i ∈ K.1, c i, fun φ => ?_⟩
  push_cast
  rw [totalNormSq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => hc i hi φ

/-- The norms over the cylinder are bounded by those of a cover. -/
private theorem exists_lintegral_le_totalNormSq : ∃ c : ℝ≥0, ∀ φ : testSubmodule P,
    ∫⁻ q, (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.orderSize k
      (fun q => toPair g hA (φ.1 q.1) q.2) q ^ 2 ∂(metricFrame g ho hA).cylinder.volume ≤
        c * totalNormSq K 0 k φ.1 := by
  obtain ⟨s, C, hC, h⟩ := exists_compactParts A
  obtain ⟨C', c, hC', hc⟩ := exists_lintegral_le g ho hA hB (P := P) hC h k
  have h1 (i) : ∃ c : ℝ≥0, ∀ φ : testSubmodule P,
      normSq 0 k i (C' i) φ.1 ≤ c * totalNormSq K 0 k φ.1 := by
    obtain ⟨K', hK', h2⟩ := exists_normSq_le_totalNormSq ⟨K, hK⟩ (hC' i).1 (hC' i).2
    obtain ⟨c, hc, h3⟩ := exists_totalNormSq_le P hK' hK 0 k
    lift c to ℝ≥0 using hc
    exact ⟨c, fun φ => (h2 0 k φ.1).trans (h3 φ.1 φ.2)⟩
  choose c' hc' using h1
  refine ⟨c * ∑ i ∈ s, c' i, fun φ => (hc φ).trans ?_⟩
  push_cast
  rw [mul_assoc, Finset.sum_mul]
  exact mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => hc' i φ)

end Norms

variable [I.Boundaryless] [IsManifold I ∞ M]

/-- **The derivative of a holonomy perturbation has order zero** along every smooth path of
connections. -/
theorem isOrderZero_gradientDeriv (g : BifoldMetric A) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) (π : InstantonWeb.Perturbation A U w)
    (L : SpinLift P (U \ (S ∪ w))) {B : ℝ → FrameOneForm A} (hB : ∀ t, P.IsConnection (B t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => B q.1 i q.2 μ) (univ ×ˢ A.domain i)) :
    IsOrderZero P fun u t => (0, π.gradientDeriv g L (B t) (u t).2) := by
  borelize M
  obtain ⟨Q, -, hQ⟩ := exists_isSmoothTerm g ho hA π L (hB 0)
  have hp := isConnectionPath_toForm g ho hA (hB 0) hB hs
  -- the operator on the one-forms of one time
  have h0 (t) {b : FrameOneForm A} (hb : P.IsOneForm b) :=
    Q.isConnection_deriv (hp.isConnection t) (isConnection_toForm g ho hA (hB 0) hb)
  have h1 (t) {b : FrameOneForm A} (hb : P.IsOneForm b) :=
    gradientDeriv_eq g ho hA (hB 0) hQ (hB t) hb
  have h2 (t) {b : FrameOneForm A} (hb : P.IsOneForm b) :
      P.IsOneForm (π.gradientDeriv g L (B t) b) := by
    rw [h1 t hb]
    exact isOneForm_ofForm g ho hA (hB 0) (h0 t hb).1
  have h3 (t) {b : FrameOneForm A} (hb : P.IsOneForm b) :
      toForm g hA (π.gradientDeriv g L (B t) b) =
        Q.deriv (toForm g hA (B t - B 0)) (toForm g hA b) := by
    rw [h1 t hb, toForm_ofForm g hA P (h0 t hb).2]
  have h4 {b c : FrameOneForm A} (hb : P.IsOneForm b) (hc : P.IsOneForm c)
      (h : toForm g hA b = toForm g hA c) : b = c := by
    rw [← ofForm_toForm g hA hb, h, ofForm_toForm g hA hc]
  have hadd (t) {b c : FrameOneForm A} (hb : P.IsOneForm b) (hc : P.IsOneForm c) :
      π.gradientDeriv g L (B t) (b + c) =
        π.gradientDeriv g L (B t) b + π.gradientDeriv g L (B t) c := by
    refine h4 (h2 t (isOneForm_add hb hc)) (isOneForm_add (h2 t hb) (h2 t hc)) ?_
    rw [toForm_add, h3 t (isOneForm_add hb hc), h3 t hb, h3 t hc, toForm_add]
    exact Q.deriv_add (hp.isConnection t) (isConnection_toForm g ho hA (hB 0) hb)
      (isConnection_toForm g ho hA (hB 0) hc)
  have hsmul (t) (c : ℝ) {b : FrameOneForm A} (hb : P.IsOneForm b) :
      π.gradientDeriv g L (B t) (c • b) = c • π.gradientDeriv g L (B t) b := by
    refine h4 (h2 t (isOneForm_smul c hb)) (isOneForm_smul c (h2 t hb)) ?_
    rw [toForm_smul, h3 t (isOneForm_smul c hb), h3 t hb, toForm_smul]
    exact Q.deriv_smul c (hp.isConnection t) (isConnection_toForm g ho hA (hB 0) hb)
  let Z (u : ℝ → FramePair A) (t : ℝ) : FramePair A := (0, π.gradientDeriv g L (B t) (u t).2)
  have hZ (φ : testSubmodule P) (t) : Z φ t ∈ pairForms P :=
    ⟨(pairForms P).zero_mem.1, h2 t (φ.2.1 t).2⟩
  have key (R : ℝ) (k : ℕ) := Q.exists_lintegral_deriv_le hp R k
  have h5 (φ : testSubmodule P) := (isSmooth_toPair_iff g ho hA (hB 0)
    (u := fun t => (⟨φ.1 t, φ.2.1 t⟩ : pairForms P))).2 φ.2.2.1
  have h6 (φ : testSubmodule P) (q : ℝ × Bifold A) : (toPair g hA (Z φ q.1) q.2).1 =
      WithLp.toLp 2 (0, Q.deriv (toForm g hA (B q.1 - B 0))
        (fun y => (toPair g hA (φ.1 q.1) y).1.snd) q.2) := by
    have h7 : toSection (0 : FrameZeroForm A) = 0 := by
      simpa using toSection_smul 0 (0 : FrameZeroForm A)
    exact congrArg (WithLp.toLp 2)
      (Prod.ext (congrFun h7 q.2) (congrFun (h3 q.1 (φ.2.1 q.1).2) q.2))
  have hzero (φ : testSubmodule P) {t} (ht : φ.1 t = 0) : Z φ t = 0 := by
    have h8 := hsmul t 0 (φ.2.1 t).2
    rw [ht] at h8
    exact Prod.ext rfl (by simpa [Z, ht] using h8)
  have hm (φ : testSubmodule P) : Z φ ∈ testSections P := by
    obtain ⟨D, hD⟩ := key 0 0
    refine ⟨hZ φ, (isSmooth_toPair_iff g ho hA (hB 0)
      (u := fun t => (⟨Z φ t, hZ φ t⟩ : pairForms P))).1 (hD _ _ (h5 φ) (h6 φ)).1, ?_⟩
    exact φ.2.2.2.imp fun R hR t ht => hzero φ (hR t ht)
  refine ⟨fun φ hφ => hm ⟨φ, hφ⟩, ⟨fun φ ψ => funext fun t => ?_, fun c φ => funext fun t => ?_⟩,
    fun θ _ φ hφ => funext fun t => ?_, fun K hK R k => ?_⟩
  · exact Prod.ext (add_zero _).symm (hadd t (φ.2.1 t).2 (ψ.2.1 t).2)
  · exact Prod.ext (smul_zero _).symm (hsmul t c (φ.2.1 t).2)
  · exact Prod.ext (smul_zero _).symm (hsmul t (θ t) (hφ.1 t).2)
  · obtain ⟨c, hc⟩ := exists_totalNormSq_le_lintegral g ho hA (hB 0) hK k (P := P)
    obtain ⟨D, hD⟩ := key R k
    obtain ⟨d, hd⟩ := exists_lintegral_le_totalNormSq g ho hA (hB 0) hK k (P := P)
    refine ⟨c * (D * d), fun φ hφ hR => (hc ⟨_, hm ⟨φ, hφ⟩⟩).trans ?_⟩
    push_cast
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl (le_trans ?_ ((hD _ _ (h5 ⟨φ, hφ⟩) (h6 ⟨φ, hφ⟩)).2.trans
      (mul_le_mul' le_rfl (hd ⟨φ, hφ⟩))))
    have hK : MeasurableSet (Icc (-R) R ×ˢ (univ : Set (Bifold A))) :=
      measurableSet_Icc.prod .univ
    rw [← lintegral_indicator hK]
    refine lintegral_mono fun q => ?_
    by_cases hq : q ∈ Icc (-R) R ×ˢ (univ : Set (Bifold A))
    · rw [indicator_of_mem hq]
    · have h7 : q ∉ tsupport fun q : ℝ × Bifold A => toPair g hA (Z φ q.1) q.2 := by
        refine fun h => hq (closure_minimal (fun p hp => by_contra fun h' => ?_)
          (isClosed_Icc.prod isClosed_univ) h)
        have h8 : R < |p.1| := not_le.1 fun h => h' ⟨abs_le.1 h, mem_univ _⟩
        exact Function.mem_support.1 hp ((congrArg (fun u => toPair g hA u p.2)
          (hzero ⟨φ, hφ⟩ (hR p.1 h8))).trans (congrArg (fun v : SmoothSection
            (quaternionBundle g ho hA (hB 0)).imaginaryPairs => v p.2)
              (map_zero (pairEquiv g ho hA (hB 0)))))
      rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport k h7]
      simp

end Official

end FurtherProofs.Orbifold
