/-
The last segment of the chain, at a scalar form.
-/
import Canon.Lemmas.Gauge.SeifertFlow.FreeSegments
import Canon.Lemmas.Gauge.SeifertFlow.ScalarEnd.MatrixEnd
import Canon.Lemmas.Gauge.SeifertFlow.TotalCurvature

/-!
# The end of the chain

Let `A` be an irreducible flat `SU(2)` connection on Seifert blocks, such that neither `A` nor the
trivial connection has first cohomology and the Euler number is not zero. If `s` reads as the
scalar configuration with components `-1 / 4`, then `s` is `-i / 4` times the connection form, so
the segment from `(A, A + s)` to `(A, A)` runs along a vertical direction to a flat end. For small
fibres it has the flow two if the Euler number is positive, and zero otherwise.

## Main results

* `Gauge.SeifertFlow.eventually_flow_ending`: the field `ending` of
  `Gauge.SeifertFlow.SegmentFlows`.
-/

open Set Filter Manifold3.SeifertBlocks
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ} (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 1 ≤ β i)

/-- A form that reads as a scalar configuration is that multiple of the connection form. -/
theorem apply_eq_smul_contactForm {c : ℝ} {s : skewHermitianForms (𝓡 3) M}
    (hs : HasReading B (fun _ => 1) (lineForm α β 0 fun _ => c) s.1) (hβ' : ∀ i, 0 < β i)
    (x : M) (v : TangentSpace (𝓡 3) x) :
    s.1 x ![v] = (B.fibreData hβ').form x ![v] • (((c : ℂ) * Complex.I) • 1) := by
  have h : s.1 = compForm (fun _ : M => ContinuousLinearMap.toSpanSingleton ℝ
      (((c : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) 1 (B.fibreData hβ').form := by
    refine HasReading.unique (g := fun _ => 1) (fun i => hβ' i) hs (fun p hp u => ?_) s.2.1
      (Manifold.IsSmoothForm.clm_comp contMDiff_const (B.fibreData hβ').isSmoothForm_form)
    have hform : (B.fibreData hβ').form (B.chart p)
        ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p u] = chartForm α β p.2 u :=
      B.contactForm_chart hβ' hp u
    rw [compForm_apply, ContinuousLinearMap.toSpanSingleton_apply, hform]
    simp only [gaugeForm_apply, lineForm_zero_const, fderiv_fun_const, Pi.zero_apply,
      _root_.zero_apply, sub_zero, star_one, one_mul, mul_one]
    simp [chartForm, ← smul_assoc]
    ring_nf
  rw [h]
  rfl

/-- A coefficient form that is a pair with components that differ by no integer has no invariant
pairs. -/
theorem eq_zero_of_liePair_of_eq (hβ' : ∀ i, 0 < β i) {n : Fin 3 → Fin 2 → ℤ}
    {G : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hG : IsPantsFrame α β a b n G) {c d : Fin 2 → ℝ}
    {D E : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    {f e : skewHermitianForms (𝓡 3) M} (hf : HasReading B G D f.1) (he : HasReading B G E e.1)
    (hD : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → D p (1, 0) = imagDiag c)
    (hE : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → E p (1, 0) = imagDiag d)
    (hne : ∀ i j (k : ℤ), c i - d j ≠ k)
    {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (MatrixValues →L[ℝ] MatrixValues)}
    (he' : Φ = (matrixPair (𝓡 3) M (f, e)).1)
    (hF : ∀ (x : M) (v : TangentSpace (𝓡 3) x),
      twistedCurvature Φ x ((B.fibreData hβ').field x) v = 0)
    (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ) :
    ∀ v, ((B.fibreData hβ').circleCalculus hF hΦ).liePair v = 0 → v = 0 := by
  rw [coe_matrixPair] at he'
  subst he'
  exact fun v hv => eq_zero_of_liePair_eq_zero hβ' hG hG hf he hD hE hne hF hΦ hv

variable [T2Space M] [CompactSpace M]

/-- The sign of the integral of the curvature is that of the Euler number. -/
theorem exists_pos_densityIntegral_curvature (hβ' : ∀ i, 0 < β i) :
    ∃ k : ℝ, 0 < k ∧ FibreData.densityIntegral (B.contactMetric hβ' one_ne_zero) o
      (B.fibreData hβ').curvature = k * ((∑ i, -(α i : ℚ) / β i : ℚ) : ℝ) := by
  obtain ⟨k, hk, h⟩ := B.exists_pos_totalCurvature hβ' MeasureTheory.volume
  refine ⟨k, hk, h.trans ?_⟩
  push_cast
  exact congrArg (k * ·) (Finset.sum_congr rfl fun i _ => (neg_div _ _).symm)

/-- On Seifert blocks the segment to a flat end without invariant pairs before it has, for small
fibres, the dimension of the parallel values as its flow or none, by the sign of the Euler
number. -/
theorem eventually_flow_of_isFlatEnd [Nonempty M] {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)} {j : W →L[ℝ] W}
    {U : Submodule ℝ W} (hE : FibreData.IsFlatEnd Φ j U) (he : ∑ i, -(α i : ℚ) / β i ≠ 0)
    (hfib : ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ (hF : ∀ x v, twistedCurvature (Φ + t • (B.fibreData fun i => hβ i).verticalForm j) x
          ((B.fibreData fun i => hβ i).field x) v = 0)
        (hΨ : Manifold.IsSmoothForm (𝓡 3) (Φ + t • (B.fibreData fun i => hβ i).verticalForm j)) v,
        ((B.fibreData fun i => hβ i).circleCalculus hF hΨ).liePair v = 0 → v = 0)
    (x y : skewCoefficients (𝓡 3) M W)
    (hx : x.1 = Φ + (B.fibreData fun i => hβ i).verticalForm j) (hy : y.1 = Φ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (pairRealisation (stretchMetric B hβ ε) o W).family.flow x y =
      if 0 < ∑ i, -(α i : ℚ) / β i then (Module.finrank ℝ U : ℤ) else 0 := by
  have hβ' : ∀ i, 0 < β i := fun i => hβ i
  obtain ⟨k, hk, hκ⟩ := exists_pos_densityIntegral_curvature B hβ'
  have hκ0 : FibreData.densityIntegral (B.contactMetric hβ' one_ne_zero) o
      (B.fibreData hβ').curvature ≠ 0 :=
    hκ ▸ mul_ne_zero hk.ne' (by exact_mod_cast he)
  have h₀ := B.isStarInvariant_fibreData (W := W) hβ'
    (B.fibreData hβ').twistedCurvature_zero Manifold.isSmoothForm_zero
  obtain ⟨ε₀, hε₀, hflow⟩ := FibreData.exists_pos_flow_end (D := B.fibreData hβ') hE h₀ hκ0 hfib
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  have hg : (B.fibreData hβ').IsStretched (stretchMetric B hβ ε) ε := by
    rw [stretchMetric, dif_pos hε.1.ne']
    exact B.isStretched_contactMetric hβ' hε.1.ne'
  refine (hflow ε hε _ hg x y hx hy).trans (if_congr ?_ rfl rfl)
  rw [hκ, mul_pos_iff_of_pos_left hk]
  exact Rat.cast_pos

variable [ConnectedSpace M] {A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}

/-- **The end of the chain.** For small fibres the segment from `(A, A + s)` to `(A, A)` has the
flow two if the Euler number is positive, and zero otherwise. -/
theorem eventually_flow_ending (hA : A.IsFlat) (hi : A.IsIrreducible)
    (h1 : Subsingleton (A.twistedCohomology 1))
    (h0 : Subsingleton (((0 : ℝ) • A).twistedCohomology 1))
    (he : ∑ i, -(α i : ℚ) / β i ≠ 0) {n : Fin 3 → Fin 2 → ℤ}
    {G : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hG : IsPantsFrame α β a b n G) {c : ℝ}
    {D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hD : IsFibreConstant α β n (fun _ => c) D)
    (hread : HasReading B G D (connectionMatrixForm A).1) {s : skewHermitianForms (𝓡 3) M}
    (hs : HasReading B (fun _ => 1) (lineForm α β 0 fun _ => -1 / 4) s.1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (pairRealisation (stretchMetric B hβ ε) o MatrixValues).family.flow
        (matrixPair (𝓡 3) M (connectionMatrixForm A, connectionMatrixForm A + s))
        (matrixPair (𝓡 3) M (connectionMatrixForm A, connectionMatrixForm A)) =
      if 0 < ∑ i, -(α i : ℚ) / β i then 2 else 0 := by
  have hβ' : ∀ i, 0 < β i := fun i => hβ i
  set f := connectionMatrixForm A
  set Φ := (matrixPair (𝓡 3) M (f, f)).1 with hΦ
  have hE := isFlatEnd_matrixPair hA hi h1 h0 (c := 1 / 4) (by norm_num)
  -- the segment is vertical
  have hdir : ∀ t : ℝ, Φ + t • (B.fibreData hβ').verticalForm
      (matrixMulLeft ((((1 / 4 : ℝ) : ℂ) * Complex.I) • 1)) =
      (matrixPair (𝓡 3) M (f, f + t • s)).1 := fun t =>
    oneForm_ext fun x v => ContinuousLinearMap.ext fun w => valueMatrix.injective <| by
      simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, _root_.add_apply, _root_.smul_apply,
        FibreData.verticalForm_apply, map_add, map_smul, hΦ, coe_matrixPair,
        valueMatrix_matrixPairForm, valueMatrix_mulLeft, Submodule.coe_add, Submodule.coe_smul,
        apply_eq_smul_contactForm B hs hβ', mul_add, mul_smul_comm, smul_mul_assoc, one_mul,
        mul_one]
      push_cast
      module
  -- without invariant pairs before the end
  have hfib : ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ (hF : ∀ x v, twistedCurvature (Φ + t • (B.fibreData hβ').verticalForm
          (matrixMulLeft ((((1 / 4 : ℝ) : ℂ) * Complex.I) • 1))) x
          ((B.fibreData hβ').field x) v = 0)
        (hΨ : Manifold.IsSmoothForm (𝓡 3) (Φ + t • (B.fibreData hβ').verticalForm
          (matrixMulLeft ((((1 / 4 : ℝ) : ℂ) * Complex.I) • 1)))) v,
        ((B.fibreData hβ').circleCalculus hF hΨ).liePair v = 0 → v = 0 := fun t ht hF hΨ => by
    have hread' : HasReading B G
        (D + t • (D + lineForm α β 0 (fun _ => -1 / 4) - D)) (f + t • s).1 := by
      have h := hasReading_segment B hread (hread.add_scalar hG hs) t
      rwa [add_sub_cancel_left f s] at h
    refine eq_zero_of_liePair_of_eq B hβ' hG hread hread' (fun p hp => hD.fibre p hp)
      (fun p hp => segment_fibre (hD.fibre p hp) ((hD.add_scalar (-1 / 4)).fibre p hp) t)
      (fun i j k h => ?_) (hdir t) hF hΨ
    simp at h
    rcases le_or_gt k 0 with hk | hk
    · have := (Int.cast_le (R := ℝ)).2 hk
      push_cast at this
      linarith [ht.1]
    · have := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_iff.2 hk)
      push_cast at this
      linarith [ht.2]
  have hx : (matrixPair (𝓡 3) M (f, f + s)).1 = Φ + (B.fibreData hβ').verticalForm
      (matrixMulLeft ((((1 / 4 : ℝ) : ℂ) * Complex.I) • 1)) := by
    have h := hdir 1
    rwa [one_smul, one_smul, eq_comm] at h
  refine (eventually_flow_of_isFlatEnd B hβ hE he hfib _ _ hx rfl).mono fun ε h => h.trans ?_
  rw [finrank_scalarValues]
  norm_num

end Gauge.SeifertFlow

end
