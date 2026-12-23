/-
Fields of matrices act on the imaginary one-forms over a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ComplexSymbol
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.MovingMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MetricClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MetricEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TwoForms

/-!
# Fields of matrices on a four-orbifold

Smooth fields of matrices act on the components of the imaginary one-forms over a four-orbifold.
Let such fields be complex structures which belong to another metric and which are those of a given
self-dual two-form off a compact set.  Then the commutator with the linearised equation for the
metric is of order zero.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isFieldFamily_changeForm_sub`: smooth families of
  fields act smoothly.
* `FurtherProofs.Orbifold.QuaternionBundle.TwoForm.exists_commutator`: **the commutator**.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot
  (ImaginaryForm changeForm continuous_metricSymbol imaginaryPart imaginaryPart_toForm mapForm
  metricSymbol metricSymbol_mapForm metricSymbol_one symbolMatrix toForm_changeForm)
open OrbifoldSpace (Cover lift proj proj_lift)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M]

/-- **The rule of Leibniz** for a smooth field of linear maps.  The term of order zero is bounded on
compact sets. -/
private theorem exists_gradient_field [I.Boundaryless] [T2Space M] [MeasurableSpace M]
    [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {F : MetricBundle T V} {F' : MetricBundle T W} {Y : M → V →L[ℝ] W}
    (hY : ∀ u : Cover I M → V, F.cover.IsSmooth u → F'.cover.IsSmooth fun y => Y (proj y) (u y)) :
    ∃ Q : M → V →L[ℝ] PiLp 2 fun _ : Fin n => W,
      (∀ K, IsCompact K → ∀ μ : Measure M, MemLp (K.indicator Q) ∞ μ) ∧
      ∀ u x, F.IsSmooth u → F'.gradient (fun y => Y y (u y)) x =
        mapForm n (Y x).toLinearMap (F.gradient u x) + Q x (u x) := by
  obtain ⟨R, hR, hRb, hd⟩ := MetricBundle.exists_deriv_field (T' := T) (S := fun _ => 1) hY
    (fun i x => by simp [Matrix.one_apply]) (fun _ _ => stronglyMeasurable_const)
    (fun _ _ => ⟨1, fun _ _ i l => by rw [Matrix.one_apply]; split_ifs <;> simp⟩)
  let Q (x : M) : V →L[ℝ] PiLp 2 fun _ : Fin n => W :=
    ∑ i, (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => W).symm ∘L
      ContinuousLinearMap.single ℝ (fun _ : Fin n => W) i ∘L R i x
  have hQ (x v i) : Q x v i = R i x v := by
    simp [Q, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]
  have hQ' : StronglyMeasurable Q := Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (continuous_const.clm_comp (continuous_const.clm_comp continuous_id)).comp_stronglyMeasurable
      (hR i)
  refine ⟨Q, fun K hK μ => ?_, fun u x hu => PiLp.ext fun i => ?_⟩
  · obtain ⟨C, hC⟩ := hRb K hK
    refine memLp_top_of_bound (E := V →L[ℝ] PiLp 2 fun _ : Fin n => W)
      (hQ'.indicator hK.measurableSet).aestronglyMeasurable (√n * |C|) (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [mul_assoc]
      refine InstantonKnot.MetricBundle.norm_le_of_forall (by positivity) fun i => ?_
      rw [hQ]
      exact (R i x).le_of_opNorm_le ((hC x hx i).trans (le_abs_self C)) v
    · rw [indicator_of_notMem hx]
      exact (norm_zero (E := V →L[ℝ] PiLp 2 fun _ : Fin n => W)).trans_le
        (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg C))
  · have h1 := (hd (lift x) (u ∘ proj) (hu.isDiffAt x).lift).2 i
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, proj_lift, Function.comp_apply] at h1
    rw [PiLp.add_apply, hQ]
    exact h1

variable {T : MetricFrame I M 4}

namespace QuaternionBundle

variable {F : QuaternionBundle T} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Smooth families of matrices carry smooth one-forms to smooth families. -/
private theorem isSmoothFamily_changeForm {Z : P → T.Stretch} (hZ : MetricFrame.IsSmoothFamily Z)
    {u : Cover I M → ImaginaryForm 4} (hu : F.imaginaryForms.cover.IsSmooth u) :
    F.imaginaryForms.cover.IsSmoothFamily univ
      fun s y => changeForm ((Z s).toFun (proj y)) (u y) := by
  refine (InstantonKnot.QuaternionBundle.isParallel_imaginaryPart.isSmoothFamily
    (InstantonKnot.MetricFrame.IsSmoothFamily.isSmoothFamily_components
      (F := F.onCover.toMetricBundle) hZ (InstantonKnot.QuaternionBundle.isConnection_toForm
        (F := F.onCover) hu).1.isSmoothFamily)).congr fun s _ y => ?_
  rw [← imaginaryPart_toForm (changeForm _ _)]
  exact congrArg imaginaryPart (PiLp.ext fun i => toForm_changeForm _ _ i)

private theorem isSmooth_changeForm (Z : T.Stretch) {u : Cover I M → ImaginaryForm 4}
    (hu : F.imaginaryForms.cover.IsSmooth u) :
    F.imaginaryForms.cover.IsSmooth fun y => changeForm (Z.toFun (proj y)) (u y) :=
  (isSmoothFamily_changeForm (P := ℝ) (MetricFrame.isSmoothFamily_const Z) hu).isSmooth (p := 0)
    (mem_univ 0)

variable (F) in
/-- **Smooth families of matrices** which do not change off a compact set act smoothly on the
one-forms. -/
theorem isFieldFamily_changeForm_sub {Z : P → T.Stretch} (hZ : MetricFrame.IsSmoothFamily Z)
    {K : Set M} (hK : IsCompact K) (s₀ : P) (h : ∀ s, ∀ x ∉ K, (Z s).toFun x = (Z s₀).toFun x) :
    F.imaginaryForms.IsFieldFamily F.imaginaryForms K
      fun s x => changeForm ((Z s).toFun x) - changeForm ((Z s₀).toFun x) where
  isCompact := hK
  eq_zero s x hx := by rw [h s x hx, sub_self]
  isSmoothFamily_cover hu := (isSmoothFamily_changeForm hZ hu).sub
    (isSmoothFamily_changeForm (MetricFrame.isSmoothFamily_const (Z s₀)) hu)

variable [I.Boundaryless] [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {S S₀ Z : T.Stretch} {A : F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets}

/-- The covariant derivatives if a field of matrices acts on a smooth one-form. -/
private theorem jetGradient_eq (hA : ∀ J, F.imaginaryForms.jetValue (A J) =ᵐ[T.volume]
      fun x => changeForm (Z.toFun x) (F.imaginaryForms.jetValue J x))
    {J : F.imaginaryForms.jets} {u : M → ImaginaryForm 4} (hu : HasCompactSupport u)
    (hJ : F.imaginaryForms.IsJet J.1 u) : F.imaginaryForms.jetGradient (A J) =ᵐ[T.volume]
      F.imaginaryForms.gradient fun x => changeForm (Z.toFun x) (u x) := by
  have h1 : F.imaginaryForms.IsSmooth fun x => changeForm (Z.toFun x) (u x) :=
    isSmooth_changeForm Z hJ.isSmooth
  obtain ⟨J', hJ'⟩ := h1.exists_isJet
    (hu.mono fun x hx h => hx ((congrArg _ h).trans (map_zero _)))
  have h2 : A J = J' := F.imaginaryForms.injective_jetValue <| Lp.ext <| by
    filter_upwards [hA J, hJ.fst_ae_eq, hJ'.fst_ae_eq] with x h1 h2 h3
    exact h1.trans ((congrArg _ h2).trans h3.symm)
  exact h2 ▸ hJ'.snd_ae_eq

/-- **The commutator** of the linearised equation for the metric `G` and of the matrices `Z` and `S`
is of order zero, if they are complex structures which belong to `G` and those of the self-dual
two-form `w` off a compact set. -/
theorem TwoForm.exists_commutator {w : F.TwoForm} {K : Set M} (hK : IsCompact K) {G : T.Metric}
    (hG : ∀ x ∉ K, G.toFun x = 1) (hS : ∀ x ∉ K, S.toFun x = S₀.toFun x)
    (hZ : ∀ x ∉ K, Z.toFun x = S₀.toFun x)
    (h₀ : ∀ f, w.lpStructure f =ᵐ[T.volume] fun x => changeForm (S₀.toFun x) (f x))
    (h : ∀ x, G.toFun x * Z.toFun x = S.toFun x * G.toFun x)
    (hs : ∀ k x, symbolMatrix k * S.toFun x = S.toFun x * symbolMatrix k)
    (hA : ∀ J, F.imaginaryForms.jetValue (A J) =ᵐ[T.volume]
      fun x => changeForm (Z.toFun x) (F.imaginaryForms.jetValue J x))
    {B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hB : ∀ f, B f =ᵐ[T.volume] fun x => changeForm (S.toFun x) (f x)) :
    ∃ C : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume, ∀ J,
      F.metricOperator G (A J) =
        B (F.metricOperator G J) + C (F.imaginaryForms.jetValue J) := by
  obtain ⟨Q, hQ, hQ'⟩ := exists_gradient_field (F := F.imaginaryForms) (F' := F.imaginaryForms)
    (Y := fun x => changeForm (Z.toFun x)) fun u hu => isSmooth_changeForm Z hu
  have hQ := hQ K hK T.volume
  have hm := MemLp.indicator hK.measurableSet.compl
    (memLp_top_const (μ := T.volume) (ContinuousLinearMap.id ℝ (ImaginaryForm 4)))
  have hG' (G : T.Metric) := G.memLp (μ := T.volume)
    (X := (PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) →L[ℝ] ImaginaryForm 4) continuous_metricSymbol
  let C := fieldMulL T.volume _ (hG' G) ∘L fieldMulL T.volume _ hQ +
    fieldMulL T.volume _ hm ∘L w.commutator
  refine ⟨C, MetricBundle.jets_induction (isClosed_eq ?_ ?_) fun J u hu hJ => Lp.ext ?_⟩
  · exact (F.metricOperator G).continuous.comp A.continuous
  · exact (B.continuous.comp (F.metricOperator G).continuous).add
      (C.continuous.comp F.imaginaryForms.jetValue.continuous)
  have h1 : F.imaginaryForms.jetGradient J =ᵐ[T.volume] F.imaginaryForms.gradient u := hJ.snd_ae_eq
  have h2 : F.imaginaryForms.jetValue J =ᵐ[T.volume] u := hJ.fst_ae_eq
  have h3 : F.principalPart = F.metricOperator 1 :=
    (MetricBundle.metricOperator_one continuous_metricSymbol metricSymbol_one).symm
  have h4 : F.metricOperator 1 (w.jetStructure J) =
      w.lpStructure (F.metricOperator 1 J) + w.commutator (F.imaginaryForms.jetValue J) :=
    h3 ▸ w.principalPart_jetStructure J
  have h5 := Lp.coeFn_add (w.lpStructure (F.metricOperator 1 J))
    (w.commutator (F.imaginaryForms.jetValue J))
  rw [← h4] at h5
  have h6 (G : T.Metric) : F.metricOperator G J =ᵐ[T.volume]
      fun x => metricSymbol (G.toFun x) (F.imaginaryForms.gradient u x) := by
    filter_upwards [coeFn_fieldMulL (hG' G) (F.imaginaryForms.jetGradient J), h1] with x h1 h2
    exact h1.trans (congrArg _ h2)
  have h7 : C (F.imaginaryForms.jetValue J) =ᵐ[T.volume] fun x =>
      metricSymbol (G.toFun x) (K.indicator Q x (u x)) +
        Kᶜ.indicator (fun _ => ContinuousLinearMap.id ℝ _) x
          (w.commutator (F.imaginaryForms.jetValue J) x) := by
    filter_upwards [h2, coeFn_fieldMulL hQ (F.imaginaryForms.jetValue J),
      coeFn_fieldMulL (hG' G) (fieldMulL T.volume _ hQ (F.imaginaryForms.jetValue J)),
      coeFn_fieldMulL hm (w.commutator (F.imaginaryForms.jetValue J)),
      Lp.coeFn_add (fieldMulL T.volume _ (hG' G) (fieldMulL T.volume _ hQ
        (F.imaginaryForms.jetValue J))) (fieldMulL T.volume _ hm (w.commutator
          (F.imaginaryForms.jetValue J)))] with x h1 h2 h3 h4 h5
    exact h5.trans (congrArg₂ (· + ·) (h3.trans (congrArg _ (h2.trans (congrArg _ h1)))) h4)
  filter_upwards [jetGradient_eq hA hu hJ,
    jetGradient_eq (fun J => (w.jetValue_jetStructure J) ▸ h₀ _) hu hJ, h5, h6 G, h6 1, h7,
    coeFn_fieldMulL (hG' G) (F.imaginaryForms.jetGradient (A J)),
    coeFn_fieldMulL (hG' 1) (F.imaginaryForms.jetGradient (w.jetStructure J)),
    hB (F.metricOperator G J), h₀ (F.metricOperator 1 J),
    Lp.coeFn_add (B (F.metricOperator G J)) (C (F.imaginaryForms.jetValue J))]
    with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  refine (h7.trans (congrArg _ h1)).trans (Eq.trans ?_
    (h11.trans (congrArg₂ (· + ·) (h9.trans (congrArg _ h4)) h6)).symm)
  by_cases hx : x ∈ K
  · rw [hQ' u x hJ.isSmooth, map_add, metricSymbol_mapForm (h x) fun k => hs k x,
      indicator_of_mem hx, indicator_of_notMem (notMem_compl_iff.2 hx)]
    exact congrArg _ (add_zero _).symm
  · have h12 : (fun y => changeForm (Z.toFun y) (u y)) =ᶠ[𝓝 x]
        fun y => changeForm (S₀.toFun y) (u y) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [hZ y hy]
    rw [MetricBundle.gradient_congr h12, indicator_of_notMem hx, indicator_of_mem hx, hG x hx,
      hS x hx]
    have h13 : F.metricOperator 1 J x = metricSymbol 1 (F.imaginaryForms.gradient u x) := h5
    refine ((h8.trans (congrArg _ h2)).symm.trans
      (h3.trans (congrArg (· + _) (h10.trans (congrArg _ h13))))).trans (congrArg _ ?_)
    exact (zero_add _).symm.trans (congrArg (· + _) (map_zero _).symm)

end QuaternionBundle

end FurtherProofs.Orbifold
