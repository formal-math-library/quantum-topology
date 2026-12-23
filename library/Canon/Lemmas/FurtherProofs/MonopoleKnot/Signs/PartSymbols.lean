/-
The linearised monopole equations for all metrics are an operator on forms and one on spinors.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ChangeForms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.LimitOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SumOperators

/-!
# Forms and spinors for all metrics

The principal part of the linearised monopole equations is the direct sum of an operator on
one-forms and of the Dirac operator, for each Riemannian metric.  Both remain Fredholm operators if
the metric changes on a compact set.

## Main definitions

* `FurtherProofs.MonopoleKnot.formOperator`: the operator on forms for a metric.
* `FurtherProofs.MonopoleKnot.SpincBundle.spinorOperator`: the Dirac operator for a metric.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.metricOperator_eq_prodMap`: the direct sum.
* `FurtherProofs.MonopoleKnot.isFredholm_formOperator_add`,
  `FurtherProofs.MonopoleKnot.SpincBundle.isFredholm_spinorOperator_add`: Fredholm operators.
-/

open scoped Manifold ContDiff Quaternion ENNReal Topology
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open MetricBundle (gradientMap gradientMap_apply continuous_gradientMap)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : ∀ G : T.Stretch, MetricBundle (T.stretch G) V'}
  {F'' : ∀ G : T.Stretch, MetricBundle (T.stretch G) W} {γ : Fin n → V' →L[ℝ] W}
  {y : Matrix (Fin n) (Fin n) ℝ → V →L[ℝ] V'} {Z : T.Stretch → M → V' →L[ℝ] V}

/-- Fredholm operators for all metrics. -/
private theorem isFredholm_add_of_isChange (hy : Continuous y)
    (h : ∀ (G : T.Stretch) (K : Set M), IsCompact K → (∀ x ∉ K, G.toFun x = 1) →
      MetricBundle.IsChange F (F' G) (fun x => y (G.toFun x)) (Z G)
        (fun x => gradientMap (G.toFun x) (y (G.toFun x))) K)
    (hF : ∀ G, IsParallelSymbol (F' G) (F'' G) γ) (hγ : PropertyP.IsDiracSymbol γ)
    (ha : Continuous fun m => symbolMap γ ∘L gradientMap m (y m))
    {b : F.jets →L[ℝ] Lp W 2 T.volume} (hb : F.IsLowerTerm b)
    (hf : (F.metricOperator ha 1 + b).IsFredholm) (G : T.Metric) :
    (F.metricOperator ha G + b).IsFredholm := by
  obtain ⟨K, hK, hG⟩ := G.exists_isCompact
  have h1 : MemLp (fun _ : M => symbolMap γ ∘L gradientMap 1 (y 1)) ∞ T.volume :=
    (1 : T.Metric).memLp (a := fun m => symbolMap γ ∘L gradientMap m (y m)) ha T.volume
  have h2 : MemLp (fun x => symbolMap γ ∘L gradientMap (G.toFun x) (y (G.toFun x))) ∞ T.volume :=
    G.memLp (a := fun m => symbolMap γ ∘L gradientMap m (y m)) ha T.volume
  exact (MetricBundle.isFredholm_index_eq_of_posDef hy (fun G hG => h G K hK hG) hF hγ hK
    G.posDef hG h2 h1 hb hf).1

end General

/-- The symbol of the operator on forms for the metric with the matrix `m`. -/
def formSymbol (m : Matrix (Fin 4) (Fin 4) ℝ) :
    (PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ) →L[ℝ] PiLp 2 fun _ : Fin 4 => ℝ :=
  symbolMap (valueSymbol ℝ) ∘L gradientMap m (formMap m (.id ℝ ℝ))

private theorem formMap_eq (m : Matrix (Fin 4) (Fin 4) ℝ) (y : (PiLp 2 fun _ : Fin 4 => ℝ) →L[ℝ]
    PiLp 2 fun _ : Fin 4 => ℝ) : formMap m y = gradientMap m y :=
  ContinuousLinearMap.ext fun a => PiLp.ext fun i => by rw [formMap_apply, gradientMap_apply]

/-- The symbol on forms in other words. -/
theorem formSymbol_eq (m : Matrix (Fin 4) (Fin 4) ℝ) :
    formSymbol m = symbolMap (valueSymbol ℝ) ∘L formMap m (formMap m (.id ℝ ℝ)) := by
  rw [formMap_eq m (formMap m (.id ℝ ℝ))]
  rfl

/-- The symbol of the Dirac operator for the metric with the matrix `m`. -/
def spinorSymbol (m : Matrix (Fin 4) (Fin 4) ℝ) : (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ] ℍ[ℝ] :=
  symbolMap cliffordSymbol ∘L gradientMap m (.id ℝ ℍ[ℝ])

private theorem continuous_formMap_id :
    Continuous fun m : Matrix (Fin 4) (Fin 4) ℝ => formMap m (.id ℝ ℝ) := by
  refine continuous_clm_apply.2 fun a => (PiLp.continuousLinearEquiv 2 ℝ
    fun _ : Fin 4 => ℝ).toHomeomorph.comp_continuous_iff.1 (continuous_pi fun i => ?_)
  refine (continuous_finsetSum Finset.univ fun j _ =>
    (continuous_apply_apply i j).smul (continuous_const (y := a j))).congr fun m => ?_
  exact (formMap_apply m (.id ℝ ℝ) a i).symm

theorem continuous_formSymbol : Continuous formSymbol :=
  continuous_const.clm_comp (continuous_gradientMap continuous_formMap_id)

theorem continuous_spinorSymbol : Continuous spinorSymbol :=
  continuous_const.clm_comp (continuous_gradientMap continuous_const)

theorem formSymbol_one : formSymbol 1 = symbolMap (valueSymbol ℝ) := ContinuousLinearMap.ext
  fun v => congrArg (symbolMap (valueSymbol ℝ)) (PiLp.ext fun i =>
    (gradientMap_apply 1 (formMap 1 (.id ℝ ℝ)) v i).trans (by
      simp [Matrix.one_apply]))

theorem spinorSymbol_one : spinorSymbol 1 = symbolMap cliffordSymbol := ContinuousLinearMap.ext
  fun v => congrArg (symbolMap cliffordSymbol) (PiLp.ext fun i =>
    (gradientMap_apply 1 (.id ℝ ℍ[ℝ]) v i).trans (by
      simp [Matrix.one_apply]))

section Parts

variable {V V' W W' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {n : ℕ} {y : WithLp 2 (V × V') →L[ℝ]
    WithLp 2 (W × W')}

private theorem mapForm_fst_gradientMap (m : Matrix (Fin n) (Fin n) ℝ) {y₁ : V →L[ℝ] W}
    (h : ∀ p, (y p).fst = y₁ p.fst) (v : PiLp 2 fun _ : Fin n => WithLp 2 (V × V')) :
    mapForm n (fstL 2 ℝ W W').toLinearMap (gradientMap m y v) =
      gradientMap m y₁ (mapForm n (fstL 2 ℝ V V').toLinearMap v) := PiLp.ext fun i => by
  rw [mapForm_apply, gradientMap_apply, gradientMap_apply]
  refine (map_sum (fstL 2 ℝ W W') (fun j => m i j • y (v j)) Finset.univ).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  exact (map_smul (fstL 2 ℝ W W') _ _).trans (congrArg (m i j • ·) (h (v j)))

private theorem mapForm_snd_gradientMap (m : Matrix (Fin n) (Fin n) ℝ) {y₂ : V' →L[ℝ] W'}
    (h : ∀ p, (y p).snd = y₂ p.snd) (v : PiLp 2 fun _ : Fin n => WithLp 2 (V × V')) :
    mapForm n (sndL 2 ℝ W W').toLinearMap (gradientMap m y v) =
      gradientMap m y₂ (mapForm n (sndL 2 ℝ V V').toLinearMap v) := PiLp.ext fun i => by
  rw [mapForm_apply, gradientMap_apply, gradientMap_apply]
  refine (map_sum (sndL 2 ℝ W W') (fun j => m i j • y (v j)) Finset.univ).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  exact (map_smul (sndL 2 ℝ W W') _ _).trans (congrArg (m i j • ·) (h (v j)))

private theorem fst_symbolMap (γ : Fin n → V →L[ℝ] W) (γ' : Fin n → V' →L[ℝ] W')
    (v : PiLp 2 fun _ : Fin n => WithLp 2 (V × V')) : (symbolMap (prodSymbol γ γ') v).fst =
      symbolMap γ (mapForm n (fstL 2 ℝ V V').toLinearMap v) := by
  rw [symbolMap_apply, symbolMap_apply]
  exact map_sum (fstL 2 ℝ W W') (fun i => prodSymbol γ γ' i (v i)) Finset.univ

private theorem snd_symbolMap (γ : Fin n → V →L[ℝ] W) (γ' : Fin n → V' →L[ℝ] W')
    (v : PiLp 2 fun _ : Fin n => WithLp 2 (V × V')) : (symbolMap (prodSymbol γ γ') v).snd =
      symbolMap γ' (mapForm n (sndL 2 ℝ V V').toLinearMap v) := by
  rw [symbolMap_apply, symbolMap_apply]
  exact map_sum (sndL 2 ℝ W W') (fun i => prodSymbol γ γ' i (v i)) Finset.univ

end Parts

private theorem fst_metricSymbol (m : Matrix (Fin 4) (Fin 4) ℝ)
    (v : PiLp 2 fun _ : Fin 4 => PairSpace) : (metricSymbol m v).fst =
      formSymbol m (mapForm 4 (fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).toLinearMap v) :=
  (fst_symbolMap (valueSymbol ℝ) cliffordSymbol _).trans (congrArg (symbolMap (valueSymbol ℝ))
    (mapForm_fst_gradientMap m (fun p => PiLp.ext fun i => by
      rw [formMap_apply]
      rfl) v))

private theorem snd_metricSymbol (m : Matrix (Fin 4) (Fin 4) ℝ)
    (v : PiLp 2 fun _ : Fin 4 => PairSpace) : (metricSymbol m v).snd =
      spinorSymbol m (mapForm 4 (sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).toLinearMap v) :=
  (snd_symbolMap (valueSymbol ℝ) cliffordSymbol _).trans (congrArg (symbolMap cliffordSymbol)
    (mapForm_snd_gradientMap m (fun _ => rfl) v))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4}

/-- The operator on forms for the metric `G`: the codifferential and the self-dual part of the
differential. -/
def formOperator (G : T.Metric) : (MetricBundle.trivial T ℝ).forms.jets →L[ℝ]
    Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume :=
  (MetricBundle.trivial T ℝ).forms.metricOperator continuous_formSymbol G

/-- The Dirac operator for the metric `G`. -/
def SpincBundle.spinorOperator (S : SpincBundle T) (G : T.Metric) :
    S.plus.jets →L[ℝ] Lp ℍ[ℝ] 2 T.volume :=
  S.plus.metricOperator continuous_spinorSymbol G

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- The forms for another metric. -/
private theorem isChange_forms_stretch {K : Set M} (G : T.Stretch) (hK : IsCompact K)
    (h1 : ∀ x ∉ K, G.toFun x = 1) :
    MetricBundle.IsChange (MetricBundle.trivial T ℝ).forms
      ((MetricBundle.trivial T ℝ).stretch G).forms (fun x => formMap (G.toFun x) (.id ℝ ℝ))
      (fun x => formMap (G.toFun x)⁻¹ (.id ℝ ℝ))
      (fun x => gradientMap (G.toFun x) (formMap (G.toFun x) (.id ℝ ℝ))) K := by
  have h2 : (MetricBundle.trivial T ℝ).IsCovered ((MetricBundle.trivial T ℝ).stretch G) (.refl M)
      fun _ => .refl ℝ ℝ := fun k l x hx hk hl =>
    ((MetricBundle.trivial T ℝ).isIdentification_ofSet isOpen_univ).isCovered k l x hx hk hl
  have h3 := MetricBundle.isChange_forms (F' := (MetricBundle.trivial T ℝ).stretch G) G
    (R := fun _ => 1) (fun _ => one_mem _) (fun _ _ => stronglyMeasurable_const)
    (fun i x => by rw [one_mul]; rfl) h2 hK.isClosed.isOpen_compl (by rwa [compl_compl])
    ((MetricBundle.trivial T ℝ).isIdentification_stretch hK.isClosed.isOpen_compl h1) h1
    (fun _ _ => rfl) fun _ _ => rfl
  simp only [one_mul, compl_compl, formMap_eq _ (formMap _ _)] at h3
  exact h3

/-- The spinors for another metric. -/
private theorem isChange_plus_stretch (S : SpincBundle T) {K : Set M} (G : T.Stretch)
    (hK : IsCompact K) (h1 : ∀ x ∉ K, G.toFun x = 1) :
    MetricBundle.IsChange S.plus (S.stretch G).plus (fun _ => .id ℝ ℍ[ℝ]) (fun _ => .id ℝ ℍ[ℝ])
      (fun x => gradientMap (G.toFun x) (.id ℝ ℍ[ℝ])) K := by
  refine MetricBundle.isChange_gradientMap hK h1 (fun _ h => h) (fun _ h => h) (fun _ _ => rfl)
    (fun _ _ => rfl) stronglyMeasurable_const (B := 1)
    (fun _ _ => ContinuousLinearMap.norm_id_le) (fun _ _ => ContinuousLinearMap.norm_id_le)
    fun x hx => ⟨fun _ => rfl, fun u hu i => ?_⟩
  have h2 : ∀ᶠ y in 𝓝 x, G.toFun y = 1 :=
    Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hx) h1
  simpa [SpincBundle.covariant] using S.covariant_stretch h2 0 u i

/-- **The operator on forms** remains a Fredholm operator if the metric changes. -/
theorem isFredholm_formOperator_add {b : (MetricBundle.trivial T ℝ).forms.jets →L[ℝ]
      Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume}
    (hb : (MetricBundle.trivial T ℝ).forms.IsLowerTerm b) (h : (formOperator 1 + b).IsFredholm)
    (G : T.Metric) : (formOperator G + b).IsFredholm :=
  isFredholm_add_of_isChange continuous_formMap_id
    (fun G _ hK hG => isChange_forms_stretch G hK hG)
    (fun G => ((MetricBundle.trivial T ℝ).stretch G).isParallelSymbol_valueSymbol)
    isDiracSymbol_valueSymbol continuous_formSymbol hb h G

/-- **The Dirac operator** remains a Fredholm operator if the metric changes. -/
theorem SpincBundle.isFredholm_spinorOperator_add (S : SpincBundle T)
    {b : S.plus.jets →L[ℝ] Lp ℍ[ℝ] 2 T.volume} (hb : S.plus.IsLowerTerm b)
    (h : (S.spinorOperator 1 + b).IsFredholm) (G : T.Metric) :
    (S.spinorOperator G + b).IsFredholm :=
  isFredholm_add_of_isChange continuous_const
    (fun G _ hK hG => isChange_plus_stretch S G hK hG)
    (fun G => (S.stretch G).isParallelSymbol_cliffordSymbol)
    isDiracSymbol_cliffordSymbol continuous_spinorSymbol hb h G

/-- **The linearised equations for all metrics** are a direct sum. -/
theorem SpincBundle.metricOperator_eq_prodMap (S : SpincBundle T) (G : T.Metric) :
    (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T.volume).toContinuousLinearMap ∘L
      S.metricOperator G ∘L
        (MetricBundle.prodJets (MetricBundle.trivial T ℝ).forms S.plus).symm.toContinuousLinearMap =
          (formOperator G).prodMap (S.spinorOperator G) :=
  MetricBundle.metricOperator_prod (ha := continuous_formSymbol)
    (ha' := continuous_spinorSymbol) (hb := continuous_metricSymbol) fst_metricSymbol
    snd_metricSymbol G

end FurtherProofs.MonopoleKnot
