/-
Unions of manifolds which are locally the product of a surface and a flat plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneFactor

/-!
# Unions of products of surfaces and planes

A manifold which is the union of two others is locally the product of a surface and a flat plane if
both of them are.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.riemann_eq`: gauges which correspond
  have the same curvature.
* `FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor.of_gauge`: a gauge of a product
  corresponds to one.
* `FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor.eq_of_isIdentification`: the curvature
  of the surfaces does not depend on the gauges.
* `FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor.exists_abs_le`: it is bounded on compact
  sets.
* `FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor.union`: unions.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] {j : OpenPartialHomeomorph L M} {x : L}

/-- **Gauges which correspond have the same curvature.** -/
theorem IsIdentification.riemann_eq {n : ℕ} {T : MetricFrame I M n} {T₁ : MetricFrame I₁ L n}
    {k : T.Index} {l : T₁.Index} (h : T₁.IsIdentification T j) (hx : x ∈ j.source)
    (hl : x ∈ T₁.source l) (hk : j x ∈ T.source k)
    (ht : ∀ y ∈ j.source, T.turn k (j y) = T₁.turn l y) (a b : Fin n) :
    T₁.riemann l a b x = T.riemann k a b (j x) := by
  have h1 {y : L} (hy : y ∈ j.source) (hl : y ∈ T₁.source l) (hk : j y ∈ T.source k)
      (a b m : Fin n) : T₁.leviCivita l a b m y = T.leviCivita k a b m (j y) := by
    simp only [leviCivita, h.bracket_eq hy hl hk ht]
  have h2 (c a b m : Fin n) : frameDeriv (T₁.gauge l) c (T₁.leviCivita l a b m) x =
      frameDeriv (T.gauge k) c (T.leviCivita k a b m) (j x) := by
    have h3 : T₁.leviCivita l a b m =ᶠ[𝓝 x] T.leviCivita k a b m ∘ j := by
      filter_upwards [j.open_source.mem_nhds hx, (T₁.isOpen_source l).mem_nhds hl,
        (j.continuousAt hx).eventually ((T.isOpen_source k).mem_nhds hk)] with y h4 h5 h6
      exact h1 h4 h5 h6 a b m
    rw [frameDeriv, h3.mfderiv_eq, mfderiv_comp x
      ((T.contMDiffAt_leviCivita hk a b m).mdifferentiableAt (by simp))
        ((h.contMDiffAt hx).mdifferentiableAt (by simp))]
    exact congrArg (mfderiv I 𝓘(ℝ, ℝ) (T.leviCivita k a b m) (j x))
      (h.mfderiv_gauge hx (ht x hx) c)
  funext m p
  simp only [riemann, h.bracket_eq hx hl hk ht, h1 hx hl hk, h2]

variable {T : MetricFrame I M 4} {κ : M → ℝ}

/-- The curvature of the bundle of one-forms determines the one of the surfaces. -/
private theorem HasPlaneFactor.curvatureMap_apply (hT : T.HasPlaneFactor κ) (p : M) :
    (MetricBundle.trivial T ℝ).forms.curvatureMap 0 1 p (WithLp.toLp 2 (Pi.single 1 1)) 0 =
      κ p := by
  set k := T.index p
  have hk : p ∈ T.source k := T.mem_source_index p
  set t := T.turn k p
  have ht (i : Fin 4) : t i 2 = (1 : Matrix (Fin 4) (Fin 4) ℝ) i 2 ∧
    t i 3 = (1 : Matrix (Fin 4) (Fin 4) ℝ) i 3 := ⟨hT.turn hk i le_rfl, hT.turn hk i (by decide)⟩
  have hd : t 0 0 * t 1 1 - t 0 1 * t 1 0 = 1 := by
    have h : t.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k p)).2
    simpa [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, ht, sub_eq_add_neg] using h
  set F := (MetricBundle.trivial T ℝ).forms
  have h1 (v : PiLp 2 fun _ : Fin 4 => ℝ) (i : Fin 4) :
      (F.turn k p).symm v i = ∑ m, t m i * v m := rfl
  have h2 (v : PiLp 2 fun _ : Fin 4 => ℝ) (i : Fin 4) :
      F.turn k p v i = ∑ m, t i m * v m := rfl
  have h3 (a b : Fin 4) (v : PiLp 2 fun _ : Fin 4 => ℝ) (i : Fin 4) :
      F.gaugeCurvature k a b p v i = ∑ l, κ p * planeForm 0 1 a b * planeForm 0 1 i l * v l := by
    have h4 (i : Fin 4) : (MetricBundle.trivial T ℝ).gaugeForm k i = fun _ => 0 := by
      ext
      simp [MetricBundle.gaugeForm_apply]
    have h5 : (MetricBundle.trivial T ℝ).gaugeCurvature k a b p = 0 := by
      simp [MetricBundle.gaugeCurvature, h4, frameDeriv_fun_const, Ring.lie_def]
    refine ((MetricBundle.trivial T ℝ).forms_gaugeCurvature_apply hk a b v i).trans ?_
    simp [h5, hT.riemann hk]
  have h4 (v : PiLp 2 fun _ : Fin 4 => ℝ) : F.curvatureMap 0 1 p v = (F.turn k p).symm
      (∑ a, ∑ b, (t a 0 * t b 1) • F.gaugeCurvature k a b p (F.turn k p v)) := by
    simp [MetricBundle.curvatureMap, k, t]
  rw [h4, h1]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, h3, h2]
  simp [Fin.sum_univ_four, planeForm, Matrix.single_apply, ht]
  linear_combination (κ p * (t 0 0 * t 1 1 - t 0 1 * t 1 0) + κ p) * hd

variable {T₁ : MetricFrame I₁ L 4} {κ₁ : L → ℝ}

/-- The conditions in a gauge are carried to the gauge which corresponds to it. -/
theorem HasPlaneFactor.of_gauge (h₁ : T₁.HasPlaneFactor κ₁) (h : T₁.IsIdentification T j)
    {k : T.Index} {l : T₁.Index} (hx : x ∈ j.source) (hl : x ∈ T₁.source l) (hk : j x ∈ T.source k)
    (ht : ∀ y ∈ j.source, T.turn k (j y) = T₁.turn l y) :
    (∀ a b, 2 ≤ b → T.turn k (j x) a b = (1 : Matrix (Fin 4) (Fin 4) ℝ) a b) ∧
      (∀ a b m, 2 ≤ b → T.connection k a (j x) b m = 0) ∧
      ∀ a b, T.riemann k a b (j x) = (κ₁ x * planeForm 0 1 a b) • planeForm 0 1 := by
  refine ⟨fun a b hb => ?_, fun a b m hb => ?_, fun a b => ?_⟩
  · rw [ht x hx, h₁.turn hl a hb]
  · rw [← h.connection_eq hx (iff_of_true hl hk) ht, h₁.connection hl a m hb]
  · rw [← h.riemann_eq hx hl hk ht, h₁.riemann hl]

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [FiniteDimensional ℝ E₁]
  [BoundarylessManifold I₁ L]

/-- **The curvature of the surfaces** does not depend on the gauges. -/
theorem HasPlaneFactor.eq_of_isIdentification (h₁ : T₁.HasPlaneFactor κ₁) (hT : T.HasPlaneFactor κ)
    (h : T₁.IsIdentification T j) (hx : x ∈ j.source) : κ₁ x = κ (j x) := by
  rw [← h₁.curvatureMap_apply, ← hT.curvatureMap_apply, h.trivial.forms.curvatureMap_eq hx]

omit [CompleteSpace E] in
/-- The curvature of the surfaces is bounded on compact sets. -/
theorem HasPlaneFactor.exists_abs_le (hT : T.HasPlaneFactor κ) {K : Set M} (hK : IsCompact K) :
    ∃ C, ∀ x ∈ K, |κ x| ≤ C := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨C, hC⟩ := (MetricBundle.trivial T ℝ).forms.exists_norm_curvatureMap_le hK
  refine ⟨C, fun x hx => ?_⟩
  rw [← hT.curvatureMap_apply, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ 0).trans ((ContinuousLinearMap.le_of_opNorm_le _ (hC x hx 0 1)
    _).trans_eq (by simp))

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {L' : Type*}
  [TopologicalSpace L'] [ChartedSpace H₂ L'] [IsManifold I₂ ∞ L'] [BoundarylessManifold I₂ L']
  {T₂ : MetricFrame I₂ L' 4} {κ₂ : L' → ℝ} {j' : OpenPartialHomeomorph L' M}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- **Unions** of products of surfaces and planes. -/
theorem HasPlaneFactor.union (h₁ : T₁.HasPlaneFactor κ₁) (h₂ : T₂.HasPlaneFactor κ₂)
    (h : T₁.IsUnion I T₂ j j') :
    h.union.HasPlaneFactor fun p => pushFun j (pushFun j' 0 κ₂ p) κ₁ p := by
  have := FiniteDimensional.complete ℝ E₂
  have key (k : h.union.Index) (p : M) (hp : p ∈ h.union.source k) :
      (∀ a b, 2 ≤ b → h.union.turn k p a b = (1 : Matrix (Fin 4) (Fin 4) ℝ) a b) ∧
        (∀ a b m, 2 ≤ b → h.union.connection k a p b m = 0) ∧
        ∀ a b, h.union.riemann k a b p =
          (pushFun j (pushFun j' 0 κ₂ p) κ₁ p * planeForm 0 1 a b) • planeForm 0 1 := by
    obtain k | k := k
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = p :=
        ⟨j.symm p, j.map_target hp.1, j.right_inv hp.1⟩
      have hl : x ∈ T₁.source k := by simpa [j.left_inv hx] using hp.2
      rw [pushFun_apply _ _ hx]
      exact h₁.of_gauge h.isIdentification_left hx hl hp fun y hy => pushFun_apply _ _ hy
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j'.source, j' x = p :=
        ⟨j'.symm p, j'.map_target hp.1, j'.right_inv hp.1⟩
      have hl : x ∈ T₂.source k := by simpa [j'.left_inv hx] using hp.2
      have hκ : pushFun j (pushFun j' 0 κ₂ (j' x)) κ₁ (j' x) = κ₂ x := by
        by_cases hp' : j' x ∈ j.target
        · rw [pushFun_of_mem _ _ hp', h₁.eq_of_isIdentification h₂ h.isIdentification
            ⟨j.map_target hp', by simpa [j.right_inv hp'] using hp.1⟩,
            OpenPartialHomeomorph.coe_trans, Function.comp_apply, j.right_inv hp', j'.left_inv hx]
        · rw [pushFun, if_neg hp', pushFun_apply _ _ hx]
      rw [hκ]
      exact h₂.of_gauge h.isIdentification_right hx hl hp fun y hy => pushFun_apply _ _ hy
  exact ⟨fun hk a b hb => (key _ _ hk).1 a b hb, fun hk a m b hb => (key _ _ hk).2.1 a b m hb,
    fun hk => (key _ _ hk).2.2⟩

end FurtherProofs.InstantonKnot.MetricFrame
