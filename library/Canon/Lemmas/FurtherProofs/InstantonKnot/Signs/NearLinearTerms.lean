/-
Complex linear terms over near closed manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.NearSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.OrderZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LinearParts

/-!
# Complex linear operators over near manifolds

A field of complex structures over a closed manifold commutes with the symbol of an operator of
first order.  The commutator with the operator is a field of linear maps, and it depends
continuously on the metric and the connection.  So an operator over a near manifold becomes complex
linear with a term of order zero that is near the one for the first manifold.

## Main results

* `FurtherProofs.InstantonKnot.IsComplexField.exists_norm_commutator_sub_le`: the commutators.
* `FurtherProofs.InstantonKnot.IsComplexField.IsLinearTerm.exists_near`: **complex linear terms.**
-/

open scoped ContDiff Topology NNReal
open Set Filter UniformSpace Module

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} {Y : N → V →L[ℝ] V}

/-- **Frames by smooth sections** with bounded derivatives. -/
theorem MetricBundle.exists_basis_norm_gradient_le (F : MetricBundle T V)
    (K : SmoothSection F → SmoothSection F) : ∃ C, ∀ x,
      ∃ (b : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V) (s : Fin (finrank ℝ V) → SmoothSection F),
        ∀ j, s j x = b j ∧ ‖F.gradient (s j) x‖ ≤ C ∧ ‖F.gradient (K (s j)) x‖ ≤ C := by
  have h1 := (isCompact_univ (X := N)).mem_prod_nhdsSet_of_forall (l := (atTop : Filter ℝ))
    (s := {z | ∃ (b : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V)
      (s : Fin (finrank ℝ V) → SmoothSection F), ∀ j, s j z.2 = b j ∧
        ‖F.gradient (s j) z.2‖ ≤ z.1 ∧ ‖F.gradient (K (s j)) z.2‖ ≤ z.1}) fun x _ => ?_
  · rw [nhdsSet_univ, ← principal_univ] at h1
    exact (eventually_prod_principal_iff.1 h1).exists.imp fun C h x => h x (mem_univ x)
  set b := stdOrthonormalBasis ℝ V
  choose s hs hb using fun j => F.exists_read_eventuallyEq (T.mem_source_index x) (b j)
  have h2 (u : SmoothSection F) : ∀ᶠ z in atTop ×ˢ 𝓝 x, ‖F.gradient u z.2‖ ≤ z.1 :=
    ((eventually_ge_atTop (‖F.gradient u x‖ + 1)).prod_mk
      (((MetricBundle.isSmooth_gradient u.isSmooth).continuous_norm.tendsto x).eventually
        (Iic_mem_nhds (lt_add_one _)))).mono fun z hz => hz.2.trans hz.1
  let v (j : Fin (finrank ℝ V)) : SmoothSection F := .mk F (s j) (hs j)
  filter_upwards [eventually_all.2 fun j => h2 (v j), eventually_all.2 fun j => h2 (K (v j)),
    eventually_all.2 fun j => tendsto_snd.eventually (hb j)] with z h3 h4 h5
  refine ⟨b.map (F.turn (T.index x) z.2).symm, v, fun j => ⟨?_, h3 j, h4 j⟩⟩
  rw [OrthonormalBasis.map_apply]
  exact (F.turn (T.index x) z.2).eq_symm_apply.2 (h5 j)

/-- The commutator of an operator of first order and a complex structure is a field of linear
maps. -/
private theorem IsComplexField.exists_field (hY : IsComplexField F β Y)
    (h : IsParallelSymbol F F β) : ∃ X : N → V →ₗ[ℝ] V, ∀ (u : SmoothSection F) x,
      h.operator (hY.sections u) x - Y x (h.operator u x) = X x (u x) :=
  (h.hasSymbol_operator.isFunctionLinear_commutator (K := hY.sections.toLinearEquiv.toLinearMap)
    (Y := fun x => (Y x).toLinearMap) (fun _ _ => rfl) hY.symbol_apply).exists_field

variable [MeasurableSpace N] [BorelSpace N]

/-- **Commutators over near manifolds** are near each other. -/
theorem IsComplexField.exists_norm_commutator_sub_le (hY : IsComplexField F β Y)
    (h : IsParallelSymbol F F β) : ∃ C : ℝ≥0, ∀ {T' : MetricFrame I N n} {F' : MetricBundle T' V}
      {δ : ℝ≥0}, F.IsNear F' δ → ∀ (hY' : IsComplexField F' β Y) (h' : IsParallelSymbol F' F' β)
      (u : SmoothSection F) (u' : SmoothSection F'), (∀ x, u' x = u x) → ∀ x,
      ‖(h'.operator (hY'.sections u') x - Y x (h'.operator u' x)) -
        (h.operator (hY.sections u) x - Y x (h.operator u x))‖ ≤ C * δ * ‖u x‖ := by
  obtain ⟨C, hC⟩ := F.exists_basis_norm_gradient_le hY.sections
  obtain ⟨X, hX⟩ := hY.exists_field h
  refine ⟨finrank ℝ V * (‖symbolMap β‖₊ * (2 * C.toNNReal + 2)),
    fun {T' F' δ} hF hY' h' u u' hu x => ?_⟩
  obtain ⟨X', hX'⟩ := hY'.exists_field h'
  obtain ⟨b, s, hs⟩ := hC x
  have h1 (j) : ‖(X' x - X x) (b j)‖ ≤ ‖symbolMap β‖ * (2 * C.toNNReal + 2) * δ := by
    obtain ⟨h2, h3, h4⟩ := hs j
    have h5 := hX (s j) x
    have h6 := hX' (.mk F' (s j) (hF.isSmooth_iff.2 (s j).isSmooth)) x
    have h7 : (X' x - X x) (b j) = symbolMap β (F'.gradient (hY.sections (s j)) x -
        F.gradient (hY.sections (s j)) x) -
          Y x (symbolMap β (F'.gradient (s j) x - F.gradient (s j) x)) := by
      rw [LinearMap.sub_apply, ← h2]
      refine (congrArg₂ (· - ·) h6 h5).symm.trans ?_
      rw [map_sub, map_sub, map_sub]
      exact sub_sub_sub_comm _ _ _ _
    have h8 {v : SmoothSection F} (hv : ‖v x‖ = 1) (hv' : ‖F.gradient v x‖ ≤ C) :
        ‖symbolMap β (F'.gradient v x - F.gradient v x)‖ ≤
          ‖symbolMap β‖ * (δ * (C.toNNReal + 1)) := by
      refine (symbolMap β).le_opNorm_of_le ((hF.norm_sub_le x v.isSmooth).trans ?_)
      rw [hv]
      gcongr
      exact hv'.trans (Real.le_coe_toNNReal C)
    have h9 : ‖s j x‖ = 1 := by rw [h2, b.norm_eq_one]
    rw [h7]
    refine (norm_sub_le_of_le (h8 ((hY.norm_apply x _).trans h9) h4)
      ((hY.norm_apply x _).trans_le (h8 h9 h3))).trans_eq ?_
    ring
  rw [hX, hX', hu, ← LinearMap.sub_apply]
  conv_lhs => rw [← b.sum_repr' (u x), map_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => ‖symbolMap β‖ * (2 * C.toNNReal + 2) * δ * ‖u x‖)
    fun j _ => ?_).trans_eq ?_
  · rw [map_smul, norm_smul, mul_comm]
    refine mul_le_mul (h1 j) ?_ (norm_nonneg _) (by positivity)
    exact (norm_inner_le_norm _ _).trans_eq (by rw [b.norm_eq_one, one_mul])
  · simp
    ring

/-- **Complex linear terms over near manifolds** are near each other. -/
theorem IsComplexField.IsLinearTerm.exists_near {hY : IsComplexField F β Y}
    {h : IsParallelSymbol F F β}
    {b : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hb : hY.IsLinearTerm h b) : ∃ C : ℝ≥0, ∀ {T' : MetricFrame I N n} {F' : MetricBundle T' V}
      {δ δ' : ℝ≥0} (hF : F.IsNear F' δ), F.IsNear F' δ' → ∀ {hY' : IsComplexField F' β Y}
      {h' : IsParallelSymbol F' F' β}
      {b₀ : Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')},
      hY'.IsLinearTerm h' b₀ → ∃ b', hY'.IsLinearTerm h' b' ∧
        ‖hF.sliceChange.symm.arrowCongr hF.sliceChange.symm b' - b‖ ≤ C * δ' := by
  obtain ⟨C, hC⟩ := hY.exists_norm_commutator_sub_le h
  refine ⟨C, fun {T' F' δ δ'} hF hF' {hY' h' b₀} hb₀ =>
    ⟨hY'.linearPart b₀ (hF.sliceChange.arrowCongr hF.sliceChange b),
      hY'.isLinearTerm_linearPart hb₀ _, ?_⟩⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih v =>
    set S := hF.sliceChange
    have hS (w : SmoothSection F') :
        S.symm w = (hF.sectionEquiv.symm w : Completion (SmoothSection F)) :=
      S.symm_apply_eq.2 (hF.sliceChange_coe fun _ => rfl).symm
    have hJ (x : Completion (SmoothSection F')) : S.symm (hY'.term x) = hY.term (S.symm x) := by
      induction x using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih w =>
        rw [hY'.term_coe, hS, hS, hY.term_coe]
        rfl
    have hj (x : Completion (SmoothSection F)) : hY.term (hY.term x) = -x :=
      DFunLike.congr_fun hY.term_comp_term x
    set v' := hF.sectionEquiv v
    have h1 := hY'.linearPart_add_operator hb₀ (S.arrowCongr S b) v'
    have h2 : S v = (v' : Completion (SmoothSection F')) := hF.sliceChange_coe fun _ => rfl
    have h3 (w : SmoothSection F') {w' : SmoothSection F} (hw : hF.sectionEquiv.symm w = w') :
        S.symm (S.arrowCongr S b w) = b w' :=
      (S.symm_apply_apply _).trans (congrArg b ((hS w).trans (congrArg _ hw)))
    have h4 := congrArg S.symm h1
    rw [map_add, map_smul, map_sub, hJ, map_add, map_add, h3 v' (w' := v) rfl,
      h3 (hY'.sections v') (w' := hY.sections v) rfl, eq_sub_of_add_eq (hb v), hS, hS] at h4
    have h5 : (S.symm.arrowCongr S.symm (hY'.linearPart b₀ (S.arrowCongr S b)) - b) v =
        S.symm (hY'.linearPart b₀ (S.arrowCongr S b) v') - b v :=
      congrArg (fun x => S.symm (hY'.linearPart b₀ (S.arrowCongr S b) x) - b v) h2
    set d := hF.sectionEquiv.symm (h'.operator v')
    set k := hF.sectionEquiv.symm (h'.operator (hY'.sections v'))
    have h6 := SmoothSection.norm_le_mul (v := (k - hY.sections d) -
      (h.operator (hY.sections v) - hY.sections (h.operator v))) (w := v) (C := C * δ')
        (hC hF' hY' h' v v' fun _ => rfl)
    have h7 : S.symm (hY'.linearPart b₀ (S.arrowCongr S b) v') - b v = (-(1 / 2) : ℝ) •
        hY.term (((k - hY.sections d) - (h.operator (hY.sections v) -
          hY.sections (h.operator v)) : SmoothSection F) : Completion (SmoothSection F)) := by
      rw [eq_sub_of_add_eq h4]
      simp only [Completion.coe_sub, map_sub, map_add, ← hY.term_coe, hj]
      module
    have h8 (x : Completion (SmoothSection F)) : ‖hY.term x‖ = ‖x‖ :=
      LinearIsometryEquiv.norm_map _ x
    rw [h5, h7, norm_smul, h8, Completion.norm_coe, Completion.norm_coe]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans h6
    norm_num

end FurtherProofs.InstantonKnot
