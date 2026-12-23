/-
Operators of Dirac type with complex linear terms of order zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.FieldTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndWeight
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EvolutionFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexFields

/-!
# Complex linear operators of Dirac type

Let `Y` be a field of complex structures of the fibres of a bundle over a closed manifold, which
commutes with the symbol of an operator of Dirac type.  The complex linear part of the operator
differs from it by a term of order zero, and with a small shift it has no kernel.

## Main results

* `FurtherProofs.InstantonKnot.isSmooth_field_path`: fields of linear maps take smooth paths to
  smooth paths.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_complexTerm`: complex linear operators
  without kernel.
* `FurtherProofs.InstantonKnot.IsComplexField.exists_isLinearTerm`: the terms of order zero.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} {K : End ℝ (SmoothSection F)}
  {Y : N → V →ₗ[ℝ] V}

/-- **Fields of linear maps** of the fibres take smooth paths to smooth paths. -/
theorem isSmooth_field_path (hK : ∀ u x, K u x = Y x (u x)) {u : ℝ × N → V}
    (hu : F.cylinder.IsSmooth u) : F.cylinder.IsSmooth fun p => K (hu.path p.1) p.2 := by
  have hY (w : N → V) (hw : F.IsSmooth w) : F.IsSmooth fun x => Y x (w x) :=
    (congrArg F.IsSmooth (funext fun x => hK (.mk F w hw) x)).mp (K (.mk F w hw)).isSmooth
  refine MetricBundle.isSmooth_iff.2 fun p => ?_
  set k := T.index p.2
  have hk : p.2 ∈ T.source k := T.mem_source_index p.2
  refine (MetricBundle.isSmoothAt_iff (F := F.cylinder) (k := k) hk).2 ?_
  let A (x : N) : V →L[ℝ] V := ((F.turn k x).toLinearEquiv.toLinearMap ∘ₗ Y x ∘ₗ
    (F.turn k x).symm.toLinearEquiv.toLinearMap).toContinuousLinearMap
  have hA : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ A p.2 := contMDiffAt_clm_of_apply fun v =>
    (MetricBundle.contMDiffOn_turn_comp hY k v).contMDiffAt ((T.isOpen_source k).mem_nhds hk)
  refine ((hA.comp p contMDiffAt_snd).clm_apply
    ((MetricBundle.isSmoothAt_iff (F := F.cylinder) (k := k) hk).1
      (hu.isSmoothAt p))).congr_of_eventuallyEq
      (.of_forall fun q => ?_)
  refine (congrArg (F.turn k q.2) (hK _ _)).trans (congrArg (fun v => F.turn k q.2 (Y q.2 v)) ?_)
  exact ((F.turn k q.2).symm_apply_apply _).symm

/-- **The symbol** of an operator with a parallel symbol. -/
theorem IsParallelSymbol.hasSymbol_operator (h : IsParallelSymbol F F β) :
    HasSymbol F (fun i => (β i : V →ₗ[ℝ] V)) h.operator := fun φ hφ u v hv x => by
  have e : (v : N → V) = fun y => φ y • u y := funext hv
  rw [h.operator_apply, h.operator_apply, e, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MetricBundle.deriv_smul (hφ.mdifferentiableAt (by simp)) (u.isSmooth.isDiffAt x), map_add,
    map_smul, map_smul, add_comm]
  rfl

/-- **Complex linear operators without kernel**: an operator of Dirac type may be changed by a term
of order zero so that it is complex linear and bounded below. -/
theorem IsParallelSymbol.exists_complexTerm (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hK : ∀ u x, K u x = Y x (u x)) (hY : ∀ x p, Y x (Y x p) = -p)
    (hY' : ∀ x p q, ⟪Y x p, q⟫ = -⟪p, Y x q⟫) (hYβ : ∀ i x p, Y x (β i p) = β i (Y x p)) :
    ∃ (D : End ℝ (SmoothSection F))
      (B : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)),
      (∀ v : SmoothSection F, B v = ((D - h.operator) v : SmoothSection F)) ∧
        (∀ v, D (K v) = K (D v)) ∧
          ∃ c > 0, IsSliceOperator D D c ∧ IsHyperbolic h.operator B c := by
  have hKK (v : SmoothSection F) : K (K v) = -v := DFunLike.ext _ _ fun x => by
    rw [hK, hK, hY]
    rfl
  have hKs (v w : SmoothSection F) : ⟪K v, w⟫ = -⟪v, K w⟫ := by
    borelize N
    rw [SmoothSection.inner_def, SmoothSection.inner_def, ← integral_neg]
    simp only [hK, hY']
  -- the complex linear part
  let Z : End ℝ (SmoothSection F) :=
    (-(1 / 2) : ℝ) • K ∘ₗ (h.operator ∘ₗ K - K ∘ₗ h.operator)
  have hZ : IsFunctionLinear Z := by
    obtain ⟨X, hX⟩ := (h.hasSymbol_operator.isFunctionLinear_commutator hK hYβ).exists_field
    exact isFunctionLinear_of_field (Y := fun x => (-(1 / 2) : ℝ) • Y x ∘ₗ X x) fun u x =>
      congrArg ((-(1 / 2) : ℝ) • ·) ((hK _ x).trans (congrArg (Y x) (hX u x)))
  have hZ' (v : SmoothSection F) : (h.operator + Z) v =
      (1 / 2 : ℝ) • (h.operator v - K (h.operator (K v))) := by
    simp only [Z, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, map_sub, hKK]
    module
  have hc (v : SmoothSection F) : (h.operator + Z) (K v) = K ((h.operator + Z) v) := by
    simp only [hZ', map_smul, map_sub, hKK, map_neg]
    module
  have hs' : (h.operator + Z).IsSymmetric := fun v w => by
    rw [hZ', hZ', real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      h.isSymmetric_operator hs v, hKs, h.isSymmetric_operator hs (K v), hKs, neg_neg]
  obtain ⟨Y', hY'⟩ := hZ.exists_field
  obtain ⟨_, _, h1⟩ := h.exists_isDirac hs hcl hs' (Y := Y') fun v x => by
    rw [← hY']
    rfl
  obtain ⟨m, hm, h2⟩ := exists_gap_add_smul h1.solvableOperator.toRegularOperator
  obtain ⟨c, hc0, h3⟩ := h2 (m / 2) (half_pos hm).ne' (by rw [abs_of_pos (half_pos hm)]; linarith)
  let D : End ℝ (SmoothSection F) := h.operator + Z + (m / 2) • LinearMap.id
  have hD : D.IsSymmetric := fun v w => by
    have h4 : ⟪(h.operator + Z) v, w⟫ = ⟪v, (h.operator + Z) w⟫ := hs' v w
    change ⟪(h.operator + Z) v + (m / 2) • v, w⟫ = ⟪v, (h.operator + Z) w + (m / 2) • w⟫
    rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h4]
  have h5 {u : ℝ × N → V} (hu : F.cylinder.IsSmooth u) :
      F.cylinder.IsSmooth fun p => D (hu.path p.1) p.2 :=
    ((h.isSmooth_operator_path hu).add (isSmooth_field_path hY' hu)).add (hu.const_smul (m / 2))
  have h6 : IsPathBounded D D c := (isNormalPair_of_isSymmetric hD h3).isPathBounded hc0.le
  set B : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F) :=
    (hZ.isBoundedTerm h1).extension + (m / 2) • .id ℝ _
  have hB (v : SmoothSection F) : B v = ((D - h.operator) v : SmoothSection F) := by
    have h7 : (D - h.operator) v = Z v + (m / 2) • v := by
      change h.operator v + Z v + (m / 2) • v - h.operator v = _
      abel
    rw [h7, Completion.coe_add, Completion.coe_smul]
    exact congrArg (· + _) ((hZ.isBoundedTerm h1).extension_coe v)
  refine ⟨D, B, hB, fun v => ?_, c, hc0, ⟨h6, h5, h5⟩, D - h.operator, D - h.operator, hB,
    fun v => ?_, by rwa [add_sub_cancel]⟩
  · change (h.operator + Z) (K v) + (m / 2) • K v = K ((h.operator + Z) v + (m / 2) • v)
    rw [hc, map_add, map_smul]
  · refine Completion.denseRange_coe.eq_of_inner_left ℝ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hB, Completion.inner_coe, Completion.inner_coe,
      LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, hD v w,
      h.isSymmetric_operator hs v w]

/-- **Complex linear terms** of order zero with which an operator of Dirac type has no kernel. -/
theorem IsComplexField.exists_isLinearTerm {Y : N → V →L[ℝ] V} (hY : IsComplexField F β Y)
    (h : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p) :
    ∃ B, hY.IsLinearTerm h B ∧ ∃ c > 0, IsHyperbolic h.operator B c := by
  have hY' (x : N) (p q : V) : ⟪Y x p, q⟫ = -⟪p, Y x q⟫ := by
    have h1 : ⟪Y x p, Y x (Y x q)⟫ = ⟪p, Y x q⟫ :=
      LinearIsometry.inner_map_map ⟨(Y x).toLinearMap, hY.norm_apply x⟩ p (Y x q)
    rw [← h1, hY.apply_apply, inner_neg_right, neg_neg]
  obtain ⟨D, B, hB, hD, c, hc, -, hc'⟩ := h.exists_complexTerm hs hcl
    (K := hY.sections.toLinearEquiv.toLinearMap) (Y := fun x => (Y x).toLinearMap)
    (fun _ _ => rfl) hY.apply_apply hY' hY.symbol_apply
  refine ⟨B, fun v => ?_, c, hc, hc'⟩
  have h2 (v : SmoothSection F) : B v + h.operator v = (D v : Completion (SmoothSection F)) := by
    rw [hB, ← Completion.coe_add, LinearMap.sub_apply, sub_add_cancel]
  rw [h2, h2, hY.term_coe]
  exact congrArg _ (hD v)

end FurtherProofs.InstantonKnot
