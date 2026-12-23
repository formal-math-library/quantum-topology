/-
Operators of Dirac type over orbifolds with complex linear terms of order zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EvolutionFredholm
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndWeight
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComplexFields

/-!
# Complex linear operators of Dirac type over orbifolds

Let `Y` be a smooth field of complex structures of the fibres of a bundle over a closed orbifold,
which commutes with the symbol of an operator of Dirac type.  The complex linear part of the
operator differs from it by a term of order zero, and with a small shift it has no kernel.

## Main results

* `FurtherProofs.Orbifold.IsParallelSymbol.exists_complexTerm`: complex linear operators
  without kernel.
* `FurtherProofs.Orbifold.IsComplexField.exists_isLinearTerm`: the terms of order zero.
-/

open scoped RealInnerProductSpace
open MeasureTheory UniformSpace Module

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (IsHyperbolic IsPathBounded exists_gap_add_smul isNormalPair_of_isSymmetric)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [T2Space N] [CompactSpace N]
  {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}
  {K : End ℝ (SmoothSection F)} {Y : N → V →ₗ[ℝ] V}

/-- **Complex linear operators without kernel**: an operator of Dirac type may be changed by a term
of order zero so that it is complex linear and bounded below. -/
theorem IsParallelSymbol.exists_complexTerm (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hF : F.IsSmoothField Y) (hK : ∀ u x, K u x = Y x (u x)) (hY : ∀ x p, Y x (Y x p) = -p)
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
  obtain ⟨X, hX, hX'⟩ := h.hasSymbol_operator.isFieldTerm_commutator hF hK fun i x p => hYβ i x p
  have hZF : F.IsSmoothField fun x => (-(1 / 2) : ℝ) • Y x ∘ₗ X x := (hF.comp hX).const_smul _
  have hZY (u : SmoothSection F) (x : N) : Z u x = ((-(1 / 2) : ℝ) • Y x ∘ₗ X x) (u x) :=
    congrArg ((-(1 / 2) : ℝ) • ·) ((hK _ x).trans (congrArg (Y x) (hX' u x)))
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
  obtain ⟨_, _, h1⟩ := h.exists_isDirac hs hcl hs' hZF.contMDiffOn_turn fun v x =>
    congrArg (h.operator v x + ·) (hZY v x)
  obtain ⟨m, hm, h2⟩ := exists_gap_add_smul h1.solvableOperator.toRegularOperator
  obtain ⟨c, hc0, h3⟩ := h2 (m / 2) (half_pos hm).ne' (by rw [abs_of_pos (half_pos hm)]; linarith)
  let D : End ℝ (SmoothSection F) := h.operator + Z + (m / 2) • LinearMap.id
  have hD : D.IsSymmetric := fun v w => by
    have h4 : ⟪(h.operator + Z) v, w⟫ = ⟪v, (h.operator + Z) w⟫ := hs' v w
    change ⟪(h.operator + Z) v + (m / 2) • v, w⟫ = ⟪v, (h.operator + Z) w + (m / 2) • w⟫
    rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h4]
  have h5 {u : ℝ × N → V} (hu : F.cylinder.IsSmooth u) :
      F.cylinder.IsSmooth fun p => D (hu.path p.1) p.2 := by
    refine ((h.isSmooth_operator_path hu).add ?_).add (hu.const_smul (m / 2))
    exact (congrArg F.cylinder.IsSmooth (funext fun p => hZY (hu.path p.1) p.2)).mpr
      (hZF.cylinder.isSmooth hu)
  have h6 : IsPathBounded D D c := (isNormalPair_of_isSymmetric hD h3).isPathBounded hc0.le
  have hZ := IsFieldTerm.isBoundedTerm h1 ⟨_, hZF, hZY⟩
  set B : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F) :=
    hZ.extension + (m / 2) • .id ℝ _
  have hB (v : SmoothSection F) : B v = ((D - h.operator) v : SmoothSection F) := by
    have h7 : (D - h.operator) v = Z v + (m / 2) • v := by
      change h.operator v + Z v + (m / 2) • v - h.operator v = _
      abel
    rw [h7, Completion.coe_add, Completion.coe_smul]
    exact congrArg (· + _) (hZ.extension_coe v)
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
    (K := hY.sections.toLinearEquiv.toLinearMap) (Y := fun x => (Y x).toLinearMap) hY.isSmooth
    (fun _ _ => rfl) hY.apply_apply hY' hY.symbol_apply
  refine ⟨B, fun v => ?_, c, hc, hc'⟩
  have h2 (v : SmoothSection F) : B v + h.operator v = (D v : Completion (SmoothSection F)) := by
    rw [hB, ← Completion.coe_add, LinearMap.sub_apply, sub_add_cancel]
  rw [h2, h2, hY.term_coe]
  exact congrArg _ (hD v)

end FurtherProofs.Orbifold
