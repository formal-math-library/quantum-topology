/-
Connections and gauge transformations on a disjoint union of manifolds.
-/
import Canon.Lemmas.Gauge.Stabilizer
import Canon.Lemmas.Manifold.Orientation.Sum
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Connections on a disjoint union

For two manifolds `M`, `M'` modelled on the same `I`, a differential form on the disjoint union
`M ⊕ M'` is smooth exactly when its restrictions to `M` and to `M'` are.  Two connections `A` on
`M` and `A'` on `M'` therefore give a connection `A.sum A'` on `M ⊕ M'`, and two gauge
transformations give a gauge transformation of the union.  A gauge transformation of the union
carries `A.sum A'` to `B.sum B'` exactly when its restrictions carry `A` to `B` and `A'` to `B'`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- A differential form on `M ⊕ M'`, read in the preferred chart at a point of the left summand,
is its restriction to `M` read in the preferred chart of `M`. -/
theorem formInChartB_inl (η : (p : M ⊕ M') → TangentSpace I p [⋀^Fin k]→L[ℝ] V) (x : M) :
    formInChartB I (Sum.inl x : M ⊕ M') η = formInChartB I x (fun y => η (Sum.inl y)) := by
  funext z
  have key : ∀ (w : M ⊕ M') (q : M), w = Sum.inl q →
      (show E [⋀^Fin k]→L[ℝ] V from η w).compContinuousLinearMap
          (tangentCoordChange I (Sum.inl x : M ⊕ M') w w) =
        (show E [⋀^Fin k]→L[ℝ] V from η (Sum.inl q)).compContinuousLinearMap
          (tangentCoordChange I x q q) := by
    rintro _ q rfl
    rw [tangentCoordChange_inl]
  exact key _ _ (congrFun (extChartAt_inl_symm x) z)

/-- A differential form on `M ⊕ M'`, read in the preferred chart at a point of the right summand,
is its restriction to `M'` read in the preferred chart of `M'`. -/
theorem formInChartB_inr (η : (p : M ⊕ M') → TangentSpace I p [⋀^Fin k]→L[ℝ] V) (x : M') :
    formInChartB I (Sum.inr x : M ⊕ M') η = formInChartB I x (fun y => η (Sum.inr y)) := by
  funext z
  have key : ∀ (w : M ⊕ M') (q : M'), w = Sum.inr q →
      (show E [⋀^Fin k]→L[ℝ] V from η w).compContinuousLinearMap
          (tangentCoordChange I (Sum.inr x : M ⊕ M') w w) =
        (show E [⋀^Fin k]→L[ℝ] V from η (Sum.inr q)).compContinuousLinearMap
          (tangentCoordChange I x q q) := by
    rintro _ q rfl
    rw [tangentCoordChange_inr]
  exact key _ _ (congrFun (extChartAt_inr_symm x) z)

/-- A differential form on a disjoint union is smooth exactly when its restrictions to the two
summands are smooth. -/
theorem isSmoothForm_sum_iff (η : (p : M ⊕ M') → TangentSpace I p [⋀^Fin k]→L[ℝ] V) :
    IsSmoothForm I η ↔ IsSmoothForm I (fun y : M => η (Sum.inl y)) ∧
      IsSmoothForm I (fun y : M' => η (Sum.inr y)) := by
  have hl : ∀ x : M, (extChartAt I (Sum.inl x : M ⊕ M')).target = (extChartAt I x).target :=
    fun x => by simp [extChartAt, ChartedSpace.sum_chartAt_inl]
  have hr : ∀ x : M', (extChartAt I (Sum.inr x : M ⊕ M')).target = (extChartAt I x).target :=
    fun x => by simp [extChartAt, ChartedSpace.sum_chartAt_inr]
  constructor
  · intro h
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have := h (Sum.inl x)
      rwa [formInChartB_inl, hl] at this
    · have := h (Sum.inr x)
      rwa [formInChartB_inr, hr] at this
  · rintro ⟨h1, h2⟩ (x | x)
    · rw [formInChartB_inl, hl]
      exact h1 x
    · rw [formInChartB_inr, hr]
      exact h2 x

end Manifold

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The connection on the disjoint union `M ⊕ M'` that restricts to `A` on `M` and to `A'` on
`M'`: at a point of a summand its form is the form of the connection of that summand. -/
def Connection.sum (A : Connection I M G) (A' : Connection I M' G) :
    Connection I (M ⊕ M') G where
  toFun := fun p => match p with
    | Sum.inl x => A.toFun x
    | Sum.inr x => A'.toFun x
  smooth' := (Manifold.isSmoothForm_sum_iff _).mpr ⟨A.smooth', A'.smooth'⟩
  mem_lieAlgebra' := fun p => match p with
    | Sum.inl x => A.mem_lieAlgebra' x
    | Sum.inr x => A'.mem_lieAlgebra' x

/-- The value of the sum of two connections at a point of the left summand. -/
theorem Connection.sum_inl (A : Connection I M G) (A' : Connection I M' G) (x : M) :
    (A.sum A').toFun (Sum.inl x) = A.toFun x :=
  rfl

/-- The value of the sum of two connections at a point of the right summand. -/
theorem Connection.sum_inr (A : Connection I M G) (A' : Connection I M' G) (x : M') :
    (A.sum A').toFun (Sum.inr x) = A'.toFun x :=
  rfl

/-- The gauge transformation of the disjoint union `M ⊕ M'` that restricts to `g` on `M` and to
`g'` on `M'`. -/
def GaugeTransformation.sum (g : GaugeTransformation I M G) (g' : GaugeTransformation I M' G) :
    GaugeTransformation I (M ⊕ M') G where
  toFun := Sum.elim g.toFun g'.toFun
  smooth' := ContMDiff.sumElim g.smooth' g'.smooth'
  mem' := fun p => match p with
    | Sum.inl x => g.mem' x
    | Sum.inr x => g'.mem' x
  isUnit' := fun p => match p with
    | Sum.inl x => g.isUnit' x
    | Sum.inr x => g'.isUnit' x
  inverse_mem' := fun p => match p with
    | Sum.inl x => g.inverse_mem' x
    | Sum.inr x => g'.inverse_mem' x

/-- The restriction to the left summand of a gauge transformation of a disjoint union. -/
def GaugeTransformation.restrictLeft (g : GaugeTransformation I (M ⊕ M') G) :
    GaugeTransformation I M G where
  toFun := g.toFun ∘ Sum.inl
  smooth' := g.smooth'.comp ContMDiff.inl
  mem' := fun x => g.mem' (Sum.inl x)
  isUnit' := fun x => g.isUnit' (Sum.inl x)
  inverse_mem' := fun x => g.inverse_mem' (Sum.inl x)

/-- The restriction to the right summand of a gauge transformation of a disjoint union. -/
def GaugeTransformation.restrictRight (g : GaugeTransformation I (M ⊕ M') G) :
    GaugeTransformation I M' G where
  toFun := g.toFun ∘ Sum.inr
  smooth' := g.smooth'.comp ContMDiff.inr
  mem' := fun x => g.mem' (Sum.inr x)
  isUnit' := fun x => g.isUnit' (Sum.inr x)
  inverse_mem' := fun x => g.inverse_mem' (Sum.inr x)

/-- A gauge transformation of a disjoint union carries a sum of connections to a sum of
connections exactly when its restrictions carry the summands to the summands. -/
theorem GaugeTransformation.carries_sum_iff (g : GaugeTransformation I (M ⊕ M') G)
    (A B : Connection I M G) (A' B' : Connection I M' G) :
    g.Carries (A.sum A') (B.sum B') ↔
      g.restrictLeft.Carries A B ∧ g.restrictRight.Carries A' B' := by
  constructor
  · intro h
    refine ⟨fun x v => ?_, fun x v => ?_⟩
    · have := h (Sum.inl x) v
      rw [← Manifold.mfderiv_comp_inl g.toFun x] at this
      exact this
    · have := h (Sum.inr x) v
      rw [← Manifold.mfderiv_comp_inr g.toFun x] at this
      exact this
  · rintro ⟨h1, h2⟩ (x | x) v
    · have := h1 x v
      rw [← Manifold.mfderiv_comp_inl g.toFun x]
      exact this
    · have := h2 x v
      rw [← Manifold.mfderiv_comp_inr g.toFun x]
      exact this

/-- A map on a disjoint union of topological spaces is locally constant exactly when its
restrictions to the two summands are. -/
theorem isLocallyConstant_sum_iff {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ⊕ Y → Z) :
    IsLocallyConstant f ↔ IsLocallyConstant (f ∘ Sum.inl) ∧ IsLocallyConstant (f ∘ Sum.inr) := by
  constructor
  · intro h
    exact ⟨h.comp_continuous continuous_inl, h.comp_continuous continuous_inr⟩
  · rintro ⟨h1, h2⟩
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro (x | y)
    · rw [nhds_inl, Filter.eventually_map]
      exact (IsLocallyConstant.iff_eventually_eq _).mp h1 x
    · rw [nhds_inr, Filter.eventually_map]
      exact (IsLocallyConstant.iff_eventually_eq _).mp h2 y

/-- The gauge transformation that is constant equal to `1`. -/
def GaugeTransformation.one : GaugeTransformation I M G where
  toFun := fun _ => 1
  smooth' := contMDiff_const
  mem' := fun _ => one_mem G
  isUnit' := fun _ => isUnit_one
  inverse_mem' := fun _ => by
    rw [Ring.inverse_one]
    exact one_mem G

/-- The constant gauge transformation `1` fixes every connection. -/
theorem GaugeTransformation.one_carries (A : Connection I M G) :
    (GaugeTransformation.one : GaugeTransformation I M G).Carries A A := by
  rw [GaugeTransformation.carries_self_iff _ A fun _ => isUnit_one]
  intro x v
  have h0 : mfderiv I 𝓘(ℝ, 𝔸) (GaugeTransformation.one : GaugeTransformation I M G).toFun x = 0 :=
    mfderiv_const
  change NormedSpace.fromTangentSpace (1 : 𝔸)
    (mfderiv I 𝓘(ℝ, 𝔸) (GaugeTransformation.one : GaugeTransformation I M G).toFun x v) =
      1 * A x ![v] - A x ![v] * 1
  rw [h0, one_mul, mul_one, sub_self]
  rfl

end Gauge
