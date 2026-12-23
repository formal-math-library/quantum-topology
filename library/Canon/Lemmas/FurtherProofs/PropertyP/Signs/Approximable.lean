/-
Limits of operators of finite rank.
-/
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Limits of operators of finite rank

## Main definitions and results

* `FurtherProofs.PropertyP.finiteRank E F`: the bounded operators of finite rank.
* `FurtherProofs.PropertyP.approximable E F`: their limits in norm.
* `FurtherProofs.PropertyP.mem_approximable_of_isCompactOperator`: compact operators into a
  Hilbert space are such limits.
-/

open Filter Topology Metric

namespace FurtherProofs.PropertyP

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

variable (E F) in
/-- The bounded operators of finite rank. -/
noncomputable def finiteRank : Submodule ℝ (E →L[ℝ] F) :=
  (LinearMap.finiteRange ℝ E F).comap (ContinuousLinearMap.coeLM ℝ)

theorem mem_finiteRank_iff {A : E →L[ℝ] F} : A ∈ finiteRank E F ↔ FiniteDimensional ℝ A.range := by
  rw [finiteRank, Submodule.mem_comap, LinearMap.mem_finiteRange_iff_hasFiniteRange,
    LinearMap.hasFiniteRange_iff_range, ContinuousLinearMap.coeLM_apply]
  exact Submodule.fg_iff_finiteDimensional _

variable (E F) in
/-- The bounded operators that are limits of operators of finite rank; between Hilbert spaces these
are the compact operators. -/
noncomputable def approximable : Submodule ℝ (E →L[ℝ] F) := (finiteRank E F).topologicalClosure

theorem finiteRank_le_approximable : finiteRank E F ≤ approximable E F :=
  Submodule.le_topologicalClosure _

theorem comp_mem_finiteRank (B : F →L[ℝ] G) {A : E →L[ℝ] F} (hA : A ∈ finiteRank E F) :
    B ∘L A ∈ finiteRank E G := by
  rw [mem_finiteRank_iff] at hA ⊢
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
  infer_instance

theorem mem_finiteRank_comp {A : F →L[ℝ] G} (hA : A ∈ finiteRank F G) (B : E →L[ℝ] F) :
    A ∘L B ∈ finiteRank E G := by
  rw [mem_finiteRank_iff] at hA ⊢
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)

theorem comp_mem_approximable (B : F →L[ℝ] G) {A : E →L[ℝ] F} (hA : A ∈ approximable E F) :
    B ∘L A ∈ approximable E G :=
  map_mem_closure (f := fun A : E →L[ℝ] F => B ∘L A) (by fun_prop) hA
    fun _ => comp_mem_finiteRank B

theorem mem_approximable_comp {A : F →L[ℝ] G} (hA : A ∈ approximable F G) (B : E →L[ℝ] F) :
    A ∘L B ∈ approximable E G :=
  map_mem_closure (f := fun A : F →L[ℝ] G => A ∘L B) (by fun_prop) hA
    fun _ hA => mem_finiteRank_comp hA B

theorem prodMap_eq_add (A : E →L[ℝ] F) (B : G →L[ℝ] H) :
    A.prodMap B = .inl ℝ F H ∘L A ∘L .fst ℝ E G + .inr ℝ F H ∘L B ∘L .snd ℝ E G := by
  ext <;> simp

theorem prodMap_mem_finiteRank {A : E →L[ℝ] F} (hA : A ∈ finiteRank E F) {B : G →L[ℝ] H}
    (hB : B ∈ finiteRank G H) : A.prodMap B ∈ finiteRank (E × G) (F × H) := by
  rw [prodMap_eq_add]
  exact add_mem (comp_mem_finiteRank _ (mem_finiteRank_comp hA _))
    (comp_mem_finiteRank _ (mem_finiteRank_comp hB _))

theorem prodMap_mem_approximable {A : E →L[ℝ] F} (hA : A ∈ approximable E F) {B : G →L[ℝ] H}
    (hB : B ∈ approximable G H) : A.prodMap B ∈ approximable (E × G) (F × H) := by
  rw [prodMap_eq_add]
  exact add_mem (comp_mem_approximable _ (mem_approximable_comp hA _))
    (comp_mem_approximable _ (mem_approximable_comp hB _))

/-- Operators from or to a space of finite dimension have finite rank. -/
theorem mem_finiteRank_of_finiteDimensional (A : E →L[ℝ] F)
    (h : FiniteDimensional ℝ E ∨ FiniteDimensional ℝ F) : A ∈ finiteRank E F := by
  rw [mem_finiteRank_iff]
  rcases h with h | h <;> infer_instance

theorem smulRight_mem_finiteRank (φ : E →L[ℝ] ℝ) (v : F) : φ.smulRight v ∈ finiteRank E F := by
  have h : φ.smulRight v = (.toSpanSingleton ℝ v : ℝ →L[ℝ] F) ∘L φ := by
    ext
    simp
  rw [h]
  exact mem_finiteRank_comp (mem_finiteRank_of_finiteDimensional _ (.inl inferInstance)) φ

theorem mem_approximable_of_finiteDimensional (A : E →L[ℝ] F)
    (h : FiniteDimensional ℝ E ∨ FiniteDimensional ℝ F) : A ∈ approximable E F :=
  finiteRank_le_approximable (mem_finiteRank_of_finiteDimensional A h)

/-- Operators into a product may be tested on the components. -/
theorem mem_approximable_prod {A : E →L[ℝ] F × G} (h : .fst ℝ F G ∘L A ∈ approximable E F)
    (h' : .snd ℝ F G ∘L A ∈ approximable E G) : A ∈ approximable E (F × G) := by
  have : A = .inl ℝ F G ∘L .fst ℝ F G ∘L A + .inr ℝ F G ∘L .snd ℝ F G ∘L A := by
    ext <;> simp
  rw [this]
  exact add_mem (comp_mem_approximable _ h) (comp_mem_approximable _ h')

/-- Operators on a product may be tested on the two factors. -/
theorem mem_approximable_coprod {A : E × F →L[ℝ] G} (h : A ∘L .inl ℝ E F ∈ approximable E G)
    (h' : A ∘L .inr ℝ E F ∈ approximable F G) : A ∈ approximable (E × F) G := by
  have : A = (A ∘L .inl ℝ E F) ∘L .fst ℝ E F + (A ∘L .inr ℝ E F) ∘L .snd ℝ E F := by
    ext <;> simp [Prod.mk_zero_zero]
  rw [this]
  exact add_mem (mem_approximable_comp h _) (mem_approximable_comp h' _)

/-- A compact operator into a Hilbert space is a limit of operators of finite rank. -/
theorem mem_approximable_of_isCompactOperator {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {K : E →L[ℝ] X} (hK : IsCompactOperator K) : K ∈ approximable E X := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.1
    (hK.isCompact_closure_image_closedBall 1).totallyBounded (ε / 2) (half_pos hε)
  have : FiniteDimensional ℝ (Submodule.span ℝ t) := FiniteDimensional.span_of_finite ℝ ht
  set P := (Submodule.span ℝ t).starProjection
  refine ⟨P ∘L K, mem_finiteRank_comp (mem_finiteRank_iff.2 ?_) K, ?_⟩
  · rw [Submodule.range_starProjection]
    infer_instance
  · rw [dist_eq_norm]
    refine (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le fun x hx => ?_).trans_lt
      (half_lt_self hε)
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcover (subset_closure
      ⟨x, mem_closedBall_zero_iff.2 hx.le, rfl⟩))
    change ‖K x - P (K x)‖ ≤ ε / 2
    rw [Submodule.starProjection_minimal]
    refine (ciInf_le ⟨0, ?_⟩ ⟨y, Submodule.subset_span hy⟩).trans (mem_ball_iff_norm.1 hxy).le
    rintro _ ⟨z, rfl⟩
    exact norm_nonneg _

end FurtherProofs.PropertyP
