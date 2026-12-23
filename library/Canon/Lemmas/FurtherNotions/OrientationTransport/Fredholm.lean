/-
Self-adjoint Fredholm operators.
-/
import Canon.Lemmas.FurtherNotions.OrientationTransport.DeterminantLine

/-!
# Self-adjoint Fredholm operators

An unbounded self-adjoint Fredholm operator `T` with the domain `X`, included by `j`, is symmetric,
its cokernel is its kernel, and its range is the orthogonal complement of its kernel.

## Main results

* `FurtherNotions.OrientationTransport.IsSelfAdjointFredholm.exists_iff`: the graph of the operator.
* `FurtherNotions.OrientationTransport.IsSelfAdjointFredholm.exists_equiv_coker`: the cokernel.
* `FurtherNotions.OrientationTransport.IsSelfAdjointFredholm.exists_apply_eq`: the range.
-/

open Module
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherNotions.OrientationTransport.IsSelfAdjointFredholm

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}

/-- The graph of a self-adjoint operator is its own adjoint. -/
theorem exists_iff (h : IsSelfAdjointFredholm j T) {y z : 𝓗} :
    (∃ a, j a = y ∧ T a = z) ↔ ∀ x, ⟪T x, y⟫ = ⟪j x, z⟫ := by
  set g := LinearMap.range ((j : X →ₗ[ℝ] 𝓗).prod (T : X →ₗ[ℝ] 𝓗)) with hg
  have h1 : g.toLinearPMap.graph = g := g.toLinearPMap_graph_eq fun x hx hx0 => by
    obtain ⟨a, rfl⟩ := hx
    have h2 : a = 0 := h.injective (hx0.trans (map_zero j).symm)
    rw [h2, map_zero, Prod.snd_zero]
  have h2 : g = g.adjoint := by
    conv_lhs => rw [← h1, ← LinearPMap.isSelfAdjoint_def.1 h.isSelfAdjoint,
      LinearPMap.adjoint_graph_eq_graph_adjoint h.isSelfAdjoint.dense_domain, h1]
  have h3 : (∃ a, j a = y ∧ T a = z) ↔ (y, z) ∈ g :=
    ⟨fun ⟨a, h4, h5⟩ => ⟨a, Prod.ext h4 h5⟩, fun ⟨a, ha⟩ =>
      ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩⟩
  rw [h3, h2, Submodule.mem_adjoint_iff]
  refine ⟨fun h4 x => sub_eq_zero.1 (h4 _ _ ⟨x, rfl⟩), ?_⟩
  rintro h4 _ _ ⟨x, hx⟩
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
  exact sub_eq_zero.2 (h4 x)

/-- A self-adjoint operator is symmetric. -/
theorem symm (h : IsSelfAdjointFredholm j T) (a b : X) : ⟪T a, j b⟫ = ⟪j a, T b⟫ :=
  h.exists_iff.1 ⟨b, rfl, rfl⟩ a

/-- The cokernel of a self-adjoint operator is its kernel. -/
theorem exists_equiv_coker (h : IsSelfAdjointFredholm j T) :
    ∃ M : LinearMap.ker (T : X →ₗ[ℝ] 𝓗) ≃ₗ[ℝ] coker T, ∀ x, (M x : 𝓗) = j x := by
  have h1 : ∀ x : LinearMap.ker (T : X →ₗ[ℝ] 𝓗), j x ∈ coker T := by
    rintro ⟨x, hx⟩
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨a, rfl⟩
    change inner ℝ (T a) (j x) = 0
    rw [h.symm, show T x = 0 from hx, inner_zero_right]
  refine ⟨LinearEquiv.ofBijective (((j : X →ₗ[ℝ] 𝓗).domRestrict _).codRestrict _ h1)
    ⟨fun a b hab => Subtype.ext (h.injective (congrArg Subtype.val hab)), fun y => ?_⟩,
    fun x => rfl⟩
  obtain ⟨a, ha, ha0⟩ := (h.exists_iff (y := (y : 𝓗)) (z := 0)).2 fun x => by
    rw [inner_zero_right]
    exact (Submodule.mem_orthogonal _ _).1 y.2 _ ⟨x, rfl⟩
  exact ⟨⟨a, ha0⟩, Subtype.ext ha⟩

/-- The range of a self-adjoint Fredholm operator is the orthogonal complement of its kernel. -/
theorem exists_apply_eq (h : IsSelfAdjointFredholm j T) {y : 𝓗}
    (hy : ∀ z, T z = 0 → ⟪j z, y⟫ = 0) : ∃ a, T a = y := by
  have h1 : y ∈ (LinearMap.range (T : X →ₗ[ℝ] 𝓗)).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨M, hM⟩ := h.exists_equiv_coker
    obtain ⟨x, hx⟩ := M.surjective ⟨w, hw⟩
    rw [← show j x = w from (hM x).symm.trans (congrArg Subtype.val hx)]
    exact hy x x.2
  rw [h.isClosed_range.submodule_topologicalClosure_eq] at h1
  exact h1

/-- The domain of a self-adjoint operator is complete for the graph norm. -/
theorem completeSpace (h : IsSelfAdjointFredholm j T) : CompleteSpace X := by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  have h1 : AntilipschitzWith (2 * |C|).toNNReal (j.prod T) :=
    ContinuousLinearMap.antilipschitz_of_bound _ fun x => by
      rw [Real.coe_toNNReal _ (by positivity)]
      have h2 : ‖j x‖ ≤ ‖(j x, T x)‖ := norm_fst_le (j x, T x)
      have h3 : ‖T x‖ ≤ ‖(j x, T x)‖ := norm_snd_le (j x, T x)
      have h4 := (hC x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      refine h4.trans ?_
      rw [mul_comm 2, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by change _ ≤ 2 * ‖(j x, T x)‖; linarith) (abs_nonneg C)
  rw [completeSpace_iff_isComplete_range (h1.isUniformInducing (j.prod T).uniformContinuous)]
  refine IsClosed.isComplete ?_
  have h2 : Set.range (j.prod T) = ⋂ x, {p : 𝓗 × 𝓗 | ⟪T x, p.1⟫ = ⟪j x, p.2⟫} := by
    ext ⟨y, z⟩
    rw [Set.mem_iInter]
    exact ⟨fun ⟨a, ha⟩ => h.exists_iff.1 ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩,
      fun h3 => (h.exists_iff.2 h3).imp fun a ha => Prod.ext ha.1 ha.2⟩
  rw [h2]
  exact isClosed_iInter fun x => isClosed_eq (by fun_prop) (by fun_prop)

end FurtherNotions.OrientationTransport.IsSelfAdjointFredholm
