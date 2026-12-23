/-
Lemmas of `Family`, with lighter imports.
-/
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Families of isotopies with enough jets

The lemmas of `Manifold3.SeifertIsotopy.Thin.GeneralPosition.Family`
that the proofs of the Floer groups use.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_spanning_fields'`
-/

open Set Function Filter Topology Bundle Module

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- Finitely many smooth fields span every tangent space. -/
theorem exists_spanning_fields' :
    ∃ (ι : Type) (_ : Fintype ι) (X : ι → Π x : M, TangentSpace (𝓡 3) x),
      (∀ i, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ (x : M) (v : TangentSpace (𝓡 3) x), ∃ w : ι → ℝ, ∑ i, w i • X i x = v := by
  classical
  let e := fun x₀ : M =>
    trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) x₀
  have hmem : ∀ x₀, x₀ ∈ (e x₀).baseSet := fun x₀ => FiberBundle.mem_baseSet_trivializationAt' x₀
  choose f hf using fun x₀ : M => (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) x₀).mem_iff.1
    ((e x₀).open_baseSet.mem_nhds (hmem x₀))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x₀ => (e x₀).baseSet ∩ {x | f x₀ x ≠ 0})
    (fun x₀ => (e x₀).open_baseSet.inter (isOpen_ne_fun (f x₀).continuous continuous_const))
    fun x _ => mem_iUnion.2 ⟨x, hmem x, by simp⟩
  let m := Fin (Fintype.card (t : Set M)) × Fin 3
  let pt : Fin (Fintype.card (t : Set M)) → M :=
    fun k => ((Fintype.equivFin _).symm k : (t : Set M))
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  refine ⟨m, inferInstance, fun i x => f (pt i.1) x • (e (pt i.1)).localFrame b i.2 x,
    fun i => ?_, fun x v => ?_⟩
  · exact ContMDiffOn.smul_section_of_tsupport (f (pt i.1)).contMDiff.contMDiffOn
      (e (pt i.1)).open_baseSet (hf (pt i.1)).2
      ((e (pt i.1)).contMDiffOn_localFrame_baseSet (I := 𝓡 3) ∞ b i.2)
  · obtain ⟨x₀, hx₀t, hx, hne⟩ : ∃ x₀ ∈ t, x ∈ (e x₀).baseSet ∧ f x₀ x ≠ 0 := by
      obtain ⟨x₀, hx₀, h⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact ⟨x₀, hx₀, h⟩
    obtain ⟨k, rfl⟩ : ∃ k, pt k = x₀ :=
      ⟨Fintype.equivFin _ ⟨x₀, hx₀t⟩, by simp [pt]⟩
    set B := (e (pt k)).basisAt b hx
    refine ⟨fun i => if i.1 = k then B.repr v i.2 / f (pt k) x else 0, ?_⟩
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
    · conv_rhs => rw [← B.sum_repr v]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [if_pos, smul_smul, div_mul_cancel₀ _ hne]
      rw [(e (pt k)).localFrame_apply_of_mem_baseSet b hx]
    · exact fun j _ hj => Finset.sum_eq_zero fun l _ => by simp [hj]
    · exact fun h => absurd (Finset.mem_univ _) h

end Manifold3.SeifertIsotopy.Thin
