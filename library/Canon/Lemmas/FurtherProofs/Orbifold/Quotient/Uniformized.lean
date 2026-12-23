/-
Quotients of manifolds by finite groups are uniformised.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Space
import Canon.Lemmas.FurtherProofs.Orbifold.Uniformized

/-!
# Uniformised quotients

A quotient of a manifold by a finite group is uniformised by the group.

## Main result

* `FurtherProofs.Orbifold.IsFiniteQuotient.isUniformized`
-/

open scoped Manifold ContDiff
open Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

theorem IsFiniteQuotient.isUniformized {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] {G : Type} [Group G] [Fintype G] {N : Type}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
    [MeasurableSpace N] [BorelSpace N] [MulAction G N] {p : N → X} (h : IsFiniteQuotient I G p) :
    letI := h.orbifoldSpace
    IsUniformized (univ : Set (Cover I X)) (Finset.univ : Finset G) := by
  let _ := h.orbifoldSpace
  refine ⟨isOpen_univ, fun _ _ _ => mem_univ _, fun _ _ _ => mem_univ _, fun {u} _ z hz => ?_,
    fun {u : N} _ hu (g : G) _ (k : G) _ h1 => ?_⟩
  · obtain ⟨g, hg⟩ := h.eq_iff.1 hz.2.symm
    exact ⟨g, Finset.mem_coe.2 (Finset.mem_univ g), hg⟩
  · have h2 : (k⁻¹ * g) • u = u := (mul_smul k⁻¹ g u).trans
      ((congrArg (fun v : N => k⁻¹ • v) h1).trans (inv_smul_smul k u))
    exact (inv_mul_eq_one.1 (hu _ h2)).symm

end FurtherProofs.Orbifold
