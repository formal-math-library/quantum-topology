/-
The Reshetikhin–Turaev theories of the two square roots of the dimension on closed manifolds.
-/
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.FurtherProofs.LaszloTransport.SurgeryNullity
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant

/-!
# The invariants for the two roots of the dimension

A modular category has one Reshetikhin–Turaev theory for each square root `D` of its dimension.
The numbers that the theories of `D` and `-D` give a connected closed cobordism differ by a sign
which depends on the manifold and the weight only, not on the graph.

## Main definitions and results

* `LaszloTransport.closedSign`: the sign.
* `LaszloTransport.isGraphInvariant_neg`: the invariants of a graph.
* `LaszloTransport.closedValue_neg`: the numbers of a closed cobordism.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DefectTQFT Metric
open ReshetikhinTuraev (IsGraphInvariant anomalyFactor surgeryFactor)
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace LaszloTransport

/-- Minus one to the weight `n`, the first Betti number of `M` and one.  The Betti number is read at
a point through the real characters of the fundamental group. -/
def closedSign (k : Type*) [Field k] {M : Type*} [TopologicalSpace M] (x : M) (n : ℤ) : k :=
  (-1) ^ (n + 1 + (Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ) : ℤ))

section Invariant

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {θ : 𝟭 C ≅ 𝟭 C} {D z : k}
  {T : RibbonGraphB.InManifold C o}

/-- The invariant for the opposite root of the dimension. -/
theorem isGraphInvariant_neg (hz : IsGraphInvariant k θ D T 0 z) (x : M) :
    IsGraphInvariant k θ (-D) T 0 (closedSign k x 0 * z) := by
  obtain ⟨hfin, m, L, Tb, φ, Λ, κ, F, hP, hF, rfl⟩ :=
    SkeinStructure.IsGraphInvariant.exists_presentation_zero hz
  convert SkeinStructure.IsGraphInvariant.of_presentation (D := -D) hz.1.1 hz.1.2
    (by rw [neg_sq]; exact hz.2.1) F hP hF using 1
  have he := hP.1.even_signature_add x
  set σ := ((L.linkingMatrix fun j => (Tb.corePair j).sphereLinkingNumber 0 1).map
    (Int.cast : ℤ → ℝ)).signature
  set b : ℤ := (Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ) : ℤ)
  have h1 : (-D) ^ (-σ - (m : ℤ) - 1) = closedSign k x 0 * D ^ (-σ - (m : ℤ) - 1) := by
    rw [← neg_one_mul, mul_zpow]
    congr 1
    have h2 : (0 : ℤ) + 1 + b = (-σ - (m : ℤ) - 1) + (σ + m + b + 2) - 2 * b + 2 * b := by ring
    rw [closedSign, h2, sub_add_cancel, zpow_add₀ (by simp),
      Even.neg_one_zpow (he.add even_two), mul_one]
  simp only [surgeryFactor, h1]
  ring

end Invariant

section Theory

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The numbers of the theories of `D` and `-D`** on a connected closed cobordism. -/
theorem closedValue_neg (Z : RTTheory k θ D) (Z' : RTTheory k θ (-D))
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hX : ConnectedSpace X.toBordismB.carrier) (x : X.toBordismB.carrier) :
    closedValue Z'.map Z'.unit X = closedSign k x X.weight * closedValue Z.map Z.unit X := by
  obtain ⟨T, hT, ⟨z, hz⟩, hval⟩ :=
    SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT X hX
  obtain ⟨T', hT', -, hval'⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z'.isGraphTQFT X hX
  obtain rfl : T' = T := RibbonGraphB.InManifold.ext_figure (Eq.trans hT' hT.symm)
  have h1 : closedValue Z.map Z.unit X = anomalyFactor k θ D X.weight * z :=
    (congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k))
      (hval z hz)).trans (mul_one _)
  have h2 : closedValue Z'.map Z'.unit X =
      anomalyFactor k θ (-D) X.weight * (closedSign k x 0 * z) :=
    (congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k))
      (hval' _ (isGraphInvariant_neg hz x))).trans (mul_one _)
  have h3 : anomalyFactor k θ (-D) X.weight = (-1) ^ X.weight * anomalyFactor k θ D X.weight := by
    rw [anomalyFactor, anomalyFactor, neg_div, ← neg_one_mul, mul_zpow]
  have h4 : closedSign k x X.weight = (-1) ^ X.weight * closedSign k x 0 := by
    rw [closedSign, closedSign, ← zpow_add₀ (by simp)]
    ring_nf
  rw [h1, h2, h3, h4]
  ring

end Theory

end LaszloTransport

end
