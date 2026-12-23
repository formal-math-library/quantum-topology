/-
The domains of low index of a triple whose first and last families are related.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.NearbyMaps.Proofs.TorsionCorners
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.SideSetting
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.GuardedBounds

/-!
# Bounds for triples in another cyclic order

When the last corners of some triangles are torsion generators of a block, the triangles in the
cyclic order have such first corners.  So their domains of low index are bounded as well.

## Main results

* `FurtherProofs.NeckTriangles.exists_hasLowTriangleBound_of_last`: the bound for triangles.
* `FurtherProofs.NeckTriangles.exists_lowBounds_torsion_of_last`: all bounds for the torsion
  generators of an admissible triple.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerNaturality

variable {D : MultiDiagram 3} (hk : D.k = 1) {V : ∀ i j, Set (D.Generator i j)} (m₀ : Fin D.k)

include hk

/-- **The bound, turned round once more.**  The same for a block that contains the first and the
last family, when the last corners are torsion generators. -/
theorem exists_hasLowTriangleBound_of_last {T : Set (Fin 3)} (hT : IsBlock D T) (h0 : 0 ∈ T)
    (h2 : 2 ∈ T) (hV : swapSet (V 0 2) ⊆ torsionGenerators D m₀ 2 0)
    (hS : HasBlockGuard D T ∅ (swapSet (V 1 2))) : ∃ N, HasLowTriangleBound D V N := by
  have : Finite (D.Generator 0 1) := (D.pair 0 1 (by decide)).finite_generator
  have : Finite (D.Generator 1 2) := (D.pair 1 2 (by decide)).finite_generator
  have : Finite (D.Generator 0 2) := (D.pair 0 2 (by decide)).finite_generator
  choose! N hN using fun (x : D.Generator 0 1) (y : D.Generator 1 2) (hy : y ∈ V 1 2)
    (v : D.Generator 0 2) (hv : v ∈ V 0 2) =>
    (HasCornerLoops.of_first (x := swapGenerator v) (y := x) (v := swapGenerator y) (by decide)
      (by decide) (by decide) hk m₀ hT h0 h2 (hV hv)).exists_bound (by decide) (by decide)
      (by decide) hS hy
  obtain ⟨L, hL⟩ := Finite.exists_le fun q : D.Generator 0 1 × D.Generator 1 2 × D.Generator 0 2 =>
    N q.1 q.2.1 q.2.2
  refine ⟨L, fun x hx y hy v hv ψ f μ m hf hμ hm hnn p hp => (hN x y hy v hv (rotateClass ψ) f μ m
    (fun w h₁ h₂ h₃ => isTriangleMultiplicity_rotateClass_iff.2 (hf w h₂ h₃ h₁)) ?_
    (by rwa [hk, Nat.cast_one, mul_one] at hm) hnn p hp).trans (Nat.cast_le.2 (hL (x, y, v)))⟩
  exact (isTriangleIndex_rotateClass_iff (D.isCurveFamily_curve 0) (D.isCurveFamily_curve 1)
      (D.isCurveFamily_curve 2) (D.transverse 0 1 (by decide)) (D.transverse 0 2 (by decide))
      (D.transverse 1 2 (by decide))).2 hμ

/-- **Torsion generators** of an admissible triple whose first and last families are a block. -/
theorem exists_lowBounds_torsion_of_last (hT : IsBlock D {0, 2}) (hD : D.IsAdmissible) :
    ∃ N, HasLowTriangleBound D (torsionGenerators D m₀) N ∧
      ∀ i j (hij : i < j),
        HasLowDomainBound (D.pair i j hij.ne) (torsionGenerators D m₀ i j) N := by
  have hS := fun {i j : Fin 3} (hij : i ≠ j) => hasDomainGuard_of_isAdmissible hk m₀ hij hD
    (blockDomains_mono (subset_univ {0, 2})) ∅ (S := torsionGenerators D m₀ i j) subset_rfl
  exact exists_lowBounds_of_guards hk (exists_hasLowTriangleBound_of_last hk m₀ hT (by simp)
    (by simp) (fun v hv => (swapGenerator_mem_torsionGenerators_iff m₀ (by decide)).1 hv)
    (hasDomainGuard_swap (by decide) (hS (by decide)))) fun _ _ hij => hS hij.ne

end FurtherProofs.NeckTriangles

end
