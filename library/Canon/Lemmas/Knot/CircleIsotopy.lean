/-
Isotopies of knots as smooth maps on the product of the circle with an interval.
-/
import Canon.Knot.KnotIsotopy
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Isotopies of knots as maps on `S¹ × [1, 2]`

`Knot.IsKnotIsotopy` describes an isotopy by a function of two real variables, periodic in the first
one.  This file shows that it is the same as a smooth map on the product of the unit circle with the
interval from `1` to `2` whose slices are smooth embeddings of the circle.

## Main results

* `Knot.isKnotIsotopy_iff_exists_circle`: the comparison.
-/

open Set
open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

private instance : Fact ((1 : ℝ) < 2) := ⟨one_lt_two⟩

/-- **Isotopies of knots are smooth maps `S¹ × [1, 2] → M`.**  A function `F` is an isotopy from
`K₁` to `K₂` exactly when, for the times from `1` to `2`, it is given by a smooth map `G` on the
product of the circle with the interval, such that `G` is an embedding of the circle at each time,
with the images `K₁` at the time `1` and `K₂` at the time `2`. -/
theorem isKnotIsotopy_iff_exists_circle {K₁ K₂ : Set M} {F : ℝ → ℝ → M} :
    IsKnotIsotopy 𝓘(ℝ, E) K₁ K₂ F ↔
      ∃ G : Circle × Icc (1 : ℝ) 2 → M, ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ G ∧
        (∀ t, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ fun z => G (z, t)) ∧
        range (fun z => G (z, ⟨1, by norm_num⟩)) = K₁ ∧
        range (fun z => G (z, ⟨2, by norm_num⟩)) = K₂ ∧
        ∀ x (t : Icc (1 : ℝ) 2), F x t = G (Circle.exp x, t) := by
  constructor
  · rintro ⟨hF, hL, h1, h2⟩
    have hper : ∀ t : Icc (1 : ℝ) 2, Function.Periodic (fun x => F x t) (2 * Real.pi) := fun t => by
      obtain ⟨L, hL⟩ := hL t t.2
      exact hL ▸ L.periodic' 0
    have hexp : ∀ x (t : Icc (1 : ℝ) 2),
        F x t = Manifold.circleDescent (fun x => F x t) (Circle.exp x) := fun x t =>
      (Manifold.circleDescent_exp (hper t) x).symm
    have hrange : ∀ t : Icc (1 : ℝ) 2,
        range (Manifold.circleDescent fun x => F x t) = range fun x => F x t := fun t => by
      refine Subset.antisymm (range_subset_iff.2 fun z => mem_range_self _) ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨Circle.exp x, (hexp x t).symm⟩
    refine ⟨fun p => Manifold.circleDescent (fun x => F x p.2) p.1, fun p => ?_, fun t => ?_,
      (hrange _).trans h1, (hrange _).trans h2, hexp⟩
    · have h3 : (fun p : Circle × Icc (1 : ℝ) 2 => Manifold.circleDescent (fun x => F x p.2) p.1) =
          (fun q : ℝ × ℝ => F q.1 q.2) ∘ fun q : Circle × Icc (1 : ℝ) 2 =>
            (Manifold.circleSection p.1 q.1, (q.2 : ℝ)) :=
        funext fun q => congrFun (Manifold.circleDescent_eq_comp_circleSection (hper q.2) p.1) q.1
      rw [h3, ← contMDiffWithinAt_univ]
      refine ContMDiffWithinAt.comp p (hF _ ⟨mem_univ _, p.2.2⟩)
        (ContMDiffAt.contMDiffWithinAt ?_) fun q _ => ⟨mem_univ _, q.2.2⟩
      exact ((Manifold.contMDiffAt_circleSection p.1).comp p contMDiffAt_fst).prodMk
        (contMDiff_subtypeVal_Icc.contMDiffAt.comp p contMDiffAt_snd)
    · obtain ⟨L, hL⟩ := hL t t.2
      have h3 := Manifold.isSmoothEmbedding_circleDescent (n := ∞) (by simp) (L.contMDiff' 0)
        (L.periodic' 0) (L.mfderiv_ne_zero' 0) fun a b h => (L.injective' 0 0 a b h).2
      rwa [hL] at h3
  · rintro ⟨G, hG, hemb, h1, h2, hFG⟩
    have hrange : ∀ t : Icc (1 : ℝ) 2,
        range (fun x => F x t) = range fun z => G (z, t) := fun t => by
      refine Subset.antisymm (range_subset_iff.2 fun x => ⟨Circle.exp x, (hFG x t).symm⟩) ?_
      rintro _ ⟨z, rfl⟩
      exact ⟨Complex.arg z, (hFG _ t).trans (by rw [Circle.exp_arg])⟩
    refine ⟨?_, fun t ht => ?_, (hrange _).trans h1, (hrange _).trans h2⟩
    · have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1)) ∞
          (fun p : ℝ × ℝ => (Circle.exp p.1, projIcc (1 : ℝ) 2 one_le_two p.2))
          (univ ×ˢ Icc 1 2) :=
        (contMDiff_circleExp.comp contMDiff_fst).contMDiffOn.prodMk
          (contMDiffOn_projIcc.comp contMDiff_snd.contMDiffOn fun p hp => hp.2)
      refine (hG.comp_contMDiffOn h3).congr fun p hp => ?_
      rw [Function.comp_apply, projIcc_of_mem one_le_two hp.2, ← hFG]
    · obtain ⟨h3, h4, h5, h6⟩ := Manifold.IsSmoothEmbedding.comp_circleExp (by simp) (hemb ⟨t, ht⟩)
      refine ⟨⟨fun _ => (fun z => G (z, ⟨t, ht⟩)) ∘ Circle.exp, fun _ => h3, fun _ => h4,
        fun _ => h5, fun i j a b h => ⟨Subsingleton.elim i j, h6 a b h⟩⟩, ?_⟩
      exact funext fun x => (hFG x ⟨t, ht⟩).symm

end Knot
