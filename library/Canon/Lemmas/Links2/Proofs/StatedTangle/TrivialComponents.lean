/-
Trivial components of a tangle: the notions of the proofs and the official ones.
-/
import Canon.Other.Proofs.Skein.Stated.Simple
import Canon.Published2.TangleDiagram.Embedded
import Canon.Surface.Curve

/-!
# Trivial components of tangles

A component of a tangle of framed curves over a surface is trivial in the sense of the proofs
exactly when its projection to the surface is trivial in the official sense: a closed component
when its projection bounds a disc, and an arc when its projection can be moved into a boundary edge
without meeting the projections of the other components.

## Main results

* `Published2.Links.StatedTangle.isTrivialLoop_iff`
* `Published2.Links.StatedTangle.isTrivialArc_iff`
-/

open Set Canon.Skein
open scoped Manifold ContDiff unitInterval

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A closed component is trivial exactly when its projection bounds a disc. -/
theorem isTrivialLoop_iff (T : Tangle F) (i : Fin T.numLoops) :
    T.IsTrivialLoop i ↔ Surface.BoundsDisk (range fun t => (T.loop i t).proj.1) :=
  Iff.rfl

/-- The projection to the surface of all components of a tangle except the `i`-th arc. -/
def otherShadow (T : Tangle F) (i : Fin T.numArcs) : Set F :=
  {z | (∃ j u, z = (T.loop j u).proj.1) ∨ ∃ j ≠ i, ∃ u ∈ Icc (0 : ℝ) 1, z = (T.arc j u).proj.1}

/-- **Trivial arcs.**  An arc of a tangle is trivial exactly when its projection is a trivial arc of
the diagram in the official sense. -/
theorem isTrivialArc_iff (T : Tangle F) (i : Fin T.numArcs) :
    T.IsTrivialArc i ↔ TangleDiagram.IsTrivialArc (𝓡∂ 2) (otherShadow T i)
      fun t : I => (T.arc i t).proj.1 := by
  constructor
  · rintro ⟨H, hH, h₀, h₁, he, ha⟩
    have hmem (q : I × I) : H (q.1, q.2) ∈ (otherShadow T i)ᶜ := by
      obtain ⟨hl, hr⟩ := ha (q.1, q.2) ⟨q.1.2, q.2.2⟩
      rintro (⟨j, u, h⟩ | ⟨j, hj, u, hu, h⟩)
      exacts [hl j u h, hr j hj u hu h]
    have hc : Continuous fun q : I × I => H (q.1, q.2) :=
      hH.comp_continuous (by fun_prop) fun q => ⟨q.1.2, q.2.2⟩
    let K : C(I × I, ↥(otherShadow T i)ᶜ) := ⟨fun q => ⟨H (q.1, q.2), hmem q⟩, hc.subtype_mk _⟩
    have hK (s : I) : K (s, 0) = K (0, 0) ∧ K (s, 1) = K (0, 1) :=
      ⟨Subtype.ext ((he s s.2).1.trans (he 0 (by simp)).1.symm),
        Subtype.ext ((he s s.2).2.trans (he 0 (by simp)).2.symm)⟩
    refine ⟨K (0, 0), K (0, 1), ⟨⟨fun t => K (0, t), by fun_prop⟩, rfl, rfl⟩,
      ⟨⟨fun t => K (1, t), by fun_prop⟩, (hK 1).1, (hK 1).2⟩, fun t => h₀ t t.2,
      ⟨⟨⟨K, fun _ => rfl, fun _ => rfl⟩, ?_⟩⟩, H (1, 0), fun t => ?_⟩
    · rintro s t (rfl | rfl)
      exacts [(hK s).1, (hK s).2]
    · refine (isPreconnected_range (f := fun t : I => H (1, t)) ?_).subset_connectedComponentIn
        ⟨0, rfl⟩ ?_ ⟨t, rfl⟩
      · exact hc.comp (by fun_prop : Continuous fun t : I => ((1 : I), t))
      · rintro _ ⟨t, rfl⟩
        exact h₁ t t.2
  · rintro ⟨x, y, p, q, hp, ⟨K⟩, b, hb⟩
    have hI {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : projIcc 0 1 zero_le_one t = ⟨t, ht⟩ :=
      projIcc_of_mem _ ht
    refine ⟨fun z => K (projIcc 0 1 zero_le_one z.1, projIcc 0 1 zero_le_one z.2), ?_,
      fun t ht => ?_, fun t ht => ?_, fun s _ => ⟨?_, ?_⟩, fun z _ => ⟨fun j u h => ?_,
        fun j hj u hu h => ?_⟩⟩
    · have : Continuous fun z : ℝ × ℝ =>
          K (projIcc 0 1 zero_le_one z.1, projIcc 0 1 zero_le_one z.2) := by fun_prop
      exact (continuous_subtype_val.comp this).continuousOn
    · beta_reduce
      rw [projIcc_left, hI ht]
      exact (congrArg Subtype.val (K.apply_zero _)).trans (hp _)
    · beta_reduce
      rw [projIcc_right, hI ht]
      have h : (q ⟨t, ht⟩ : F) ∈ (𝓡∂ 2).boundary F := connectedComponentIn_subset _ _ (hb ⟨t, ht⟩)
      exact (congrArg Subtype.val (K.apply_one _)).symm ▸ h
    · beta_reduce
      rw [projIcc_left]
      exact (congrArg Subtype.val (K.eq_fst _ (by simp))).trans (hp _)
    · beta_reduce
      rw [projIcc_right]
      exact (congrArg Subtype.val (K.eq_fst _ (by simp))).trans (hp _)
    · exact (K _).2 (Or.inl ⟨j, u, h⟩)
    · exact (K _).2 (Or.inr ⟨j, hj, u, hu, h⟩)

end Published2.Links.StatedTangle
