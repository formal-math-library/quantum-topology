/-
The exponent of a nested punctual Hilbert scheme and its regular maps.
-/
import Canon.Lemmas.PlaneCurve.Truncation
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.AdaptedCoord

/-!
# Changing the exponent

For `N ≥ l + m` the bijection between the nested pairs seen in `R/𝔪^N` and in `R/𝔪^(l+m)` is a
homeomorphism, as well as regular in both directions.

## Main results

* `FurtherTheory.WeightExponent.exists_homeomorph_regular`.
-/

open Set Module
open PlaneCurve
open SkeinStructure.Constructible

attribute [local instance] Module.Grassmannian.classicalTopology

namespace FurtherTheory.WeightExponent

variable {f : convergentSeries} {l m N : ℕ}

set_option maxHeartbeats 400000 in
-- the coordinates of pairs of subspaces of truncations unfold slowly
/-- From the exponent `l + m` on, the schemes are isomorphic by homeomorphisms that send each
pair of ideals to itself and are regular in both directions. -/
theorem exists_homeomorph_regular (hN : l + m ≤ N) :
    ∃ e : nestedHilbertImage f l m N ≃ₜ nestedHilbertImage f l m (l + m),
      (∀ (W : nestedHilbertImage f l m N) (p : Ideal (LocalRing f) × Ideal (LocalRing f)),
        p ∈ nestedPairs f l m → truncate f N p.1 = W.1.1.toSubmodule →
        truncate f N p.2 = W.1.2.toSubmodule →
        truncate f (l + m) p.1 = (e W).1.1.toSubmodule ∧
          truncate f (l + m) p.2 = (e W).1.2.toSubmodule) ∧
      Grassmannian.IsRegularPairMap (nestedHilbertImage f l m N)
        (nestedHilbertImage f l m (l + m)) e ∧
      Grassmannian.IsRegularPairMap (nestedHilbertImage f l m (l + m))
        (nestedHilbertImage f l m N) e.symm := by
  have := finite_truncation f N
  have := finite_truncation f (l + m)
  obtain ⟨e, he, hr, hr'⟩ := exists_regular_nestedHilbertImage_equiv (f := f) hN (le_refl (l + m))
  obtain ⟨π, hπ, hπx⟩ := exists_truncation_projection f hN
  let b := Module.finBasis ℂ (Truncation f (l + m))
  obtain ⟨D, k, ε, B, hB⟩ := exists_adapted_basis π hπ b
  have key : ∀ {c : ℕ} {I : Ideal (LocalRing f)}, maximalIdeal f ^ (l + m) ≤ I →
      ∀ (W : Grassmannian ℂ (Truncation f N) c) (W₀ : Grassmannian ℂ (Truncation f (l + m)) c),
      truncate f N I = W.toSubmodule → truncate f (l + m) I = W₀.toSubmodule →
      grassmannianCoord B W = extendCoord ε (grassmannianCoord b W₀) := by
    intro c I hI W W₀ hW hW₀
    have hp := isProjector_toMatrix_grassmannianCoord b W₀
    refine grassmannianCoord_eq_extendCoord b π B hB hp.1 hp.2.1 fun v => ?_
    rw [← hp.2.2, ← hW, ← hW₀]
    obtain ⟨x, rfl⟩ := toTruncation_surjective f N v
    rw [hπx, toTruncation_mem_truncate_iff ((Ideal.pow_le_pow_right hN).trans hI),
      toTruncation_mem_truncate_iff hI]
  have hF : ∀ W, grassmannianPairCoord B W.1 =
      Sum.elim (extendCoord ε (grassmannianCoord b (e W).1.1))
        (extendCoord ε (grassmannianCoord b (e W).1.2)) := fun W => by
    obtain ⟨p, hp, h₁, h₂⟩ := W.2
    obtain ⟨h₁', h₂'⟩ := he W p hp h₁ h₂
    rw [grassmannianPairCoord, key (pow_le_fst hp le_rfl) _ _ h₁ h₁',
      key (pow_le_snd hp le_rfl) _ _ h₂ h₂']
  have hsymm : Continuous e.symm := by
    refine (((isClosedEmbedding_grassmannianPairCoord B).isEmbedding.comp
      Topology.IsEmbedding.subtypeVal).continuous_iff).2 ?_
    have hc : ∀ i : Bool, Continuous fun Z : nestedHilbertImage f l m (l + m) =>
        extendCoord ε (Bool.rec (grassmannianCoord b Z.1.1) (grassmannianCoord b Z.1.2) i) := by
      intro i
      have hb := (isClosedEmbedding_grassmannianPairCoord (a := l) (b := l + m) b).continuous.comp
        (continuous_subtype_val (p := fun Z => Z ∈ nestedHilbertImage f l m (l + m)))
      cases i
      · exact (continuous_extendCoord ε).comp
          (continuous_pi fun t => (continuous_apply (Sum.inl t)).comp hb)
      · exact (continuous_extendCoord ε).comp
          (continuous_pi fun t => (continuous_apply (Sum.inr t)).comp hb)
    refine (continuous_pi (f := fun Z => Sum.elim (extendCoord ε (grassmannianCoord b Z.1.1))
      (extendCoord ε (grassmannianCoord b Z.1.2))) fun t => ?_).congr fun Z => ?_
    · rcases t with t | t
      exacts [(continuous_apply t).comp (hc false), (continuous_apply t).comp (hc true)]
    · simpa using (hF (e.symm Z)).symm
  have hto : Continuous e := by
    refine (((isClosedEmbedding_grassmannianPairCoord b).isEmbedding.comp
      Topology.IsEmbedding.subtypeVal).continuous_iff).2 ?_
    have hB' := (isClosedEmbedding_grassmannianPairCoord (a := l) (b := l + m) B).continuous.comp
      (continuous_subtype_val (p := fun Z => Z ∈ nestedHilbertImage f l m N))
    refine (continuous_pi (f := fun W : nestedHilbertImage f l m N =>
      Sum.elim (restrictCoord ε (grassmannianPairCoord B W.1 ∘ Sum.inl))
        (restrictCoord ε (grassmannianPairCoord B W.1 ∘ Sum.inr))) fun t => ?_).congr fun W => ?_
    · rcases t with t | t
      · exact (continuous_apply t).comp ((continuous_restrictCoord ε).comp
          (continuous_pi fun u => (continuous_apply (Sum.inl u)).comp hB'))
      · exact (continuous_apply t).comp ((continuous_restrictCoord ε).comp
          (continuous_pi fun u => (continuous_apply (Sum.inr u)).comp hB'))
    · rw [hF W, Sum.elim_comp_inl, Sum.elim_comp_inr, restrictCoord_extendCoord,
        restrictCoord_extendCoord]
      rfl
  exact ⟨⟨e, hto, hsymm⟩, he, hr, hr'⟩

end FurtherTheory.WeightExponent
